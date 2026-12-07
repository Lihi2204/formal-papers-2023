module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v2), https://arxiv.org/abs/2310.12680v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.GradientHessianBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Multi-Head Attention Smoothness, Logistic Loss Properties, and Risk Gradient/Hessian Bounds

Calculus and curvature bounds for the multi-head attention model
$\widetilde{\Phi}(\mathbf{X}; \widetilde{\boldsymbol{\theta}})$, logistic loss $\ell(z)$,
sample loss $\ell_i$, empirical risk $\widehat{L}$, and leave-one-out risk
$\widehat{L}^{\neg i}$, together with local Lipschitzness and segment bounds for $\beta_1, \beta_2,
\beta_3$.

## Main declarations

* `gradient_multiHeadAttn`, `hessianOperator_multiHeadAttn_apply`,
  `norm_gradient_multiHeadAttn_le`, `norm_hessianOperator_multiHeadAttn_le`: Multi-head model
  gradient/Hessian identities and tight norm bounds.
* `logisticLoss_pos`, `logisticLoss_le_exp`, `logisticLoss_le_log_add_exp_abs`,
  `deriv_logisticLoss`, `abs_deriv_logisticLoss_le_one`, `abs_deriv_logisticLoss_le_self`,
  `deriv_deriv_logisticLoss`, `deriv_deriv_logisticLoss_le`: Self-boundedness and smoothness of
  logistic loss.
* `norm_gradient_sampleLoss_le`, `norm_hessianOperator_sampleLoss_le`,
  `minHessianEigenval_sampleLoss_ge`, `abs_sampleLoss_sub_le_of_maxHeadNorm_le`: Sample loss
  curvature bounds and local Lipschitzness.
* `norm_gradient_empiricalRisk_le`, `norm_hessianOperator_empiricalRisk_le`,
  `minHessianEigenval_empiricalRisk_ge`: Tight empirical-risk bounds via `maxHeadUNorm`.
* `norm_gradient_empiricalRisk_le_beta1`, `norm_hessianOperator_empiricalRisk_le_beta2`,
  `minHessianEigenval_empiricalRisk_ge_beta3` and `looEmpiricalRisk` counterparts: Relaxed
  `beta1`/`beta2`/`beta3` bounds.

## Source correspondence

* `v1_hessian_bounds_appendix.tex`: Eq. (`eq:logisticlossGandH`),
  Lemma `lem:multihead`, and Lemma `lem:objective gradient/hessianapp`.
* `model_gradient_bounds.tex`: Corollary
  `coro:objective gradient/hessian_mainbody`.

## Formalization Notes

* Eq. (`eq:logisticlossGandH`) (`v1_hessian_bounds_appendix.tex:15`) asserts
  $\widehat{L}(\boldsymbol{\theta}) \le 1$, which fails under `ass:features`; refuted by
  `empiricalRisk_le_one_false`.
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### 1. Head Norms and Monotonicity / Segment Bounds for Curvature Envelopes -/

/-- Frobenius norm of the $\mathbf{U}$ block is bounded by the Euclidean norm of the single-head
parameter vector. -/
lemma matFrobNorm_projU_le_norm {T d : ℕ} (ψ : SingleHeadSpace T d) :
    matFrobNorm (projU ψ) ≤ ‖ψ‖ := by
  have hsq : matFrobNorm (projU ψ) ^ 2 ≤ ‖ψ‖ ^ 2 := by
    conv_rhs => rw [← mkHeadParam_projU_projW ψ, norm_sq_mkHeadParam]
    linarith [sq_nonneg (matFrobNorm (projW ψ))]
  nlinarith [matFrobNorm_nonneg (projU ψ), norm_nonneg ψ]

/-- Nonnegativity of `maxHeadNorm`. -/
lemma maxHeadNorm_nonneg {H T d : ℕ} (θ : MultiHeadSpace H T d) : 0 ≤ maxHeadNorm θ := by
  rw [maxHeadNorm_def]; exact NNReal.coe_nonneg _

/-- Nonnegativity of `maxHeadUNorm`. -/
lemma maxHeadUNorm_nonneg {H T d : ℕ} (θ : MultiHeadSpace H T d) : 0 ≤ maxHeadUNorm θ := by
  rw [maxHeadUNorm_def]; exact NNReal.coe_nonneg _

/-- Each head slice norm is bounded by `maxHeadNorm`. -/
lemma norm_headSlice_le_maxHeadNorm {H T d : ℕ} (θ : MultiHeadSpace H T d) (h : Fin H) :
    ‖headSlice θ h‖ ≤ maxHeadNorm θ := by
  rw [maxHeadNorm_def]
  exact_mod_cast Finset.le_sup (f := fun k : Fin H ↦ ‖headSlice θ k‖₊) (Finset.mem_univ h)

/-- Each head's $\mathbf{U}_h$ Frobenius norm is bounded by `maxHeadUNorm`. -/
lemma matFrobNorm_projU_le_maxHeadUNorm {H T d : ℕ} (θ : MultiHeadSpace H T d) (h : Fin H) :
    matFrobNorm (projU (headSlice θ h)) ≤ maxHeadUNorm θ := by
  rw [maxHeadUNorm_def]
  have hle : Real.toNNReal (matFrobNorm (projU (headSlice θ h))) ≤
      Finset.univ.sup fun k : Fin H ↦ Real.toNNReal (matFrobNorm (projU (headSlice θ k))) :=
    Finset.le_sup (f := fun k : Fin H ↦ Real.toNNReal (matFrobNorm (projU (headSlice θ k))))
      (Finset.mem_univ h)
  have hcoe : matFrobNorm (projU (headSlice θ h)) =
      (Real.toNNReal (matFrobNorm (projU (headSlice θ h))) : ℝ) :=
    (Real.coe_toNNReal _ (matFrobNorm_nonneg _)).symm
  rw [hcoe]
  exact_mod_cast hle

/-- The headwise $\mathbf{U}_h$ norm is bounded by the full headwise norm:
$\max_{h \in [H]} \|\mathbf{U}_h\|_F \le \|\widetilde{\boldsymbol{\theta}}\|_{2,\infty}$. -/
lemma maxHeadUNorm_le_maxHeadNorm {H T d : ℕ} (θ : MultiHeadSpace H T d) :
    maxHeadUNorm θ ≤ maxHeadNorm θ := by
  rw [maxHeadUNorm_def, ← NNReal.coe_mk (maxHeadNorm θ) (maxHeadNorm_nonneg θ),
    NNReal.coe_le_coe, Finset.sup_le_iff]
  intro h _
  have h1 := le_trans (matFrobNorm_projU_le_norm (headSlice θ h))
    (norm_headSlice_le_maxHeadNorm θ h)
  exact Real.toNNReal_le_iff_le_coe.mpr h1

/-- The mixed $(2,\infty)$ head norm is bounded by the Euclidean norm:
$\|\widetilde{\boldsymbol{\theta}}\|_{2,\infty} \le \|\widetilde{\boldsymbol{\theta}}\|_2$. -/
lemma maxHeadNorm_le_norm {H T d : ℕ} (θ : MultiHeadSpace H T d) : maxHeadNorm θ ≤ ‖θ‖ := by
  rw [maxHeadNorm_def, ← NNReal.coe_mk ‖θ‖ (norm_nonneg θ), NNReal.coe_le_coe, Finset.sup_le_iff]
  intro h _
  have hsq : ‖headSlice θ h‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sq_multiHead_eq_sum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖headSlice θ k‖) (Finset.mem_univ h)
  have hle : ‖headSlice θ h‖ ≤ ‖θ‖ := by nlinarith [norm_nonneg (headSlice θ h), norm_nonneg θ]
  exact_mod_cast hle

private lemma maxHeadNorm_le_of_forall {H T d : ℕ} {θ : MultiHeadSpace H T d} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k : Fin H, ‖headSlice θ k‖ ≤ C) : maxHeadNorm θ ≤ C := by
  rw [maxHeadNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro k _; exact_mod_cast h k

/-- Triangle inequality for `maxHeadNorm`. -/
lemma maxHeadNorm_add_le {H T d : ℕ} (θ₁ θ₂ : MultiHeadSpace H T d) :
    maxHeadNorm (θ₁ + θ₂) ≤ maxHeadNorm θ₁ + maxHeadNorm θ₂ :=
  maxHeadNorm_le_of_forall (add_nonneg (maxHeadNorm_nonneg θ₁) (maxHeadNorm_nonneg θ₂)) fun h ↦ by
    rw [headSlice_add]
    exact le_trans (norm_add_le _ _)
      (add_le_add (norm_headSlice_le_maxHeadNorm θ₁ h) (norm_headSlice_le_maxHeadNorm θ₂ h))

/-- Scalar homogeneity of `maxHeadNorm`. -/
lemma maxHeadNorm_smul {H T d : ℕ} (c : ℝ) (θ : MultiHeadSpace H T d) :
    maxHeadNorm (c • θ) = |c| * maxHeadNorm θ := by
  have hle : ∀ (a : ℝ) (ψ : MultiHeadSpace H T d),
      maxHeadNorm (a • ψ) ≤ |a| * maxHeadNorm ψ := fun a ψ ↦
    maxHeadNorm_le_of_forall (mul_nonneg (abs_nonneg a) (maxHeadNorm_nonneg ψ)) fun h ↦ by
      rw [headSlice_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_headSlice_le_maxHeadNorm ψ h) (abs_nonneg a)
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, abs_zero, zero_mul]
    exact le_antisymm (maxHeadNorm_le_of_forall le_rfl fun h ↦ by simp) (maxHeadNorm_nonneg _)
  · refine le_antisymm (hle c θ) ?_
    have hinv := hle c⁻¹ (c • θ)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

/-- Negation invariance of `maxHeadNorm`. -/
@[simp]
lemma maxHeadNorm_neg {H T d : ℕ} (θ : MultiHeadSpace H T d) :
    maxHeadNorm (-θ) = maxHeadNorm θ := by
  simpa using maxHeadNorm_smul (-1) θ

/-- Triangle inequality for differences under `maxHeadNorm`. -/
lemma maxHeadNorm_sub_le {H T d : ℕ} (θ₁ θ₂ : MultiHeadSpace H T d) :
    maxHeadNorm (θ₁ - θ₂) ≤ maxHeadNorm θ₁ + maxHeadNorm θ₂ := by
  rw [sub_eq_add_neg, ← maxHeadNorm_neg θ₂]
  exact maxHeadNorm_add_le θ₁ (-θ₂)

/-- Segment convexity bound for `maxHeadNorm` parameterized as $(1 - \alpha)\theta_1 + \alpha
\theta_2$. -/
lemma maxHeadNorm_convex_combo_le {H T d : ℕ} (θ₁ θ₂ : MultiHeadSpace H T d) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    maxHeadNorm ((1 - α) • θ₁ + α • θ₂) ≤ max (maxHeadNorm θ₁) (maxHeadNorm θ₂) := by
  refine le_trans (maxHeadNorm_add_le _ _) ?_
  rw [maxHeadNorm_smul, maxHeadNorm_smul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0]
  have hle1 := mul_le_mul_of_nonneg_left (le_max_left (maxHeadNorm θ₁) (maxHeadNorm θ₂))
    (sub_nonneg.mpr h1)
  have hle2 := mul_le_mul_of_nonneg_left (le_max_right (maxHeadNorm θ₁) (maxHeadNorm θ₂)) h0
  linarith

/-- Segment convexity bound for `maxHeadNorm` parameterized as $\alpha \theta_1 + (1 - \alpha)
\theta_2$. -/
lemma maxHeadNorm_convex_combo_le' {H T d : ℕ} (θ₁ θ₂ : MultiHeadSpace H T d) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    maxHeadNorm (α • θ₁ + (1 - α) • θ₂) ≤ max (maxHeadNorm θ₁) (maxHeadNorm θ₂) := by
  simpa [add_comm, max_comm] using maxHeadNorm_convex_combo_le θ₂ θ₁ h0 h1

/-- Nonnegativity of `beta1`. -/
lemma beta1_nonneg {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : MultiHeadSpace H T d) :
    0 ≤ beta1 R θ := by
  rw [beta1_def]
  have hM := maxHeadNorm_nonneg θ
  positivity

/-- Nonnegativity of `beta3`. -/
lemma beta3_nonneg {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : MultiHeadSpace H T d) :
    0 ≤ beta3 R θ := by
  rw [beta3_def]
  have hM := maxHeadNorm_nonneg θ
  positivity

/-- Nonnegativity of `beta2`. -/
lemma beta2_nonneg {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : MultiHeadSpace H T d) :
    0 ≤ beta2 R θ := by
  rw [beta2_def]
  have h1 := beta1_nonneg hR θ
  have h3 := beta3_nonneg hR θ
  positivity

/-- Monotonicity of `beta1` in `maxHeadNorm`. -/
lemma beta1_mono {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ₁ θ₂ : MultiHeadSpace H T d}
    (h : maxHeadNorm θ₁ ≤ maxHeadNorm θ₂) : beta1 R θ₁ ≤ beta1 R θ₂ := by
  rw [beta1_def, beta1_def]
  gcongr

/-- Monotonicity of `beta3` in `maxHeadNorm`. -/
lemma beta3_mono {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ₁ θ₂ : MultiHeadSpace H T d}
    (h : maxHeadNorm θ₁ ≤ maxHeadNorm θ₂) : beta3 R θ₁ ≤ beta3 R θ₂ := by
  rw [beta3_def, beta3_def]
  gcongr

/-- Monotonicity of `beta2` in `maxHeadNorm`. -/
lemma beta2_mono {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ₁ θ₂ : MultiHeadSpace H T d}
    (h : maxHeadNorm θ₁ ≤ maxHeadNorm θ₂) : beta2 R θ₁ ≤ beta2 R θ₂ := by
  rw [beta2_def, beta2_def]
  have h1 := beta1_mono hR h
  have h3 := beta3_mono hR h
  have h1_nn := beta1_nonneg hR θ₁
  gcongr

private lemma max_le_max_of_mono {H T d : ℕ} {f : MultiHeadSpace H T d → ℝ}
    (hf : ∀ {x y}, maxHeadNorm x ≤ maxHeadNorm y → f x ≤ f y)
    {θ₁ θ₂ : MultiHeadSpace H T d} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    f ((1 - α) • θ₁ + α • θ₂) ≤ max (f θ₁) (f θ₂) := by
  have hm := maxHeadNorm_convex_combo_le θ₁ θ₂ h0 h1
  rcases le_total (maxHeadNorm θ₁) (maxHeadNorm θ₂) with hle | hle
  · exact (hf (hm.trans_eq (max_eq_right hle))).trans (le_max_right _ _)
  · exact (hf (hm.trans_eq (max_eq_left hle))).trans (le_max_left _ _)

/-- Segment maximum property for `beta1`. -/
lemma beta1_convex_combo_le {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (θ₁ θ₂ : MultiHeadSpace H T d) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    beta1 R ((1 - α) • θ₁ + α • θ₂) ≤ max (beta1 R θ₁) (beta1 R θ₂) :=
  max_le_max_of_mono (fun h ↦ beta1_mono hR h) h0 h1

/-- Segment maximum property for `beta2`. -/
lemma beta2_convex_combo_le {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (θ₁ θ₂ : MultiHeadSpace H T d) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    beta2 R ((1 - α) • θ₁ + α • θ₂) ≤ max (beta2 R θ₁) (beta2 R θ₂) :=
  max_le_max_of_mono (fun h ↦ beta2_mono hR h) h0 h1

/-- Segment maximum property for `beta3`. -/
lemma beta3_convex_combo_le {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (θ₁ θ₂ : MultiHeadSpace H T d) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    beta3 R ((1 - α) • θ₁ + α • θ₂) ≤ max (beta3 R θ₁) (beta3 R θ₂) :=
  max_le_max_of_mono (fun h ↦ beta3_mono hR h) h0 h1

/-- Segment maximum property for `beta3` parameterized as $\alpha \theta_1 + (1 - \alpha)
\theta_2$. -/
lemma beta3_convex_combo_le' {H T d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (θ₁ θ₂ : MultiHeadSpace H T d) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    beta3 R (α • θ₁ + (1 - α) • θ₂) ≤ max (beta3 R θ₁) (beta3 R θ₂) := by
  simpa [add_comm, max_comm] using beta3_convex_combo_le hR θ₂ θ₁ h0 h1

/-! ### 2. Multi-Head Attention Smoothness, Gradient, Hessian, and Norm Bounds -/

private noncomputable def headSliceCLM (H T d : ℕ) (h : Fin H) :
    MultiHeadSpace H T d →L[ℝ] SingleHeadSpace T d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ headSlice θ h
      map_add' := fun θ₁ θ₂ ↦ by ext idx; simp [headSlice_add]
      map_smul' := fun c θ ↦ by ext idx; simp [headSlice_smul] }

private noncomputable def concatHeadsCLM (H T d : ℕ) :
    (Fin H → SingleHeadSpace T d) →L[ℝ] MultiHeadSpace H T d :=
  LinearMap.toContinuousLinearMap
    { toFun := concatHeads
      map_add' := fun f₁ f₂ ↦ by
        ext ⟨h, idx⟩
        simp only [concatHeads_def, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp]
      map_smul' := fun c f ↦ by
        ext ⟨h, idx⟩
        simp only [concatHeads_def, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_toLp] }

/-- Smoothness of the multi-head self-attention model
$\widetilde{\Phi}(\mathbf{X}; \widetilde{\boldsymbol{\theta}})$. -/
theorem contDiff_multiHeadAttn {H T d : ℕ} {n : WithTop ℕ∞} (X : Matrix (Fin T) (Fin d) ℝ) :
    ContDiff ℝ n (multiHeadAttn (H := H) X) := by
  rw [show multiHeadAttn (H := H) X =
      fun θ : MultiHeadSpace H T d ↦
        (Real.sqrt H)⁻¹ * ∑ h : Fin H, singleHeadAttn X (headSliceCLM H T d h θ) by
    ext θ; simp [multiHeadAttn_def, headSliceCLM]]
  exact contDiff_const.mul (ContDiff.sum fun h _ ↦
    (contDiff_singleHeadAttn X).comp (headSliceCLM H T d h).contDiff)

/-- Exact Fréchet gradient theorem for `multiHeadAttn`. -/
theorem hasGradientAt_multiHeadAttn {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : MultiHeadSpace H T d) :
    HasGradientAt (multiHeadAttn X)
      ((Real.sqrt H)⁻¹ • concatHeads fun h ↦ gradient (singleHeadAttn X) (headSlice θ h)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show multiHeadAttn X = fun θ' : MultiHeadSpace H T d ↦
        (Real.sqrt H)⁻¹ * ∑ h : Fin H, singleHeadAttn X (headSliceCLM H T d h θ') from
      funext fun θ' ↦ multiHeadAttn_def X θ']
  have hsum : HasFDerivAt
      (fun θ' : MultiHeadSpace H T d ↦ ∑ h : Fin H, singleHeadAttn X (headSliceCLM H T d h θ'))
      (∑ h : Fin H,
        ((InnerProductSpace.toDual ℝ (SingleHeadSpace T d)
          (gradient (singleHeadAttn X) (headSlice θ h)) : SingleHeadSpace T d →L[ℝ] ℝ)).comp
          (headSliceCLM H T d h)) θ := by
    refine HasFDerivAt.fun_sum fun h _ ↦ ?_
    have hg : HasGradientAt (singleHeadAttn X)
        (gradient (singleHeadAttn X) (headSlice θ h)) (headSlice θ h) :=
      ((contDiff_singleHeadAttn (n := 2) X).differentiable (by decide)
        (headSlice θ h)).hasGradientAt
    exact (hasGradientAt_iff_hasFDerivAt.mp hg).comp θ (headSliceCLM H T d h).hasFDerivAt
  refine (hsum.const_mul (Real.sqrt H)⁻¹).congr_fderiv ?_
  ext δ
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  rw [inner_multiHead_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [headSlice_concatHeads]; rfl

/-- Exact Euclidean gradient formula for `multiHeadAttn`: the $h$-th block is
$H^{-1/2} \nabla \Phi(\mathbf{X}; \boldsymbol{\theta}_h)$. -/
theorem gradient_multiHeadAttn {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : MultiHeadSpace H T d) :
    gradient (multiHeadAttn X) θ =
      (Real.sqrt H)⁻¹ • concatHeads fun h ↦ gradient (singleHeadAttn X) (headSlice θ h) :=
  (hasGradientAt_multiHeadAttn X θ).gradient

/-- Block projection of $\nabla \widetilde{\Phi}(\mathbf{X}; \widetilde{\boldsymbol{\theta}})$
onto the $h$-th head. -/
@[simp]
theorem headSlice_gradient_multiHeadAttn {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : MultiHeadSpace H T d) (h : Fin H) :
    headSlice (gradient (multiHeadAttn X) θ) h =
      (Real.sqrt H)⁻¹ • gradient (singleHeadAttn X) (headSlice θ h) := by
  rw [gradient_multiHeadAttn, headSlice_smul, headSlice_concatHeads]

/-- Block-diagonal action of the Hessian operator
$\nabla^2 \widetilde{\Phi}(\mathbf{X}; \widetilde{\boldsymbol{\theta}})$. -/
theorem hessianOperator_multiHeadAttn_apply {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ v : MultiHeadSpace H T d) :
    TauCeti.hessianOperator (multiHeadAttn X) θ v =
      (Real.sqrt H)⁻¹ • concatHeads fun h ↦
        TauCeti.hessianOperator (singleHeadAttn X) (headSlice θ h) (headSlice v h) := by
  have h1 : HasFDerivAt (gradient (multiHeadAttn X))
      (TauCeti.hessianOperator (multiHeadAttn X) θ) θ :=
    (contDiff_multiHeadAttn X).contDiffAt.hasFDerivAt_gradient
  have hpi : HasFDerivAt
      (fun θ' : MultiHeadSpace H T d ↦
        fun h : Fin H ↦ gradient (singleHeadAttn X) (headSlice θ' h))
      (ContinuousLinearMap.pi fun h ↦
        (TauCeti.hessianOperator (singleHeadAttn X) (headSlice θ h)).comp
          (headSliceCLM H T d h)) θ := by
    rw [hasFDerivAt_pi]
    intro h
    exact ((contDiff_singleHeadAttn X).contDiffAt.hasFDerivAt_gradient).comp θ
      (headSliceCLM H T d h).hasFDerivAt
  have h2 : HasFDerivAt (gradient (multiHeadAttn X))
      ((Real.sqrt H)⁻¹ • ((concatHeadsCLM H T d).comp (ContinuousLinearMap.pi fun h ↦
        (TauCeti.hessianOperator (singleHeadAttn X) (headSlice θ h)).comp
          (headSliceCLM H T d h)))) θ := by
    rw [show gradient (multiHeadAttn X) =
        fun θ' ↦ (Real.sqrt H)⁻¹ • concatHeadsCLM H T d
          (fun h ↦ gradient (singleHeadAttn X) (headSlice θ' h)) by
      ext θ' p; simp only [gradient_multiHeadAttn, concatHeadsCLM]; rfl]
    exact ((concatHeadsCLM H T d).hasFDerivAt.comp θ hpi).const_smul (Real.sqrt H)⁻¹
  exact congrArg (fun L : MultiHeadSpace H T d →L[ℝ] MultiHeadSpace H T d ↦ L v) (h1.unique h2)

/-- $h$-th head slice of the multi-head Hessian operator action. -/
@[simp]
theorem headSlice_hessianOperator_multiHeadAttn_apply {H T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (θ v : MultiHeadSpace H T d) (h : Fin H) :
    headSlice (TauCeti.hessianOperator (multiHeadAttn X) θ v) h =
      (Real.sqrt H)⁻¹ •
        TauCeti.hessianOperator (singleHeadAttn X) (headSlice θ h) (headSlice v h) := by
  rw [hessianOperator_multiHeadAttn_apply, headSlice_smul, headSlice_concatHeads]

/-- Tight Euclidean-norm bound on $\nabla \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under bounded token rows. -/
theorem norm_gradient_multiHeadAttn_le_of_bounded {H T d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (multiHeadAttn X) θ‖ ≤
      Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1) := by
  have hR0 : 0 ≤ R := by linarith
  have hU := maxHeadUNorm_nonneg θ
  set B : ℝ := Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1)
  have hB : 0 ≤ B := by positivity
  by_cases hH : H = 0
  · subst hH
    have hg0 : gradient (multiHeadAttn (H := 0) X) θ = 0 := by
      ext ⟨h, _⟩; exact Fin.elim0 h
    simpa [hg0] using hB
  · have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
    have hsq : ‖gradient (multiHeadAttn X) θ‖ ^ 2 ≤ B ^ 2 := by
      rw [norm_sq_multiHead_eq_sum]
      have hterm : ∀ h : Fin H,
          ‖headSlice (gradient (multiHeadAttn X) θ) h‖ ^ 2 ≤ (H : ℝ)⁻¹ * B ^ 2 := fun h ↦ by
        rw [headSlice_gradient_multiHeadAttn, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
        have hs := norm_gradient_singleHeadAttn_le_of_bounded hR hX (headSlice θ h)
        have hle : ‖gradient (singleHeadAttn X) (headSlice θ h)‖ ≤ B :=
          le_trans hs (by
            have hm := matFrobNorm_projU_le_maxHeadUNorm θ h
            dsimp only [B]; gcongr)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)
      calc ∑ h : Fin H, ‖headSlice (gradient (multiHeadAttn X) θ) h‖ ^ 2
          ≤ ∑ _h : Fin H, ((H : ℝ)⁻¹ * B ^ 2) := Finset.sum_le_sum fun h _ ↦ hterm h
        _ = (H : ℝ) * ((H : ℝ)⁻¹ * B ^ 2) := by simp
        _ = B ^ 2 := by field_simp [hHpos.ne']
    nlinarith [norm_nonneg (gradient (multiHeadAttn X) θ)]

/-- Tight Euclidean-norm bound on $\nabla \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under `IsBoundedTokenPair`. -/
theorem norm_gradient_multiHeadAttn_le {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (multiHeadAttn X) θ‖ ≤
      Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1) := by
  rw [isBoundedTokenPair_iff] at hXY
  exact norm_gradient_multiHeadAttn_le_of_bounded hXY.2.1 hXY.2.2 θ

/-- Relaxed `beta1` bound on $\nabla \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under bounded token rows. -/
theorem norm_gradient_multiHeadAttn_le_beta1_of_bounded {H T d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (multiHeadAttn X) θ‖ ≤ beta1 R θ := by
  refine le_trans (norm_gradient_multiHeadAttn_le_of_bounded hR hX θ) ?_
  rw [beta1_def]
  have hR0 : 0 ≤ R := by linarith
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  gcongr

/-- Relaxed `beta1` bound on $\nabla \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under `IsBoundedTokenPair`. -/
theorem norm_gradient_multiHeadAttn_le_beta1 {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (multiHeadAttn X) θ‖ ≤ beta1 R θ := by
  rw [isBoundedTokenPair_iff] at hXY
  exact norm_gradient_multiHeadAttn_le_beta1_of_bounded hXY.2.1 hXY.2.2 θ

/-- Tight spectral-norm bound on $\nabla^2 \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under bounded token rows. -/
theorem norm_hessianOperator_multiHeadAttn_le_of_bounded {H T d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (multiHeadAttn X) θ‖ ≤
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) := by
  have hR0 : 0 ≤ R := by linarith
  have hU := maxHeadUNorm_nonneg θ
  set C : ℝ := 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
    (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1)
  have hC : 0 ≤ C := by positivity
  have hrhs_eq : (Real.sqrt H)⁻¹ * C =
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) := by
    dsimp only [C]; ring
  rw [← hrhs_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsq : ‖TauCeti.hessianOperator (multiHeadAttn X) θ v‖ ^ 2 ≤
      ((Real.sqrt H)⁻¹ * C * ‖v‖) ^ 2 := by
    rw [norm_sq_multiHead_eq_sum]
    have hterm : ∀ h : Fin H,
        ‖headSlice (TauCeti.hessianOperator (multiHeadAttn X) θ v) h‖ ^ 2 ≤
          ((Real.sqrt H)⁻¹ * C) ^ 2 * ‖headSlice v h‖ ^ 2 := fun h ↦ by
      rw [headSlice_hessianOperator_multiHeadAttn_apply, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hs := norm_hessianOperator_singleHeadAttn_le_of_bounded hR hX (headSlice θ h)
      have hsingle : ‖TauCeti.hessianOperator (singleHeadAttn X) (headSlice θ h)‖ ≤ C :=
        le_trans hs (by
          have hm := matFrobNorm_projU_le_maxHeadUNorm θ h
          dsimp only [C]; gcongr)
      have hv := (TauCeti.hessianOperator (singleHeadAttn X) (headSlice θ h)).le_opNorm
        (headSlice v h)
      have hle : (Real.sqrt H)⁻¹ *
          ‖TauCeti.hessianOperator (singleHeadAttn X) (headSlice θ h) (headSlice v h)‖ ≤
          (Real.sqrt H)⁻¹ * C * ‖headSlice v h‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (le_trans hv (mul_le_mul_of_nonneg_right hsingle (norm_nonneg _))) (by positivity)
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hle 2
    calc ∑ h : Fin H, ‖headSlice (TauCeti.hessianOperator (multiHeadAttn X) θ v) h‖ ^ 2
        ≤ ∑ h : Fin H, ((Real.sqrt H)⁻¹ * C) ^ 2 * ‖headSlice v h‖ ^ 2 :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = ((Real.sqrt H)⁻¹ * C) ^ 2 * ∑ h : Fin H, ‖headSlice v h‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((Real.sqrt H)⁻¹ * C * ‖v‖) ^ 2 := by
          rw [← norm_sq_multiHead_eq_sum]; ring
  nlinarith [norm_nonneg (TauCeti.hessianOperator (multiHeadAttn X) θ v),
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ (Real.sqrt H)⁻¹) hC) (norm_nonneg v)]

/-- Tight spectral-norm bound on $\nabla^2 \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under `IsBoundedTokenPair`. -/
theorem norm_hessianOperator_multiHeadAttn_le {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (multiHeadAttn X) θ‖ ≤
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) := by
  rw [isBoundedTokenPair_iff] at hXY
  exact norm_hessianOperator_multiHeadAttn_le_of_bounded hXY.2.1 hXY.2.2 θ

/-- Relaxed `beta3` bound on $\nabla^2 \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under bounded token rows. -/
theorem norm_hessianOperator_multiHeadAttn_le_beta3_of_bounded {H T d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (multiHeadAttn X) θ‖ ≤ (Real.sqrt H)⁻¹ * beta3 R θ := by
  refine le_trans (norm_hessianOperator_multiHeadAttn_le_of_bounded hR hX θ) ?_
  rw [beta3_def]
  have hR0 : 0 ≤ R := by linarith
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hle : (Real.sqrt H)⁻¹ *
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1)) ≤
      (Real.sqrt H)⁻¹ *
        (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
          (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1)) := by
    gcongr
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using hle

/-- Relaxed `beta3` bound on $\nabla^2 \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}})$ under `IsBoundedTokenPair`. -/
theorem norm_hessianOperator_multiHeadAttn_le_beta3 {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (multiHeadAttn X) θ‖ ≤ (Real.sqrt H)⁻¹ * beta3 R θ := by
  rw [isBoundedTokenPair_iff] at hXY
  exact norm_hessianOperator_multiHeadAttn_le_beta3_of_bounded hXY.2.1 hXY.2.2 θ

/-! ### 3. Logistic Loss Properties -/

/-- Strict positivity of the logistic loss $\ell(z) = \log(1 + e^{-z})$. -/
lemma logisticLoss_pos (z : ℝ) : 0 < logisticLoss z := by
  rw [logisticLoss_def]
  exact Real.log_pos (by linarith [Real.exp_pos (-z)])

/-- Nonnegativity of the logistic loss. -/
lemma logisticLoss_nonneg (z : ℝ) : 0 ≤ logisticLoss z :=
  (logisticLoss_pos z).le

/-- Exponential upper bound $\ell(z) \le e^{-z}$. -/
lemma logisticLoss_le_exp (z : ℝ) : logisticLoss z ≤ Real.exp (-z) := by
  rw [logisticLoss_def]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-z))]

/-- Symmetric upper bound $\ell(z) \le \log(1 + e^{|z|})$. -/
lemma logisticLoss_le_log_add_exp_abs (z : ℝ) : logisticLoss z ≤ Real.log (1 + Real.exp |z|) := by
  rw [logisticLoss_def]
  exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_abs z)])

/-- Smoothness of `logisticLoss`. -/
theorem contDiff_logisticLoss {n : WithTop ℕ∞} : ContDiff ℝ n logisticLoss := by
  rw [show logisticLoss = fun z : ℝ ↦ Real.log (1 + Real.exp (-z)) from funext logisticLoss_def]
  exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log
    fun z ↦ (by positivity : 0 < 1 + Real.exp (-z)).ne'

/-- Explicit first derivative of `logisticLoss`: $\ell'(z) = -\frac{e^{-z}}{1 + e^{-z}}$. -/
theorem hasDerivAt_logisticLoss (z : ℝ) :
    HasDerivAt logisticLoss (-Real.exp (-z) / (1 + Real.exp (-z))) z := by
  rw [show logisticLoss = fun w : ℝ ↦ Real.log (1 + Real.exp (-w)) from funext logisticLoss_def]
  have hinner : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp (-w)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp.const_add 1
  exact hinner.log (by positivity)

/-- Derivative formula $\ell'(z) = -\frac{e^{-z}}{1 + e^{-z}}$. -/
theorem deriv_logisticLoss (z : ℝ) :
    deriv logisticLoss z = -Real.exp (-z) / (1 + Real.exp (-z)) :=
  (hasDerivAt_logisticLoss z).deriv

/-- Lipschitz derivative bound $|\ell'(z)| \le 1$. -/
lemma abs_deriv_logisticLoss_le_one (z : ℝ) : |deriv logisticLoss z| ≤ 1 := by
  rw [deriv_logisticLoss, abs_div, abs_neg, abs_of_pos (Real.exp_pos (-z)),
    abs_of_pos (by positivity : 0 < 1 + Real.exp (-z)), div_le_one (by positivity)]
  linarith

/-- Self-boundedness of logistic loss: $|\ell'(z)| \le \ell(z)$. -/
lemma abs_deriv_logisticLoss_le_self (z : ℝ) : |deriv logisticLoss z| ≤ logisticLoss z := by
  rw [deriv_logisticLoss, abs_div, abs_neg, abs_of_pos (Real.exp_pos (-z)),
    abs_of_pos (by positivity : 0 < 1 + Real.exp (-z)), logisticLoss_def]
  have hpos : 0 < 1 + Real.exp (-z) := by positivity
  have h1 : Real.exp (-z) / (1 + Real.exp (-z)) = 1 - (1 + Real.exp (-z))⁻¹ := by
    field_simp [hpos.ne']; ring
  rw [h1]
  exact Real.one_sub_inv_le_log_of_pos hpos

/-- Explicit second derivative of `logisticLoss`: $\ell''(z) = \frac{e^{-z}}{(1 + e^{-z})^2}$. -/
theorem hasDerivAt_deriv_logisticLoss (z : ℝ) :
    HasDerivAt (deriv logisticLoss) (Real.exp (-z) / (1 + Real.exp (-z)) ^ 2) z := by
  rw [show deriv logisticLoss = fun w : ℝ ↦ -Real.exp (-w) / (1 + Real.exp (-w)) from
    funext deriv_logisticLoss]
  have hu0 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have hu : HasDerivAt (fun w : ℝ ↦ -Real.exp (-w)) (Real.exp (-z)) z :=
    (hu0.neg).congr_deriv (neg_neg _)
  have hv : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp (-w)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp.const_add 1
  exact (hu.div hv (by positivity : 1 + Real.exp (-z) ≠ 0)).congr_deriv (by ring)

/-- Second-derivative formula $\ell''(z) = \frac{e^{-z}}{(1 + e^{-z})^2}$. -/
theorem deriv_deriv_logisticLoss (z : ℝ) :
    deriv (deriv logisticLoss) z = Real.exp (-z) / (1 + Real.exp (-z)) ^ 2 :=
  (hasDerivAt_deriv_logisticLoss z).deriv

/-- Convexity of logistic loss: $0 \le \ell''(z)$. -/
lemma deriv_deriv_logisticLoss_nonneg (z : ℝ) : 0 ≤ deriv (deriv logisticLoss) z := by
  rw [deriv_deriv_logisticLoss]; positivity

/-- Smoothness bound $\ell''(z) \le \frac{1}{4}$. -/
lemma deriv_deriv_logisticLoss_le (z : ℝ) : deriv (deriv logisticLoss) z ≤ 1 / 4 := by
  rw [deriv_deriv_logisticLoss, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - Real.exp (-z))]

/-! ### 4. Sample Loss, Empirical Risk, and Leave-One-Out Risk Calculus & Bounds -/

/-- Smoothness of the sample loss $\ell_i(\widetilde{\boldsymbol{\theta}})$. -/
theorem contDiff_sampleLoss {H T d : ℕ} {n : WithTop ℕ∞}
    (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ) :
    ContDiff ℝ n (sampleLoss (H := H) X y) := by
  rw [show sampleLoss (H := H) X y = fun θ ↦ logisticLoss (y * multiHeadAttn X θ) from
    funext (sampleLoss_def X y)]
  exact contDiff_logisticLoss.comp (contDiff_const.mul (contDiff_multiHeadAttn X))

/-- Smoothness of the empirical risk $\widehat{L}(\widetilde{\boldsymbol{\theta}})$. -/
theorem contDiff_empiricalRisk {n H T d : ℕ} {m : WithTop ℕ∞}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) :
    ContDiff ℝ m (empiricalRisk (H := H) S) := by
  rw [show empiricalRisk (H := H) S =
      fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ from
    funext (empiricalRisk_def S)]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_sampleLoss (S i).1 (S i).2)

/-- Smoothness of the leave-one-out empirical risk $\widehat{L}^{\neg i}$. -/
theorem contDiff_looEmpiricalRisk {n H T d : ℕ} {m : WithTop ℕ∞}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) :
    ContDiff ℝ m (looEmpiricalRisk (H := H) S i) := by
  rw [show looEmpiricalRisk (H := H) S i =
      fun θ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ from
    funext (looEmpiricalRisk_def S i)]
  exact contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_sampleLoss (S j).1 (S j).2)

/-- Strict positivity of `sampleLoss`. -/
lemma sampleLoss_pos {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ)
    (θ : MultiHeadSpace H T d) : 0 < sampleLoss X y θ := by
  rw [sampleLoss_def]; exact logisticLoss_pos _

/-- Nonnegativity of `sampleLoss`. -/
lemma sampleLoss_nonneg {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ)
    (θ : MultiHeadSpace H T d) : 0 ≤ sampleLoss X y θ :=
  (sampleLoss_pos X y θ).le

/-- Nonnegativity of `empiricalRisk`. -/
lemma empiricalRisk_nonneg {n H T d : ℕ} (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (θ : MultiHeadSpace H T d) : 0 ≤ empiricalRisk S θ := by
  rw [empiricalRisk_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sampleLoss_nonneg _ _ _)

/-- Strict positivity of `empiricalRisk` when `0 < n`. -/
lemma empiricalRisk_pos {n H T d : ℕ} (hn : 0 < n)
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) :
    0 < empiricalRisk S θ := by
  rw [empiricalRisk_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ sampleLoss_pos (S i).1 (S i).2 θ) hne)

/-- Nonnegativity of `looEmpiricalRisk`. -/
lemma looEmpiricalRisk_nonneg {n H T d : ℕ} (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (i : Fin n) (θ : MultiHeadSpace H T d) : 0 ≤ looEmpiricalRisk S i θ := by
  rw [looEmpiricalRisk_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sampleLoss_nonneg _ _ _)

/-- Decomposition of empirical risk into leave-one-out risk and the dropped sample. -/
lemma empiricalRisk_eq_loo_add {n H T d : ℕ} (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (i : Fin n) (θ : MultiHeadSpace H T d) :
    empiricalRisk S θ =
      looEmpiricalRisk S i θ + (n : ℝ)⁻¹ * sampleLoss (S i).1 (S i).2 θ := by
  rw [empiricalRisk_def, looEmpiricalRisk_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ sampleLoss (S j).1 (S j).2 θ) (Finset.mem_univ i)]
  ring

/-- Leave-one-out empirical risk never exceeds full empirical risk. -/
lemma looEmpiricalRisk_le_empiricalRisk {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (θ : MultiHeadSpace H T d) :
    looEmpiricalRisk S i θ ≤ empiricalRisk S θ := by
  rw [empiricalRisk_eq_loo_add]
  linarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)
    (sampleLoss_nonneg (S i).1 (S i).2 θ)]

/-- Exact Fréchet gradient of `sampleLoss`. -/
theorem hasGradientAt_sampleLoss {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ)
    (θ : MultiHeadSpace H T d) :
    HasGradientAt (sampleLoss X y)
      ((deriv logisticLoss (y * multiHeadAttn X θ) * y) • gradient (multiHeadAttn X) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show sampleLoss X y = fun θ' ↦ logisticLoss (y * multiHeadAttn X θ') from
      funext (sampleLoss_def X y)]
  have hPhi : HasFDerivAt (multiHeadAttn X)
      (InnerProductSpace.toDual ℝ (MultiHeadSpace H T d)
        (gradient (multiHeadAttn X) θ)) θ :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((contDiff_multiHeadAttn (n := 2) X).differentiable (by decide) θ).hasGradientAt)
  have hz : HasFDerivAt (fun θ' ↦ y * multiHeadAttn X θ')
      (y • InnerProductSpace.toDual ℝ (MultiHeadSpace H T d) (gradient (multiHeadAttn X) θ)) θ :=
    hPhi.const_mul y
  have hlog : HasDerivAt logisticLoss (-Real.exp (-(y * multiHeadAttn X θ)) /
      (1 + Real.exp (-(y * multiHeadAttn X θ)))) (y * multiHeadAttn X θ) :=
    hasDerivAt_logisticLoss (y * multiHeadAttn X θ)
  refine (hlog.comp_hasFDerivAt θ hz).congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real, deriv_logisticLoss]
  ring

/-- Gradient formula for `sampleLoss`:
$\nabla \ell_i(\widetilde{\boldsymbol{\theta}}) = \ell'(y_i \widetilde{\Phi}(\mathbf{X}_i;
\widetilde{\boldsymbol{\theta}})) y_i \nabla \widetilde{\Phi}(\mathbf{X}_i;
\widetilde{\boldsymbol{\theta}})$. -/
theorem gradient_sampleLoss {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ)
    (θ : MultiHeadSpace H T d) :
    gradient (sampleLoss X y) θ =
      (deriv logisticLoss (y * multiHeadAttn X θ) * y) • gradient (multiHeadAttn X) θ :=
  (hasGradientAt_sampleLoss X y θ).gradient

/-- Gradient formula for `empiricalRisk`. -/
theorem gradient_empiricalRisk {n H T d : ℕ} (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (θ : MultiHeadSpace H T d) :
    gradient (empiricalRisk S) θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (sampleLoss (S i).1 (S i).2) θ := by
  have hg : HasGradientAt (empiricalRisk S)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (sampleLoss (S i).1 (S i).2) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt,
      show empiricalRisk S = fun θ' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ'
        from funext (empiricalRisk_def S),
      map_smul, map_sum]
    exact (HasFDerivAt.fun_sum fun i _ ↦ hasGradientAt_iff_hasFDerivAt.mp
      (((contDiff_sampleLoss (n := 2) (S i).1 (S i).2).differentiable
        (by decide) θ).hasGradientAt)).const_mul (n : ℝ)⁻¹
  exact hg.gradient

/-- Gradient formula for `looEmpiricalRisk`. -/
theorem gradient_looEmpiricalRisk {n H T d : ℕ} (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (i : Fin n) (θ : MultiHeadSpace H T d) :
    gradient (looEmpiricalRisk S i) θ =
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradient (sampleLoss (S j).1 (S j).2) θ := by
  have hg : HasGradientAt (looEmpiricalRisk S i)
      ((n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradient (sampleLoss (S j).1 (S j).2) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt,
      show looEmpiricalRisk S i =
          fun θ' ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ'
        from funext (looEmpiricalRisk_def S i),
      map_smul, map_sum]
    exact (HasFDerivAt.fun_sum fun j _ ↦ hasGradientAt_iff_hasFDerivAt.mp
      (((contDiff_sampleLoss (n := 2) (S j).1 (S j).2).differentiable
        (by decide) θ).hasGradientAt)).const_mul (n : ℝ)⁻¹
  exact hg.gradient

/-- Gradient decomposition into leave-one-out gradient and the left-out sample gradient. -/
theorem gradient_empiricalRisk_eq_loo_add {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (θ : MultiHeadSpace H T d) :
    gradient (empiricalRisk S) θ =
      gradient (looEmpiricalRisk S i) θ +
        (n : ℝ)⁻¹ • gradient (sampleLoss (S i).1 (S i).2) θ := by
  rw [gradient_empiricalRisk, gradient_looEmpiricalRisk,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ gradient (sampleLoss (S j).1 (S j).2) θ)
      (Finset.mem_univ i),
    smul_add, add_comm]

/-- Scalar homogeneity of `TauCeti.hessianOperator` for $C^2$ functions. -/
lemma hessianOperator_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    TauCeti.hessianOperator (fun y ↦ c * f y) x v = c • TauCeti.hessianOperator f x v := by
  have hgrad : gradient (fun y ↦ c * f y) = fun y ↦ c • gradient f y := by
    ext y
    have hfy : HasGradientAt f (gradient f y) y :=
      (hf.differentiable (by decide) y).hasGradientAt
    have hcy : HasGradientAt (fun z ↦ c * f z) (c • gradient f y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hasGradientAt_iff_hasFDerivAt.mp hfy).const_mul c
    exact hcy.gradient
  have h1 : HasFDerivAt (gradient (fun y ↦ c * f y))
      (TauCeti.hessianOperator (fun y ↦ c * f y) x) x :=
    (contDiff_const.mul hf).contDiffAt.hasFDerivAt_gradient
  have h2 : HasFDerivAt (gradient (fun y ↦ c * f y)) (c • TauCeti.hessianOperator f x) x := by
    rw [hgrad]
    exact (hf.contDiffAt.hasFDerivAt_gradient).const_smul c
  exact congrArg (fun L : E →L[ℝ] E ↦ L v) (h1.unique h2)

/-- Additivity of `TauCeti.hessianOperator` over finite sums of $C^2$ functions. -/
lemma hessianOperator_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i))
    (x v : E) :
    TauCeti.hessianOperator (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, TauCeti.hessianOperator (f i) x v := by
  have hgrad : gradient (fun y ↦ ∑ i ∈ s, f i y) = fun y ↦ ∑ i ∈ s, gradient (f i) y := by
    ext y
    have hsy : HasGradientAt (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, gradient (f i) y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sum]
      exact HasFDerivAt.fun_sum fun i hi ↦
        hasGradientAt_iff_hasFDerivAt.mp ((hf i hi).differentiable (by decide) y).hasGradientAt
    exact hsy.gradient
  have h1 : HasFDerivAt (gradient (fun y ↦ ∑ i ∈ s, f i y))
      (TauCeti.hessianOperator (fun y ↦ ∑ i ∈ s, f i y) x) x :=
    (ContDiff.sum fun i hi ↦ hf i hi).contDiffAt.hasFDerivAt_gradient
  have h2 : HasFDerivAt (gradient (fun y ↦ ∑ i ∈ s, f i y))
      (∑ i ∈ s, TauCeti.hessianOperator (f i) x) x := by
    rw [hgrad]
    exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).contDiffAt.hasFDerivAt_gradient
  simpa only [sum_apply] using congrArg (fun L : E →L[ℝ] E ↦ L v) (h1.unique h2)

/-- Lower bound on `minHessianEigenval` from a uniform quadratic-form lower bound. -/
lemma minHessianEigenval_ge_of_forall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : E, -c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    -c ≤ minHessianEigenval f x := by
  rw [minHessianEigenval_def, ContinuousLinearMap.subspaceMinEigenvalue_def]
  set S := (fun u : E ↦ ⟪u, TauCeti.hessianOperator f x u⟫_ℝ) ''
    ((⊤ : Submodule ℝ E) ∩ Metric.sphere (0 : E) 1)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sInf_empty]; linarith
  · refine le_csInf hne ?_
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have h1 := h u
    rw [hu, one_pow, mul_one, real_inner_comm] at h1
    exact h1

/-- Quadratic form of the Hessian of `sampleLoss`:
$\langle \nabla^2 \ell_i(\boldsymbol{\theta}) v, v \rangle =
\ell''(y \widetilde{\Phi}) \langle y \nabla \widetilde{\Phi}, v \rangle^2 +
y \ell'(y \widetilde{\Phi}) \langle \nabla^2 \widetilde{\Phi} v, v \rangle$. -/
theorem inner_hessianOperator_sampleLoss_self {H T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ) (θ v : MultiHeadSpace H T d) :
    ⟪TauCeti.hessianOperator (sampleLoss X y) θ v, v⟫_ℝ =
      y ^ 2 * deriv (deriv logisticLoss) (y * multiHeadAttn X θ) *
        ⟪gradient (multiHeadAttn X) θ, v⟫_ℝ ^ 2 +
      y * deriv logisticLoss (y * multiHeadAttn X θ) *
        ⟪TauCeti.hessianOperator (multiHeadAttn X) θ v, v⟫_ℝ := by
  set z : MultiHeadSpace H T d → ℝ := fun θ' ↦ y * multiHeadAttn X θ'
  have hz_cd : ContDiff ℝ 2 z := contDiff_const.mul (contDiff_multiHeadAttn X)
  rw [show sampleLoss X y = logisticLoss ∘ z from funext (sampleLoss_def X y),
    TauCeti.inner_hessianOperator_left,
    TauCeti.fderiv_fderiv_scalar_comp_apply contDiff_logisticLoss.contDiffAt hz_cd.contDiffAt v v]
  have hf1 : fderiv ℝ z θ v = y * ⟪gradient (multiHeadAttn X) θ, v⟫_ℝ := by
    have hPhi : HasGradientAt (multiHeadAttn X) (gradient (multiHeadAttn X) θ) θ :=
      ((contDiff_multiHeadAttn (n := 2) X).differentiable (by decide) θ).hasGradientAt
    have hfg : HasFDerivAt z
        (y • InnerProductSpace.toDual ℝ (MultiHeadSpace H T d)
          (gradient (multiHeadAttn X) θ)) θ :=
      (hasGradientAt_iff_hasFDerivAt.mp hPhi).const_mul y
    rw [hfg.fderiv]
    simp [smul_eq_mul]
  have hf2 : fderiv ℝ (fderiv ℝ z) θ v v =
      y * ⟪TauCeti.hessianOperator (multiHeadAttn X) θ v, v⟫_ℝ := by
    rw [← TauCeti.inner_hessianOperator_left,
      hessianOperator_const_mul y (contDiff_multiHeadAttn X) θ v, inner_smul_left,
      RCLike.conj_to_real]
  have hit : iteratedDeriv 2 logisticLoss (z θ) = deriv (deriv logisticLoss) (z θ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hf1, hf2, hit]
  simp only [smul_eq_mul, z]
  ring

/-- Hessian operator action of `empiricalRisk`. -/
theorem hessianOperator_empiricalRisk_apply {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ v : MultiHeadSpace H T d) :
    TauCeti.hessianOperator (empiricalRisk S) θ v =
      (n : ℝ)⁻¹ • ∑ i : Fin n, TauCeti.hessianOperator (sampleLoss (S i).1 (S i).2) θ v := by
  rw [show empiricalRisk S =
      fun θ' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ' from
    funext (empiricalRisk_def S),
    hessianOperator_const_mul (n : ℝ)⁻¹ (ContDiff.sum fun i _ ↦ contDiff_sampleLoss _ _) θ v,
    hessianOperator_sum Finset.univ (fun i _ ↦ contDiff_sampleLoss (S i).1 (S i).2) θ v]

/-- Hessian operator action of `looEmpiricalRisk`. -/
theorem hessianOperator_looEmpiricalRisk_apply {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (θ v : MultiHeadSpace H T d) :
    TauCeti.hessianOperator (looEmpiricalRisk S i) θ v =
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        TauCeti.hessianOperator (sampleLoss (S j).1 (S j).2) θ v := by
  rw [show looEmpiricalRisk S i =
      fun θ' ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ' from
    funext (looEmpiricalRisk_def S i),
    hessianOperator_const_mul (n : ℝ)⁻¹ (ContDiff.sum fun j _ ↦ contDiff_sampleLoss _ _) θ v,
    hessianOperator_sum (Finset.univ.erase i) (fun j _ ↦ contDiff_sampleLoss (S j).1 (S j).2) θ v]

/-- Quadratic form of the Hessian of `empiricalRisk`. -/
theorem inner_hessianOperator_empiricalRisk_self {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ v : MultiHeadSpace H T d) :
    ⟪TauCeti.hessianOperator (empiricalRisk S) θ v, v⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ⟪TauCeti.hessianOperator (sampleLoss (S i).1 (S i).2) θ v, v⟫_ℝ := by
  rw [hessianOperator_empiricalRisk_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]

/-- Quadratic form of the Hessian of `looEmpiricalRisk`. -/
theorem inner_hessianOperator_looEmpiricalRisk_self {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (θ v : MultiHeadSpace H T d) :
    ⟪TauCeti.hessianOperator (looEmpiricalRisk S i) θ v, v⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        ⟪TauCeti.hessianOperator (sampleLoss (S j).1 (S j).2) θ v, v⟫_ℝ := by
  rw [hessianOperator_looEmpiricalRisk_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]

private lemma sq_eq_one_of_pm_one {y : ℝ} (hy : y = 1 ∨ y = -1) : y ^ 2 = 1 := by
  rcases hy with rfl | rfl <;> norm_num

private lemma abs_eq_one_of_pm_one {y : ℝ} (hy : y = 1 ∨ y = -1) : |y| = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Tight self-bounded gradient norm bound for `sampleLoss`. -/
theorem norm_gradient_sampleLoss_le {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (sampleLoss X y) θ‖ ≤
      Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1) * sampleLoss X y θ := by
  have hXY' := isBoundedTokenPair_iff.mp hXY
  rw [gradient_sampleLoss, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_eq_one_of_pm_one hXY'.1, mul_one, sampleLoss_def]
  exact (mul_le_mul (abs_deriv_logisticLoss_le_self _)
    (norm_gradient_multiHeadAttn_le_of_bounded hXY'.2.1 hXY'.2.2 θ)
    (norm_nonneg _) (logisticLoss_nonneg _)).trans_eq (mul_comm _ _)

/-- Relaxed `beta1` self-bounded gradient norm bound for `sampleLoss`. -/
theorem norm_gradient_sampleLoss_le_beta1 {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (sampleLoss X y) θ‖ ≤ beta1 R θ * sampleLoss X y θ := by
  refine le_trans (norm_gradient_sampleLoss_le hXY θ) ?_
  rw [isBoundedTokenPair_iff] at hXY
  have hR0 : 0 ≤ R := by linarith [hXY.2.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hsl := sampleLoss_nonneg X y θ
  rw [beta1_def]; gcongr

/-- Tight Lipschitz gradient norm bound for `sampleLoss` (using $|\ell'| \le 1$). -/
theorem norm_gradient_sampleLoss_le_lipschitz {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (sampleLoss X y) θ‖ ≤ Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1) := by
  rw [isBoundedTokenPair_iff] at hXY
  rw [gradient_sampleLoss, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_eq_one_of_pm_one hXY.1, mul_one]
  exact le_trans (mul_le_mul_of_nonneg_right (abs_deriv_logisticLoss_le_one _) (norm_nonneg _))
    (by simpa using norm_gradient_multiHeadAttn_le_of_bounded hXY.2.1 hXY.2.2 θ)

/-- Relaxed `beta1` Lipschitz gradient norm bound for `sampleLoss`. -/
theorem norm_gradient_sampleLoss_le_beta1_lipschitz {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (sampleLoss X y) θ‖ ≤ beta1 R θ := by
  refine le_trans (norm_gradient_sampleLoss_le_lipschitz hXY θ) ?_
  rw [isBoundedTokenPair_iff] at hXY
  have hR0 : 0 ≤ R := by linarith [hXY.2.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  rw [beta1_def]; gcongr

/-- Local Lipschitzness of `sampleLoss` on balls $\{ \theta \mid \|\theta\|_{2,\infty} \le M \}$. -/
theorem abs_sampleLoss_sub_le_of_maxHeadNorm_le {H T d : ℕ} {R y M : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    {θ₁ θ₂ : MultiHeadSpace H T d} (h1 : maxHeadNorm θ₁ ≤ M) (h2 : maxHeadNorm θ₂ ≤ M) :
    |sampleLoss X y θ₁ - sampleLoss X y θ₂| ≤
      Real.sqrt T * R * (2 * R ^ 2 * M + 1) * ‖θ₁ - θ₂‖ := by
  set S : Set (MultiHeadSpace H T d) := {θ | maxHeadNorm θ ≤ M}
  have hconv : Convex ℝ S := by
    intro x hx y' hy' a b ha hb hab
    change maxHeadNorm (a • x + b • y') ≤ M
    refine le_trans (maxHeadNorm_add_le _ _) ?_
    rw [maxHeadNorm_smul, maxHeadNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hM1 : a * maxHeadNorm x ≤ a * M := mul_le_mul_of_nonneg_left hx ha
    have hM2 : b * maxHeadNorm y' ≤ b * M := mul_le_mul_of_nonneg_left hy' hb
    have hsum : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith
  have hXY' := isBoundedTokenPair_iff.mp hXY
  have hR0 : 0 ≤ R := by linarith [hXY'.2.1]
  have hf_diff : Differentiable ℝ (sampleLoss (H := H) X y) :=
    (contDiff_sampleLoss (n := 2) X y).differentiable (by decide)
  have hfderiv : ∀ θ ∈ S, ‖fderiv ℝ (sampleLoss X y) θ‖ ≤
      Real.sqrt T * R * (2 * R ^ 2 * M + 1) := fun θ hθ ↦ by
    have hfd : fderiv ℝ (sampleLoss X y) θ =
        InnerProductSpace.toDual ℝ (MultiHeadSpace H T d) (gradient (sampleLoss X y) θ) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hf_diff θ).hasGradientAt).fderiv
    rw [hfd, LinearIsometryEquiv.norm_map]
    refine le_trans (norm_gradient_sampleLoss_le_lipschitz hXY θ) ?_
    have hm : maxHeadUNorm θ ≤ M := le_trans (maxHeadUNorm_le_maxHeadNorm θ) hθ
    gcongr
  have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le (fun θ _ ↦ hf_diff θ) hfderiv h2 h1
  simpa [Real.norm_eq_abs] using hmvt

private lemma abs_quad_le_of_opNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →L[ℝ] E} {B : ℝ} (hB : ‖L‖ ≤ B) (v : E) : |⟪L v, v⟫_ℝ| ≤ B * ‖v‖ ^ 2 :=
  ((abs_real_inner_le_norm (L v) v).trans (mul_le_mul_of_nonneg_right (L.le_opNorm v)
    (norm_nonneg v))).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (norm_nonneg v)) (norm_nonneg v)).trans_eq (by ring))

/-- Tight spectral-norm bound on the Hessian of `sampleLoss`. -/
theorem norm_hessianOperator_sampleLoss_le {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (sampleLoss X y) θ‖ ≤
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) +
      ((T : ℝ) * R ^ 2 / 4) * (2 * R ^ 2 * maxHeadUNorm θ + 1) ^ 2 := by
  have hXY' := isBoundedTokenPair_iff.mp hXY
  have hR0 : 0 ≤ R := by linarith [hXY'.2.1]
  have hU := maxHeadUNorm_nonneg θ
  set C_H := (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
    (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1)
  set C_g := Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1)
  have hC_H : 0 ≤ C_H := by positivity
  have hC_g : 0 ≤ C_g := by positivity
  have hcg_sq : (1 / 4 : ℝ) * C_g ^ 2 =
      ((T : ℝ) * R ^ 2 / 4) * (2 * R ^ 2 * maxHeadUNorm θ + 1) ^ 2 := by
    dsimp only [C_g]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
  rw [← hcg_sq]
  have hSA := (contDiff_sampleLoss (H := H) X y).contDiffAt.isSelfAdjoint_hessianOperator (x := θ)
  refine opNorm_le_of_isSelfAdjoint hSA (by positivity) fun v ↦ ?_
  rw [inner_hessianOperator_sampleLoss_self, sq_eq_one_of_pm_one hXY'.1, one_mul]
  have h1 : |deriv (deriv logisticLoss) (y * multiHeadAttn X θ) *
      ⟪gradient (multiHeadAttn X) θ, v⟫_ℝ ^ 2| ≤ (1 / 4 : ℝ) * C_g ^ 2 * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (deriv_deriv_logisticLoss_nonneg _), abs_sq]
    have hcs : |⟪gradient (multiHeadAttn X) θ, v⟫_ℝ| ^ 2 ≤ C_g ^ 2 * ‖v‖ ^ 2 := by
      have h0 := le_trans (abs_real_inner_le_norm (gradient (multiHeadAttn X) θ) v)
        (mul_le_mul_of_nonneg_right (norm_gradient_multiHeadAttn_le hXY θ) (norm_nonneg v))
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hmul := mul_le_mul (deriv_deriv_logisticLoss_le (y * multiHeadAttn X θ)) hcs
      (sq_nonneg _) (by norm_num)
    rw [sq_abs] at hmul; linarith
  have h2 : |y * deriv logisticLoss (y * multiHeadAttn X θ) *
      ⟪TauCeti.hessianOperator (multiHeadAttn X) θ v, v⟫_ℝ| ≤ C_H * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_eq_one_of_pm_one hXY'.1, one_mul]
    have hquad := abs_quad_le_of_opNorm_le (norm_hessianOperator_multiHeadAttn_le hXY θ) v
    exact (mul_le_mul (abs_deriv_logisticLoss_le_one (y * multiHeadAttn X θ)) hquad
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hadd := abs_add_le
    (deriv (deriv logisticLoss) (y * multiHeadAttn X θ) * ⟪gradient (multiHeadAttn X) θ, v⟫_ℝ ^ 2)
    (y * deriv logisticLoss (y * multiHeadAttn X θ) *
      ⟪TauCeti.hessianOperator (multiHeadAttn X) θ v, v⟫_ℝ)
  linarith

/-- Relaxed `beta2` spectral-norm bound on the Hessian of `sampleLoss`. -/
theorem norm_hessianOperator_sampleLoss_le_beta2 {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (sampleLoss X y) θ‖ ≤ beta2 R θ := by
  refine le_trans (norm_hessianOperator_sampleLoss_le hXY θ) ?_
  rw [isBoundedTokenPair_iff] at hXY
  have hR0 : 0 ≤ R := by linarith [hXY.2.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hU := maxHeadUNorm_nonneg θ
  have hid : (Real.sqrt H)⁻¹ * beta3 R θ + (1 / 4 : ℝ) * beta1 R θ ^ 2 =
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1) +
      ((T : ℝ) * R ^ 2 / 4) * (2 * R ^ 2 * maxHeadNorm θ + 1) ^ 2 := by
    rw [beta3_def, beta1_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
  rw [beta2_def, hid]; gcongr

private lemma inner_hessianOperator_sampleLoss_self_ge {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ v : MultiHeadSpace H T d) :
    -((2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) * sampleLoss X y θ) * ‖v‖ ^ 2 ≤
      ⟪TauCeti.hessianOperator (sampleLoss X y) θ v, v⟫_ℝ := by
  have hXY' := isBoundedTokenPair_iff.mp hXY
  have hR0 : 0 ≤ R := by linarith [hXY'.2.1]
  have hU := maxHeadUNorm_nonneg θ
  set C_H := (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
    (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1)
  have hC_H : 0 ≤ C_H := by positivity
  rw [inner_hessianOperator_sampleLoss_self, sq_eq_one_of_pm_one hXY'.1, one_mul]
  have hpsd : 0 ≤ deriv (deriv logisticLoss) (y * multiHeadAttn X θ) *
      ⟪gradient (multiHeadAttn X) θ, v⟫_ℝ ^ 2 :=
    mul_nonneg (deriv_deriv_logisticLoss_nonneg _) (sq_nonneg _)
  have hlin : |y * deriv logisticLoss (y * multiHeadAttn X θ) *
      ⟪TauCeti.hessianOperator (multiHeadAttn X) θ v, v⟫_ℝ| ≤
      C_H * sampleLoss X y θ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_eq_one_of_pm_one hXY'.1, one_mul]
    have hquad := abs_quad_le_of_opNorm_le (norm_hessianOperator_multiHeadAttn_le hXY θ) v
    exact (mul_le_mul (abs_deriv_logisticLoss_le_self (y * multiHeadAttn X θ)) hquad
      (abs_nonneg _) (logisticLoss_nonneg _)).trans_eq (by rw [sampleLoss_def]; ring)
  linarith [(abs_le.mp hlin).1]

/-- Tight lower bound on `minHessianEigenval` of `sampleLoss`. -/
theorem minHessianEigenval_sampleLoss_ge {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    -((2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) * sampleLoss X y θ) ≤
      minHessianEigenval (sampleLoss X y) θ := by
  rw [isBoundedTokenPair_iff] at hXY
  have hR0 : 0 ≤ R := by linarith [hXY.2.1]
  have hU := maxHeadUNorm_nonneg θ
  have hsl := sampleLoss_nonneg X y θ
  exact minHessianEigenval_ge_of_forall (by positivity)
    (inner_hessianOperator_sampleLoss_self_ge (isBoundedTokenPair_iff.mpr hXY) θ)

/-- Relaxed `beta3` lower bound on `minHessianEigenval` of `sampleLoss`. -/
theorem minHessianEigenval_sampleLoss_ge_beta3 {H T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : MultiHeadSpace H T d) :
    -(Real.sqrt H)⁻¹ * beta3 R θ * sampleLoss X y θ ≤
      minHessianEigenval (sampleLoss X y) θ := by
  refine le_trans ?_ (minHessianEigenval_sampleLoss_ge hXY θ)
  rw [isBoundedTokenPair_iff] at hXY
  have hR0 : 0 ≤ R := by linarith [hXY.2.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hsl := sampleLoss_nonneg X y θ
  rw [beta3_def]
  have hid : -(Real.sqrt H)⁻¹ *
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1)) * sampleLoss X y θ =
      -((2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1) * sampleLoss X y θ) := by
    ring
  rw [hid]
  exact neg_le_neg (by gcongr)

/-- Tight self-bounded gradient norm bound for `empiricalRisk`. -/
theorem norm_gradient_empiricalRisk_le {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (empiricalRisk S) θ‖ ≤
      Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1) * empiricalRisk S θ := by
  rw [isBoundedSampleSet_iff] at hS
  rw [gradient_empiricalRisk, norm_smul, Real.norm_of_nonneg (by positivity), empiricalRisk_def]
  have hR0 : 0 ≤ R := by linarith [hS.1]
  have hU := maxHeadUNorm_nonneg θ
  set B : ℝ := Real.sqrt T * R * (2 * R ^ 2 * maxHeadUNorm θ + 1)
  have hsum : ‖∑ i : Fin n, gradient (sampleLoss (S i).1 (S i).2) θ‖ ≤
      B * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ := by
    rw [Finset.mul_sum]
    exact le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum fun i _ ↦ norm_gradient_sampleLoss_le (hS.2 i) θ)
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, gradient (sampleLoss (S i).1 (S i).2) θ‖
      ≤ (n : ℝ)⁻¹ * (B * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B * ((n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ) := by ring

private lemma inv_nat_mul_sum_le {n : ℕ} (s : Finset (Fin n)) {f : Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : (n : ℝ)⁻¹ * ∑ i ∈ s, f i ≤ c := by
  have hsum : ∑ i ∈ s, f i ≤ (s.card : ℝ) * c :=
    (Finset.sum_le_sum hf).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hcard : (n : ℝ)⁻¹ * (s.card : ℝ) ≤ 1 := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsc : (s.card : ℝ) ≤ n := by exact_mod_cast s.card_le_univ.trans_eq (Fintype.card_fin n)
      calc (n : ℝ)⁻¹ * (s.card : ℝ) ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = 1 := inv_mul_cancel₀ hn0.ne'
  calc (n : ℝ)⁻¹ * ∑ i ∈ s, f i ≤ (n : ℝ)⁻¹ * ((s.card : ℝ) * c) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((n : ℝ)⁻¹ * (s.card : ℝ)) * c := by ring
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right hcard hc
    _ = c := one_mul _

/-- Tight spectral-norm bound on the Hessian of `empiricalRisk`. -/
theorem norm_hessianOperator_empiricalRisk_le {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (empiricalRisk S) θ‖ ≤
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) +
      ((T : ℝ) * R ^ 2 / 4) * (2 * R ^ 2 * maxHeadUNorm θ + 1) ^ 2 := by
  rw [isBoundedSampleSet_iff] at hS
  have hR0 : 0 ≤ R := by linarith [hS.1]
  have hU := maxHeadUNorm_nonneg θ
  set B : ℝ :=
    (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
      (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) +
    ((T : ℝ) * R ^ 2 / 4) * (2 * R ^ 2 * maxHeadUNorm θ + 1) ^ 2
  have hB : 0 ≤ B := by positivity
  have hSA := (contDiff_empiricalRisk (H := H) S).contDiffAt.isSelfAdjoint_hessianOperator (x := θ)
  refine opNorm_le_of_isSelfAdjoint hSA hB fun v ↦ ?_
  rw [inner_hessianOperator_empiricalRisk_self, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
    (inv_nat_mul_sum_le Finset.univ (by positivity) fun i _ ↦
      abs_quad_le_of_opNorm_le (norm_hessianOperator_sampleLoss_le (hS.2 i) θ) v)

/-- Tight lower bound on `minHessianEigenval` of `empiricalRisk`. -/
theorem minHessianEigenval_empiricalRisk_ge {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) :
    -((2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1) * empiricalRisk S θ) ≤
      minHessianEigenval (empiricalRisk S) θ := by
  rw [isBoundedSampleSet_iff] at hS
  have hR0 : 0 ≤ R := by linarith [hS.1]
  have hU := maxHeadUNorm_nonneg θ
  have hL := empiricalRisk_nonneg S θ
  set C_H := (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
    (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1)
  refine minHessianEigenval_ge_of_forall (by positivity) fun v ↦ ?_
  rw [inner_hessianOperator_empiricalRisk_self, empiricalRisk_def]
  have hsum : ∑ i : Fin n, -(C_H * sampleLoss (S i).1 (S i).2 θ) * ‖v‖ ^ 2 ≤
      ∑ i : Fin n, ⟪TauCeti.hessianOperator (sampleLoss (S i).1 (S i).2) θ v, v⟫_ℝ :=
    Finset.sum_le_sum fun i _ ↦ inner_hessianOperator_sampleLoss_self_ge (hS.2 i) θ v
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ)⁻¹)
  have hlhs : (n : ℝ)⁻¹ * ∑ i : Fin n, -(C_H * sampleLoss (S i).1 (S i).2 θ) * ‖v‖ ^ 2 =
      -(C_H * ((n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ)) * ‖v‖ ^ 2 := by
    rw [← Finset.sum_mul]; simp_rw [neg_mul]; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  linarith

/-- Relaxed `beta1` self-bounded gradient norm bound for `empiricalRisk`. -/
theorem norm_gradient_empiricalRisk_le_beta1 {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (empiricalRisk S) θ‖ ≤ beta1 R θ * empiricalRisk S θ := by
  refine le_trans (norm_gradient_empiricalRisk_le hS θ) ?_
  rw [isBoundedSampleSet_iff] at hS
  have hR0 : 0 ≤ R := by linarith [hS.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hL := empiricalRisk_nonneg S θ
  rw [beta1_def]; gcongr

/-- Relaxed `beta1` Lipschitz gradient norm bound for `empiricalRisk`. -/
theorem norm_gradient_empiricalRisk_le_beta1_lipschitz {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) :
    ‖gradient (empiricalRisk S) θ‖ ≤ beta1 R θ := by
  rw [isBoundedSampleSet_iff] at hS
  have hR0 : 0 ≤ R := by linarith [hS.1]
  rw [gradient_empiricalRisk, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    (inv_nat_mul_sum_le Finset.univ (beta1_nonneg hR0 θ) fun i _ ↦
      norm_gradient_sampleLoss_le_beta1_lipschitz (hS.2 i) θ)

/-- Relaxed `beta2` Hessian spectral-norm bound for `empiricalRisk`. -/
theorem norm_hessianOperator_empiricalRisk_le_beta2 {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (empiricalRisk S) θ‖ ≤ beta2 R θ := by
  refine le_trans (norm_hessianOperator_empiricalRisk_le hS θ) ?_
  rw [isBoundedSampleSet_iff] at hS
  have hR0 : 0 ≤ R := by linarith [hS.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hU := maxHeadUNorm_nonneg θ
  have hid : (Real.sqrt H)⁻¹ * beta3 R θ + (1 / 4 : ℝ) * beta1 R θ ^ 2 =
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1) +
      ((T : ℝ) * R ^ 2 / 4) * (2 * R ^ 2 * maxHeadNorm θ + 1) ^ 2 := by
    rw [beta3_def, beta1_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
  rw [beta2_def, hid]; gcongr

/-- Relaxed `beta3` lower bound on `minHessianEigenval` of `empiricalRisk`. -/
theorem minHessianEigenval_empiricalRisk_ge_beta3 {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) :
    -(Real.sqrt H)⁻¹ * beta3 R θ * empiricalRisk S θ ≤
      minHessianEigenval (empiricalRisk S) θ := by
  refine le_trans ?_ (minHessianEigenval_empiricalRisk_ge hS θ)
  rw [isBoundedSampleSet_iff] at hS
  have hR0 : 0 ≤ R := by linarith [hS.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hL := empiricalRisk_nonneg S θ
  rw [beta3_def]
  have hid : -(Real.sqrt H)⁻¹ *
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1)) * empiricalRisk S θ =
      -((2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1) * empiricalRisk S θ) := by ring
  rw [hid]; exact neg_le_neg (by gcongr)

/-- Relaxed `beta1` self-bounded gradient norm bound for `looEmpiricalRisk`. -/
theorem norm_gradient_looEmpiricalRisk_le_beta1 {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (i : Fin n) (θ : MultiHeadSpace H T d) :
    ‖gradient (looEmpiricalRisk S i) θ‖ ≤ beta1 R θ * looEmpiricalRisk S i θ := by
  rw [isBoundedSampleSet_iff] at hS
  rw [gradient_looEmpiricalRisk, norm_smul, Real.norm_of_nonneg (by positivity),
    looEmpiricalRisk_def]
  have hR0 : 0 ≤ R := by linarith [hS.1]
  have hsum : ‖∑ j ∈ Finset.univ.erase i, gradient (sampleLoss (S j).1 (S j).2) θ‖ ≤
      beta1 R θ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ := by
    rw [Finset.mul_sum]
    exact le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum fun j _ ↦ norm_gradient_sampleLoss_le_beta1 (hS.2 j) θ)
  calc (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, gradient (sampleLoss (S j).1 (S j).2) θ‖
      ≤ (n : ℝ)⁻¹ * (beta1 R θ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = beta1 R θ * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ) := by
        ring

/-- Relaxed `beta1` Lipschitz gradient norm bound for `looEmpiricalRisk`. -/
theorem norm_gradient_looEmpiricalRisk_le_beta1_lipschitz {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (i : Fin n) (θ : MultiHeadSpace H T d) :
    ‖gradient (looEmpiricalRisk S i) θ‖ ≤ beta1 R θ := by
  rw [isBoundedSampleSet_iff] at hS
  have hR0 : 0 ≤ R := by linarith [hS.1]
  rw [gradient_looEmpiricalRisk, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    (inv_nat_mul_sum_le (Finset.univ.erase i) (beta1_nonneg hR0 θ) fun j _ ↦
      norm_gradient_sampleLoss_le_beta1_lipschitz (hS.2 j) θ)

/-- Relaxed `beta2` Hessian spectral-norm bound for `looEmpiricalRisk`. -/
theorem norm_hessianOperator_looEmpiricalRisk_le_beta2 {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (i : Fin n) (θ : MultiHeadSpace H T d) :
    ‖TauCeti.hessianOperator (looEmpiricalRisk S i) θ‖ ≤ beta2 R θ := by
  have hS' := isBoundedSampleSet_iff.mp hS
  have hR0 : 0 ≤ R := by linarith [hS'.1]
  have hB : 0 ≤ beta2 R θ := beta2_nonneg hR0 θ
  have hSA := (contDiff_looEmpiricalRisk (H := H) S i).contDiffAt.isSelfAdjoint_hessianOperator
    (x := θ)
  refine opNorm_le_of_isSelfAdjoint hSA hB fun v ↦ ?_
  rw [inner_hessianOperator_looEmpiricalRisk_self, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
    (inv_nat_mul_sum_le (Finset.univ.erase i) (by positivity) fun j _ ↦
      abs_quad_le_of_opNorm_le (norm_hessianOperator_sampleLoss_le_beta2 (hS'.2 j) θ) v)

/-- Relaxed `beta3` lower bound on `minHessianEigenval` of `looEmpiricalRisk`. -/
theorem minHessianEigenval_looEmpiricalRisk_ge_beta3 {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (i : Fin n) (θ : MultiHeadSpace H T d) :
    -(Real.sqrt H)⁻¹ * beta3 R θ * looEmpiricalRisk S i θ ≤
      minHessianEigenval (looEmpiricalRisk S i) θ := by
  have hS' := isBoundedSampleSet_iff.mp hS
  have hR0 : 0 ≤ R := by linarith [hS'.1]
  have hm := maxHeadUNorm_le_maxHeadNorm θ
  have hL := looEmpiricalRisk_nonneg S i θ
  have h3 := beta3_nonneg hR0 θ
  set C_H := (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
    (3 * Real.sqrt d * R ^ 2 * maxHeadUNorm θ + 1)
  have hC_le : C_H ≤ (Real.sqrt H)⁻¹ * beta3 R θ := by
    rw [beta3_def]
    have hid : (Real.sqrt H)⁻¹ *
        (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
          (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1)) =
        (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
          (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1) := by ring
    rw [hid]; dsimp only [C_H]; gcongr
  rw [show -(Real.sqrt H)⁻¹ * beta3 R θ * looEmpiricalRisk S i θ =
      -((Real.sqrt H)⁻¹ * beta3 R θ * looEmpiricalRisk S i θ) by ring]
  refine minHessianEigenval_ge_of_forall (f := looEmpiricalRisk S i) (x := θ)
    (c := (Real.sqrt H)⁻¹ * beta3 R θ * looEmpiricalRisk S i θ) (by positivity) fun v ↦ ?_
  rw [inner_hessianOperator_looEmpiricalRisk_self, looEmpiricalRisk_def]
  have hsum : ∑ j ∈ Finset.univ.erase i,
        -((Real.sqrt H)⁻¹ * beta3 R θ * sampleLoss (S j).1 (S j).2 θ) * ‖v‖ ^ 2 ≤
      ∑ j ∈ Finset.univ.erase i,
        ⟪TauCeti.hessianOperator (sampleLoss (S j).1 (S j).2) θ v, v⟫_ℝ :=
    Finset.sum_le_sum fun j _ ↦ by
      have hge := inner_hessianOperator_sampleLoss_self_ge (hS'.2 j) θ v
      have hsl := sampleLoss_nonneg (S j).1 (S j).2 θ
      have hmul : C_H * sampleLoss (S j).1 (S j).2 θ * ‖v‖ ^ 2 ≤
          (Real.sqrt H)⁻¹ * beta3 R θ * sampleLoss (S j).1 (S j).2 θ * ‖v‖ ^ 2 := by gcongr
      linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ)⁻¹)
  have hlhs : (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        -((Real.sqrt H)⁻¹ * beta3 R θ * sampleLoss (S j).1 (S j).2 θ) * ‖v‖ ^ 2 =
      -((Real.sqrt H)⁻¹ * beta3 R θ *
        ((n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ)) * ‖v‖ ^ 2 := by
    rw [← Finset.sum_mul]; simp_rw [neg_mul]; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  linarith

/-! ### 5. Empirical-Risk Derivative Bounds and Counterexample (`eq:logisticlossGandH`) -/

/-- Empirical-risk average first-derivative self-boundedness:
$\frac{1}{n}\sum_i |\ell'(y_i \widetilde{\Phi}(\mathbf{X}_i;\theta))| \le \widehat{L}(\theta)$. -/
theorem empiricalRisk_abs_deriv_le_self {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |deriv logisticLoss ((S i).2 * multiHeadAttn (S i).1 θ)| ≤
      empiricalRisk S θ := by
  rw [empiricalRisk_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
    simpa [sampleLoss_def] using abs_deriv_logisticLoss_le_self ((S i).2 * multiHeadAttn (S i).1 θ))
    (by positivity)

/-- Uniform unit bound
$\frac{1}{n}\sum_i |\ell'(y_i \widetilde{\Phi}(\mathbf{X}_i;\theta))| \le 1$. -/
theorem empiricalRisk_abs_deriv_le_one {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |deriv logisticLoss ((S i).2 * multiHeadAttn (S i).1 θ)| ≤ 1 :=
  inv_nat_mul_sum_le Finset.univ zero_le_one fun _ _ ↦ abs_deriv_logisticLoss_le_one _

/-- Uniform Hessian loss-derivative bound
$\frac{1}{n}\sum_i |\ell''(y_i \widetilde{\Phi}(\mathbf{X}_i;\theta))| \le 1/4$. -/
theorem empiricalRisk_abs_deriv_deriv_le {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        |deriv (deriv logisticLoss) ((S i).2 * multiHeadAttn (S i).1 θ)| ≤ 1 / 4 :=
  inv_nat_mul_sum_le Finset.univ (by norm_num) fun _ _ ↦ by
    rw [abs_of_nonneg (deriv_deriv_logisticLoss_nonneg _)]; exact deriv_deriv_logisticLoss_le _

/-- Counterexample showing $\widehat{L}(\boldsymbol{\theta}) \le 1$ in `eq:logisticlossGandH`
(`v1_hessian_bounds_appendix.tex:15`) fails under Assumption `ass:features`. -/
theorem empiricalRisk_le_one_false :
    ∃ (S : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ × ℝ) (θ : MultiHeadSpace 1 1 1),
      IsBoundedSampleSet 1 S ∧ 1 < empiricalRisk S θ := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let S : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ × ℝ := fun _ ↦ (X, 1)
  let θ : MultiHeadSpace 1 1 1 := WithLp.toLp 2 fun idx ↦ match idx.2 with
    | Sum.inl _ => (-2 : ℝ) | Sum.inr _ => 0
  have hS : IsBoundedSampleSet 1 S := isBoundedSampleSet_iff.mpr ⟨le_rfl, fun _ ↦
    isBoundedTokenPair_iff.mpr ⟨Or.inl rfl, le_rfl, fun t ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, tokenRow_apply, Matrix.of_apply, S, X]
      norm_num⟩⟩
  have hw : projW (headSlice θ 0) = 0 := by ext i j; simp [θ, projW_apply, headSlice_apply]
  have hsm : softmaxVec (0 : Fin 1 → ℝ) 0 = 1 := by
    rw [softmaxVec_apply, Fin.sum_univ_one, div_self (Real.exp_pos _).ne']
  have hattn : multiHeadAttn X θ = -2 := by
    rw [multiHeadAttn_def, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one, inv_one, one_mul,
      singleHeadAttn_def, hw, Matrix.mul_zero, Matrix.zero_mul, matFrobInner_def,
      Fin.sum_univ_one, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, rowSoftmax_apply]
    change projU (headSlice θ 0) 0 0 * (softmaxVec (0 : Fin 1 → ℝ) 0 * X 0 0) = -2
    rw [hsm]; simp [θ, projU_apply, headSlice_apply, X]
  refine ⟨S, θ, hS, ?_⟩
  rw [empiricalRisk_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, sampleLoss_def,
    logisticLoss_def, show (S 0).1 = X from rfl, show (S 0).2 = 1 from rfl, hattn]
  calc (1 : ℝ) < 2 := by norm_num
    _ = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ < Real.log (1 + Real.exp (-(1 * -2))) := by
        rw [show -(1 * (-2 : ℝ)) = 2 by norm_num]
        exact Real.log_lt_log (Real.exp_pos 2) (by linarith [Real.exp_pos (2 : ℝ)])

end Papers.arxiv_2310_12680
