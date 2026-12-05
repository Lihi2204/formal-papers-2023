module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, "A Principle for Global
   Optimization with Gradients", arXiv:2308.09556 (v1), https://arxiv.org/abs/2308.09556.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09556.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Consistency and Rastrigin Residual Bound for Non-Local Gradient Optimization

Formalization of Section 2 (Theorem 2.2 with Remarks i–ii, and Theorem 2.3) of Nils Müller,
*A Principle for Global Optimization with Gradients* (`arXiv:2308.09556v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_09556.integrable_quadGradResidual_smul_of_secondMoment`,
  `Papers.arxiv_2308_09556.integrable_quadGradResidual_of_secondMoment`:
  second-moment integrability of squared gradient residuals for quadratic models under bounded
  disturbances.
* `Papers.arxiv_2308_09556.quadGradResidual_scaledMeasure`:
  change-of-variables formula for `quadGradResidual` under `scaledMeasure`.
* `Papers.arxiv_2308_09556.quadGradResidual_self_le_sq`:
  uniform bound $M^2$ for the population gradient residual at the underlying quadratic $r$.
* `Papers.arxiv_2308_09556.quadGradResidual_affine_lower_bound`:
  quadratic lower bound in $\sigma$ on the residual of any quadratic model $q^*$.
* `Papers.arxiv_2308_09556.consistency_of_con`:
  Theorem 2.2, showing any quadratic $q^*$ satisfying condition `(CON)` is
  suboptimal for all sufficiently large scaling parameters $\sigma \ge \sigma^*$.
* `Papers.arxiv_2308_09556.argmin_sameSecondDeriv_iff_eq_firstDeriv`,
  `Papers.arxiv_2308_09556.argmin_sameSecondDeriv_iff_eq_gradient`:
  Remark (ii) to Theorem 2.2 (using $\Pr_\sigma$), characterizing optimal models
  sharing the second derivative of $r$ when $\int \nabla g \, \mathrm{d}\Pr_\sigma = 0$.
* `Papers.arxiv_2308_09556.hasGradientAt_rastriginDisturbance`,
  `Papers.arxiv_2308_09556.gradient_rastriginDisturbance`:
  exact Fréchet gradient of the Rastrigin-type cosine disturbance $g$.
* `Papers.arxiv_2308_09556.scaledMeasure_multivariateGaussian_zero`:
  scaling law for centered multivariate Gaussian distributions.
* `Papers.arxiv_2308_09556.integral_sin_mul_sin_multivariateGaussian`:
  exact Gaussian trigonometric cross-moment identity via Euler's formula and
  `ProbabilityTheory.charFun_multivariateGaussian` (preserving the factor $1/2$).
* `Papers.arxiv_2308_09556.rastrigin_residual_bound_sharp`,
  `Papers.arxiv_2308_09556.rastrigin_residual_bound_of_sep`,
  `Papers.arxiv_2308_09556.rastrigin_residual_bound`:
  sharp residual bound (factor $1$) and Theorem 2.3 (factor $2$) for the Rastrigin
  model under centered multivariate Gaussian sampling $\mathcal{N}(0, \sigma^2 \Sigma)$.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2308_09556

section GradientHelpers

variable {n : ℕ}

private lemma measurable_gradient (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (gradient f) := by
  have h : gradient f = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f x) := by
    ext x
    rw [← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
  rw [h]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
    (measurable_fderiv ℝ f)

private lemma gradient_add_eq {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (f₁ + f₂) x = gradient f₁ x + gradient f₂ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp only [toDual_gradient, map_add]
  exact fderiv_add (hf₁ x) (hf₂ x)

private lemma gradient_sub_eq {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (f₁ - f₂) x = gradient f₁ x - gradient f₂ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp only [toDual_gradient, map_sub]
  exact fderiv_sub (hf₁ x) (hf₂ x)

private lemma differentiable_sub_of_add_eq {f r g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) (hr : Differentiable ℝ r) (hfg : f = r + g) :
    Differentiable ℝ g := by
  have hg : g = f - r := funext fun x ↦ by
    have hx := congr_fun hfg x
    simp only [Pi.add_apply] at hx
    simp only [Pi.sub_apply]
    linarith
  rw [hg]
  exact hf.sub hr

private lemma measurable_gradDiffSq (q f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable fun z ↦ ‖gradient q z - gradient f z‖ ^ 2 :=
  (((measurable_gradient q).sub (measurable_gradient f)).norm).pow_const 2

private lemma integrable_norm_of_secondMoment {Pr : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Pr] (hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr) :
    Integrable (fun z ↦ ‖z‖) Pr := by
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) Pr :=
    continuous_norm.aestronglyMeasurable
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) + ‖z‖ ^ 2) Pr :=
    (integrable_const (1 : ℝ)).add hPr2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg z)]
  nlinarith [sq_nonneg (‖z‖ - 1)]

private lemma integrable_linearNorm_sq {Pr : Measure (EuclideanSpace ℝ (Fin n))}
    (hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ ‖L z‖ ^ 2) Pr := by
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖L z‖ ^ 2) Pr :=
    (L.continuous.norm.pow 2).aestronglyMeasurable
  refine (hPr2.const_mul (‖L‖ ^ 2)).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
  nlinarith [norm_nonneg (L z), norm_nonneg L, norm_nonneg z,
    mul_nonneg (norm_nonneg L) (norm_nonneg z)]

private lemma integrable_linearNorm {Pr : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Pr] (hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ ‖L z‖) Pr := by
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖L z‖) Pr := L.continuous.norm.aestronglyMeasurable
  refine ((integrable_norm_of_secondMoment hPr2).const_mul ‖L‖).mono' hmeas
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact L.le_opNorm z

end GradientHelpers

/-! ### 1. Second-Moment Integrability, Residual Bounds, and Consistency (Theorem 2.2) -/

section Consistency

variable {n : ℕ}

/-- Change-of-variables formula expressing `quadGradResidual (scaledMeasure σ Pr) f q` as an
integral against `Pr`. -/
theorem quadGradResidual_scaledMeasure (Pr : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (f q : EuclideanSpace ℝ (Fin n) → ℝ) :
    quadGradResidual (scaledMeasure σ Pr) f q =
      ∫ z, ‖gradient q (σ • z) - gradient f (σ • z)‖ ^ 2 ∂Pr := by
  rw [quadGradResidual_def, scaledMeasure_def]
  exact integral_map (measurable_const_smul σ).aemeasurable
    (measurable_gradDiffSq q f).stronglyMeasurable.aestronglyMeasurable

/-- Under a second-moment assumption on `Pr` and a uniform gradient bound on `g = f - r`,
the squared gradient residual evaluated at `σ • z` is `Pr`-integrable for every quadratic `q`. -/
theorem integrable_quadGradResidual_smul_of_secondMoment
    {Pr : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Pr]
    (hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr)
    {r g f q : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hr : IsQuadraticFun r) (hfg : f = r + g) (hf_diff : Differentiable ℝ f)
    (hM : ∀ z, ‖gradient g z‖ ≤ M) (hq : IsQuadraticFun q) (σ : ℝ) :
    Integrable (fun z ↦ ‖gradient q (σ • z) - gradient f (σ • z)‖ ^ 2) Pr := by
  have hr_diff : Differentiable ℝ r := differentiable_of_isQuadraticFun hr
  have hq_diff : Differentiable ℝ q := differentiable_of_isQuadraticFun hq
  have hg_diff : Differentiable ℝ g := differentiable_sub_of_add_eq hf_diff hr_diff hfg
  obtain ⟨L, hL⟩ := gradient_isAffine_of_isQuadraticFun (isQuadraticFun_sub hq hr)
  let w : EuclideanSpace ℝ (Fin n) := gradient (q - r) 0
  have hmeas : AEStronglyMeasurable
      (fun z ↦ ‖gradient q (σ • z) - gradient f (σ • z)‖ ^ 2) Pr :=
    ((measurable_gradDiffSq q f).comp (measurable_const_smul σ)).aestronglyMeasurable
  have hdom : Integrable
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        2 * (‖L‖ * |σ|) ^ 2 * ‖z‖ ^ 2 + 2 * (‖w‖ + M) ^ 2) Pr :=
    ((hPr2.const_mul (2 * (‖L‖ * |σ|) ^ 2))).add (integrable_const _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hgrad : gradient q (σ • z) - gradient f (σ • z) =
      (L (σ • z) + w) - gradient g (σ • z) := by
    rw [hfg, gradient_add_eq hr_diff hg_diff (σ • z), sub_add_eq_sub_sub,
      ← gradient_sub_eq hq_diff hr_diff (σ • z), hL (σ • z)]
  rw [hgrad]
  have h1 : ‖L (σ • z)‖ ≤ ‖L‖ * |σ| * ‖z‖ := by
    calc
      ‖L (σ • z)‖ ≤ ‖L‖ * ‖σ • z‖ := L.le_opNorm (σ • z)
      _ = ‖L‖ * |σ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  have hbound : ‖L (σ • z) + w - gradient g (σ • z)‖ ≤ ‖L‖ * |σ| * ‖z‖ + (‖w‖ + M) :=
    by linarith [norm_sub_le (L (σ • z) + w) (gradient g (σ • z)),
      norm_add_le (L (σ • z)) w, hM (σ • z)]
  have hsq : ‖L (σ • z) + w - gradient g (σ • z)‖ ^ 2 ≤
      (‖L‖ * |σ| * ‖z‖ + (‖w‖ + M)) ^ 2 := by
    nlinarith [norm_nonneg (L (σ • z) + w - gradient g (σ • z))]
  calc
    ‖L (σ • z) + w - gradient g (σ • z)‖ ^ 2
        ≤ (‖L‖ * |σ| * ‖z‖ + (‖w‖ + M)) ^ 2 := hsq
    _ ≤ 2 * (‖L‖ * |σ|) ^ 2 * ‖z‖ ^ 2 + 2 * (‖w‖ + M) ^ 2 := by
      nlinarith [sq_nonneg (‖L‖ * |σ| * ‖z‖ - (‖w‖ + M))]

/-- Under a second-moment assumption on `Pr` and a uniform gradient bound on `g = f - r`,
the squared gradient residual is `scaledMeasure σ Pr`-integrable for every quadratic `q`. -/
theorem integrable_quadGradResidual_of_secondMoment
    {Pr : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Pr]
    (hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr)
    {r g f q : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hr : IsQuadraticFun r) (hfg : f = r + g) (hf_diff : Differentiable ℝ f)
    (hM : ∀ z, ‖gradient g z‖ ≤ M) (hq : IsQuadraticFun q) (σ : ℝ) :
    Integrable (fun z ↦ ‖gradient q z - gradient f z‖ ^ 2) (scaledMeasure σ Pr) := by
  rw [scaledMeasure_def, integrable_map_measure
    (measurable_gradDiffSq q f).stronglyMeasurable.aestronglyMeasurable
    (measurable_const_smul σ).aemeasurable]
  exact integrable_quadGradResidual_smul_of_secondMoment hPr2 hr hfg hf_diff hM hq σ

/-- Evaluating `quadGradResidual` at the true quadratic `r` yields the uniform upper bound
`M ^ 2` independent of `σ`. -/
theorem quadGradResidual_self_le_sq (Pr : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Pr] {r g f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hr : IsQuadraticFun r) (hfg : f = r + g) (hf_diff : Differentiable ℝ f)
    (hM : ∀ z, ‖gradient g z‖ ≤ M) (σ : ℝ) :
    quadGradResidual (scaledMeasure σ Pr) f r ≤ M ^ 2 := by
  have hr_diff : Differentiable ℝ r := differentiable_of_isQuadraticFun hr
  have hg_diff : Differentiable ℝ g := differentiable_sub_of_add_eq hf_diff hr_diff hfg
  rw [quadGradResidual_def]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n), ‖gradient r z - gradient f z‖ ^ 2 ≤ M ^ 2 := by
    intro z
    rw [hfg, gradient_add_eq hr_diff hg_diff z, sub_add_cancel_left, norm_neg]
    have hz : ‖gradient g z‖ ≤ M := hM z
    nlinarith [norm_nonneg (gradient g z)]
  have hint : Integrable (fun z ↦ ‖gradient r z - gradient f z‖ ^ 2) (scaledMeasure σ Pr) := by
    refine (integrable_const (M ^ 2)).mono'
      (measurable_gradDiffSq r f).stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt z
  calc
    ∫ z, ‖gradient r z - gradient f z‖ ^ 2 ∂(scaledMeasure σ Pr)
        ≤ ∫ _z, M ^ 2 ∂(scaledMeasure σ Pr) :=
      integral_mono hint (integrable_const _) hpt
    _ = M ^ 2 := by simp

/-- Affine lower bound (`main.tex:318-359`) on the population gradient residual of `qStar` under
`scaledMeasure σ Pr` for all `σ ≥ 0`. -/
theorem quadGradResidual_affine_lower_bound
    {Pr : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Pr]
    (hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr)
    {r g f qStar : EuclideanSpace ℝ (Fin n) → ℝ} {M σ : ℝ}
    (hr : IsQuadraticFun r) (hfg : f = r + g) (hf_diff : Differentiable ℝ f)
    (hM : ∀ z, ‖gradient g z‖ ≤ M) (hqStar : IsQuadraticFun qStar)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (haff : ∀ z, gradient (qStar - r) z = L z + w)
    (hσ : 0 ≤ σ) :
    σ ^ 2 * ∫ z, ‖L z‖ ^ 2 ∂Pr - 2 * σ * (‖w‖ + M) * ∫ z, ‖L z‖ ∂Pr +
        ‖w‖ ^ 2 - 2 * M * ‖w‖ ≤
      quadGradResidual (scaledMeasure σ Pr) f qStar := by
  have hr_diff : Differentiable ℝ r := differentiable_of_isQuadraticFun hr
  have hq_diff : Differentiable ℝ qStar := differentiable_of_isQuadraticFun hqStar
  have hg_diff : Differentiable ℝ g := differentiable_sub_of_add_eq hf_diff hr_diff hfg
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hint_sq : Integrable (fun z ↦ ‖L z‖ ^ 2) Pr := integrable_linearNorm_sq hPr2 L
  have hint_norm : Integrable (fun z ↦ ‖L z‖) Pr := integrable_linearNorm hPr2 L
  have hint_res : Integrable (fun z ↦ ‖gradient qStar (σ • z) - gradient f (σ • z)‖ ^ 2) Pr :=
    integrable_quadGradResidual_smul_of_secondMoment hPr2 hr hfg hf_diff hM hqStar σ
  let lhs : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    σ ^ 2 * ‖L z‖ ^ 2 - 2 * σ * (‖w‖ + M) * ‖L z‖ + (‖w‖ ^ 2 - 2 * M * ‖w‖)
  have hint_lhs : Integrable lhs Pr :=
    ((hint_sq.const_mul (σ ^ 2)).sub (hint_norm.const_mul (2 * σ * (‖w‖ + M)))).add
      (integrable_const (‖w‖ ^ 2 - 2 * M * ‖w‖))
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n),
      lhs z ≤ ‖gradient qStar (σ • z) - gradient f (σ • z)‖ ^ 2 := by
    intro z
    have hgrad : gradient qStar (σ • z) - gradient f (σ • z) =
        (L (σ • z) + w) - gradient g (σ • z) := by
      rw [hfg, gradient_add_eq hr_diff hg_diff (σ • z), sub_add_eq_sub_sub,
        ← gradient_sub_eq hq_diff hr_diff (σ • z), haff (σ • z)]
    rw [hgrad]
    have hrev1 : (‖L (σ • z) + w‖ - ‖gradient g (σ • z)‖) ^ 2 ≤
        ‖(L (σ • z) + w) - gradient g (σ • z)‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
    have hrev2 : (‖L (σ • z)‖ - ‖w‖) ^ 2 ≤ ‖L (σ • z) + w‖ ^ 2 := by
      rw [← sq_abs]
      have h := abs_norm_sub_norm_le (L (σ • z)) (-w)
      rw [sub_neg_eq_add, norm_neg] at h
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hsmul : ‖L (σ • z)‖ = σ * ‖L z‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    have htri : ‖L (σ • z) + w‖ ≤ σ * ‖L z‖ + ‖w‖ := by
      calc
        ‖L (σ • z) + w‖ ≤ ‖L (σ • z)‖ + ‖w‖ := norm_add_le _ _
        _ = σ * ‖L z‖ + ‖w‖ := by rw [hsmul]
    have hstep1 :
        (σ * ‖L z‖ - ‖w‖) ^ 2 - 2 * M * (σ * ‖L z‖ + ‖w‖) ≤
          ‖L (σ • z) + w‖ ^ 2 - 2 * M * ‖L (σ • z) + w‖ := by
      rw [← hsmul]
      nlinarith [hrev2, htri, hM0]
    have hstep2 :
        ‖L (σ • z) + w‖ ^ 2 - 2 * M * ‖L (σ • z) + w‖ ≤
          (‖L (σ • z) + w‖ - ‖gradient g (σ • z)‖) ^ 2 := by
      have hgM : ‖gradient g (σ • z)‖ ≤ M := hM (σ • z)
      nlinarith [norm_nonneg (L (σ • z) + w), sq_nonneg (‖gradient g (σ • z)‖)]
    have halg : lhs z = (σ * ‖L z‖ - ‖w‖) ^ 2 - 2 * M * (σ * ‖L z‖ + ‖w‖) := by
      dsimp only [lhs]; ring
    linarith
  have hint_sub : Integrable (fun z ↦ σ ^ 2 * ‖L z‖ ^ 2 - 2 * σ * (‖w‖ + M) * ‖L z‖) Pr :=
    (hint_sq.const_mul (σ ^ 2)).sub (hint_norm.const_mul (2 * σ * (‖w‖ + M)))
  have hint_eq : ∫ z, lhs z ∂Pr =
      σ ^ 2 * ∫ z, ‖L z‖ ^ 2 ∂Pr - 2 * σ * (‖w‖ + M) * ∫ z, ‖L z‖ ∂Pr +
        ‖w‖ ^ 2 - 2 * M * ‖w‖ := by
    dsimp only [lhs]
    rw [integral_add hint_sub (integrable_const _),
      integral_sub (hint_sq.const_mul (σ ^ 2)) (hint_norm.const_mul (2 * σ * (‖w‖ + M))),
      integral_const_mul, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  rw [quadGradResidual_scaledMeasure, ← hint_eq]
  exact integral_mono hint_lhs hint_res hpt

/-- Theorem 2.2 (`main.tex:275-292`): under second-moment integrability of `Pr`,
a bounded disturbance gradient `‖∇g‖ ≤ M`, and condition `(CON)`, any quadratic `qStar` whose
second derivative differs from `r` on a `Pr`-positive-measure set is suboptimal for all
sufficiently large scaling factors `σ ≥ σStar`. -/
theorem consistency_of_con {n : ℕ} {Pr : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Pr] (hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr)
    {f r g qStar : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf_diff : Differentiable ℝ f) (hr : IsQuadraticFun r) (hfg : f = r + g)
    (hM : ∀ z, ‖gradient g z‖ ≤ M) (hqStar : IsQuadraticFun qStar)
    (hCON : 0 < ∫ z, ‖gradient (qStar - r) z - gradient (qStar - r) 0‖ ^ 2 ∂Pr) :
    ∃ σStar : ℝ, 0 < σStar ∧
      ∀ σ : ℝ, σStar ≤ σ →
        qStar ∉ argminSet (quadGradResidual (scaledMeasure σ Pr) f) {q | IsQuadraticFun q} := by
  obtain ⟨L, hL⟩ := gradient_isAffine_of_isQuadraticFun (isQuadraticFun_sub hqStar hr)
  let w : EuclideanSpace ℝ (Fin n) := gradient (qStar - r) 0
  have hL_eq : ∀ z, L z = gradient (qStar - r) z - w := fun z ↦ by
    rw [hL z, add_sub_cancel_right]
  have ha_pos : 0 < ∫ z, ‖L z‖ ^ 2 ∂Pr := by
    simpa only [hL_eq] using hCON
  let a : ℝ := ∫ z, ‖L z‖ ^ 2 ∂Pr
  let b : ℝ := 2 * (‖w‖ + M) * ∫ z, ‖L z‖ ∂Pr
  let c : ℝ := ‖w‖ ^ 2 - 2 * M * ‖w‖
  let σStar : ℝ := 1 + (|b| + |M ^ 2 - c| + 1) / a
  have hσStar_pos : 0 < σStar := by
    have hnum : 0 ≤ |b| + |M ^ 2 - c| + 1 := by positivity
    have hdiv : 0 ≤ (|b| + |M ^ 2 - c| + 1) / a := div_nonneg hnum ha_pos.le
    linarith
  refine ⟨σStar, hσStar_pos, fun σ hσ hmem ↦ ?_⟩
  rw [mem_argminSet_iff] at hmem
  have hσ1 : 1 ≤ σ := by
    have hdiv : 0 ≤ (|b| + |M ^ 2 - c| + 1) / a :=
      div_nonneg (by positivity) ha_pos.le
    linarith
  have hσ0 : 0 ≤ σ := by linarith
  have haσ : |b| + |M ^ 2 - c| + 1 ≤ a * σ := by
    have hdiv_le : (|b| + |M ^ 2 - c| + 1) / a ≤ σ := by linarith
    exact (div_le_iff₀' ha_pos).mp hdiv_le
  have hlin : |M ^ 2 - c| + 1 ≤ a * σ - b := by
    have hb_le : b ≤ |b| := le_abs_self b
    linarith
  have hquad_gt : M ^ 2 < σ ^ 2 * a - 2 * σ * (‖w‖ + M) * ∫ z, ‖L z‖ ∂Pr + c := by
    have hmul : |M ^ 2 - c| + 1 ≤ σ * (a * σ - b) := by
      nlinarith [hσ1, hlin, abs_nonneg (M ^ 2 - c)]
    have hmc : M ^ 2 - c ≤ |M ^ 2 - c| := le_abs_self (M ^ 2 - c)
    have hrew : σ ^ 2 * a - 2 * σ * (‖w‖ + M) * ∫ z, ‖L z‖ ∂Pr + c = σ * (a * σ - b) + c := by
      dsimp only [b]; ring
    linarith
  have hlower := quadGradResidual_affine_lower_bound hPr2 hr hfg hf_diff hM hqStar L w hL hσ0
  have hupper := quadGradResidual_self_le_sq Pr hr hfg hf_diff hM σ
  have hmin : quadGradResidual (scaledMeasure σ Pr) f qStar ≤
      quadGradResidual (scaledMeasure σ Pr) f r := hmem.2 hr
  dsimp only [a, c] at hquad_gt
  linarith

private lemma quadGradResidual_eq_sq_add_of_sameSecondDeriv {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    {f r g q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : IsQuadraticFun r) (hf_diff : Differentiable ℝ f) (hfg : f = r + g)
    (hint1 : Integrable (gradient g) μ)
    (hint2 : Integrable (fun z ↦ ‖gradient g z‖ ^ 2) μ)
    (hmean : ∫ z, gradient g z ∂μ = 0)
    (hsame : ∀ z, gradient q z - gradient q 0 = gradient r z - gradient r 0) :
    quadGradResidual μ f q =
      ‖gradient q 0 - gradient r 0‖ ^ 2 + ∫ z, ‖gradient g z‖ ^ 2 ∂μ := by
  have hr_diff : Differentiable ℝ r := differentiable_of_isQuadraticFun hr
  have hg_diff : Differentiable ℝ g := differentiable_sub_of_add_eq hf_diff hr_diff hfg
  let v : EuclideanSpace ℝ (Fin n) := gradient q 0 - gradient r 0
  have hpt : ∀ z, ‖gradient q z - gradient f z‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * ⟪v, gradient g z⟫_ℝ + ‖gradient g z‖ ^ 2 := by
    intro z
    have hgrad : gradient q z - gradient f z = v - gradient g z := by
      rw [hfg, gradient_add_eq hr_diff hg_diff z]
      have hz := hsame z
      have h1 : gradient q z = gradient q 0 + (gradient r z - gradient r 0) :=
        eq_add_of_sub_eq' hz
      rw [h1]
      dsimp only [v]
      abel
    rw [hgrad, norm_sub_sq_real]
  rw [quadGradResidual_def]
  simp_rw [hpt]
  have hint_inner : Integrable (fun z ↦ 2 * ⟪v, gradient g z⟫_ℝ) μ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).integrable_comp hint1).const_mul 2
  have hint_sub : Integrable (fun z ↦ ‖v‖ ^ 2 - 2 * ⟪v, gradient g z⟫_ℝ) μ :=
    (integrable_const (‖v‖ ^ 2)).sub hint_inner
  rw [integral_add hint_sub hint2,
    integral_sub (integrable_const (‖v‖ ^ 2)) hint_inner, integral_const,
    integral_const_mul, integral_inner hint1 v, hmean, inner_zero_right, mul_zero, sub_zero]
  simp only [probReal_univ, one_smul, v]

/-- Remark (ii) to Theorem 2.2 (`main.tex:299`, stated for the sampling measure
`μ`, e.g. `scaledMeasure σ Pr`): among quadratic candidates sharing the second derivative of `r`,
the global minimizers are precisely those with the same first derivative at `0` whenever
`∫ z, gradient g z ∂μ = 0`. -/
theorem argmin_sameSecondDeriv_iff_eq_firstDeriv {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    {f r g q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : IsQuadraticFun r) (hf_diff : Differentiable ℝ f) (hfg : f = r + g)
    (hint1 : Integrable (gradient g) μ)
    (hint2 : Integrable (fun z ↦ ‖gradient g z‖ ^ 2) μ)
    (hmean : ∫ z, gradient g z ∂μ = 0) (hq : IsQuadraticFun q)
    (hsame : ∀ z, gradient q z - gradient q 0 = gradient r z - gradient r 0) :
    q ∈ argminSet (quadGradResidual μ f)
        {q' | IsQuadraticFun q' ∧
          ∀ z, gradient q' z - gradient q' 0 = gradient r z - gradient r 0} ↔
      gradient q 0 = gradient r 0 := by
  let S : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
    {q' | IsQuadraticFun q' ∧ ∀ z, gradient q' z - gradient q' 0 = gradient r z - gradient r 0}
  have hrS : r ∈ S := ⟨hr, fun _ ↦ rfl⟩
  have hqS : q ∈ S := ⟨hq, hsame⟩
  have hres_r : quadGradResidual μ f r = ∫ z, ‖gradient g z‖ ^ 2 ∂μ := by
    rw [quadGradResidual_eq_sq_add_of_sameSecondDeriv hr hf_diff hfg hint1 hint2 hmean
      (fun _ ↦ rfl), sub_self, norm_zero, sq, mul_zero, zero_add]
  have hres_q : quadGradResidual μ f q =
      ‖gradient q 0 - gradient r 0‖ ^ 2 + ∫ z, ‖gradient g z‖ ^ 2 ∂μ :=
    quadGradResidual_eq_sq_add_of_sameSecondDeriv hr hf_diff hfg hint1 hint2 hmean hsame
  rw [mem_argminSet_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : quadGradResidual μ f q ≤ quadGradResidual μ f r := hmin hrS
    rw [hres_q, hres_r] at hle
    have hsq : ‖gradient q 0 - gradient r 0‖ ^ 2 ≤ 0 := by linarith
    have hnorm : ‖gradient q 0 - gradient r 0‖ = 0 := by
      nlinarith [norm_nonneg (gradient q 0 - gradient r 0)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro hgrad0
    refine ⟨hqS, fun q' hq' ↦ ?_⟩
    change quadGradResidual μ f q ≤ quadGradResidual μ f q'
    have hres_q' : quadGradResidual μ f q' =
        ‖gradient q' 0 - gradient r 0‖ ^ 2 + ∫ z, ‖gradient g z‖ ^ 2 ∂μ :=
      quadGradResidual_eq_sq_add_of_sameSecondDeriv hr hf_diff hfg hint1 hint2 hmean hq'.2
    rw [hres_q, hgrad0, sub_self, norm_zero, sq, mul_zero, zero_add, hres_q']
    linarith [sq_nonneg ‖gradient q' 0 - gradient r 0‖]

/-- Corollary of `argmin_sameSecondDeriv_iff_eq_firstDeriv`: among quadratic candidates sharing
the second derivative of `r`, global minimizers have identical gradients `∇q = ∇r` everywhere when
`∫ z, gradient g z ∂μ = 0`. -/
theorem argmin_sameSecondDeriv_iff_eq_gradient {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    {f r g q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : IsQuadraticFun r) (hf_diff : Differentiable ℝ f) (hfg : f = r + g)
    (hint1 : Integrable (gradient g) μ)
    (hint2 : Integrable (fun z ↦ ‖gradient g z‖ ^ 2) μ)
    (hmean : ∫ z, gradient g z ∂μ = 0) (hq : IsQuadraticFun q)
    (hsame : ∀ z, gradient q z - gradient q 0 = gradient r z - gradient r 0) :
    q ∈ argminSet (quadGradResidual μ f)
        {q' | IsQuadraticFun q' ∧
          ∀ z, gradient q' z - gradient q' 0 = gradient r z - gradient r 0} ↔
      ∀ z, gradient q z = gradient r z := by
  rw [argmin_sameSecondDeriv_iff_eq_firstDeriv hr hf_diff hfg hint1 hint2 hmean hq hsame]
  refine ⟨fun h0 z ↦ ?_, fun h ↦ h 0⟩
  have hz := hsame z
  rw [h0] at hz
  exact sub_left_inj.mp hz

end Consistency

/-! ### 2. Rastrigin Disturbance Gradient, Gaussian Trig Integrals, and Theorem 2.3 -/

section RastriginBound

open scoped Matrix.Norms.Frobenius

variable {n m : ℕ}

/-- Exact Fréchet gradient of `rastriginDisturbance a s ψ`. -/
theorem hasGradientAt_rastriginDisturbance (a : EuclideanSpace ℝ (Fin m))
    (s : Fin m → EuclideanSpace ℝ (Fin n)) (ψ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (rastriginDisturbance a s ψ)
      (-∑ j : Fin m, (a j * Real.sin (⟪s j, x⟫_ℝ + ψ j)) • s j) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : rastriginDisturbance a s ψ =
      fun y ↦ ∑ j : Fin m, a j * Real.cos (⟪s j, y⟫_ℝ + ψ j) :=
    funext (rastriginDisturbance_def a s ψ)
  rw [hfun]
  have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin m, a j * Real.cos (⟪s j, y⟫_ℝ + ψ j))
      (∑ j : Fin m,
        a j • ((-Real.sin (⟪s j, x⟫_ℝ + ψ j)) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (s j)))) x := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasFDerivAt (fun y ↦ ⟪s j, y⟫_ℝ + ψ j)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (s j)) x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (s j)).hasFDerivAt.add_const (ψ j)
    have hcos := (Real.hasDerivAt_cos (⟪s j, x⟫_ℝ + ψ j)).comp_hasFDerivAt x hlin
    exact hcos.const_mul (a j)
  have hdual :
      (∑ j : Fin m,
        a j • ((-Real.sin (⟪s j, x⟫_ℝ + ψ j)) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (s j)))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (-∑ j : Fin m, (a j * Real.sin (⟪s j, x⟫_ℝ + ψ j)) • s j) := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, ← Finset.sum_neg_distrib, sum_inner, inner_neg_left,
      real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [hdual] at hsum

/-- Closed-form gradient $\nabla g(x) = -\sum_{j=1}^m a_j \sin(\langle s_j, x \rangle + \psi_j) s_j$
for the Rastrigin cosine superposition disturbance (`main.tex:400`). -/
@[simp, grind =]
theorem gradient_rastriginDisturbance (a : EuclideanSpace ℝ (Fin m))
    (s : Fin m → EuclideanSpace ℝ (Fin n)) (ψ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (rastriginDisturbance a s ψ) x =
      -∑ j : Fin m, (a j * Real.sin (⟪s j, x⟫_ℝ + ψ j)) • s j :=
  (hasGradientAt_rastriginDisturbance a s ψ x).gradient

/-- Scaling a centered multivariate Gaussian `multivariateGaussian 0 covMat` by `σ` produces
`multivariateGaussian 0 ((σ ^ 2) • covMat)`. -/
theorem scaledMeasure_multivariateGaussian_zero (σ : ℝ)
    {covMat : Matrix (Fin n) (Fin n) ℝ} (hC : covMat.PosSemidef) :
    scaledMeasure σ (ProbabilityTheory.multivariateGaussian 0 covMat) =
      ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat) := by
  rw [scaledMeasure_def]
  apply Measure.ext_of_charFun
  ext t
  have hS : ((σ ^ 2) • covMat).PosSemidef := hC.smul (sq_nonneg σ)
  rw [charFun_multivariateGaussian hS t, charFun_apply]
  have hmap : ∫ x, Complex.exp (↑⟪x, t⟫_ℝ * Complex.I)
      ∂((ProbabilityTheory.multivariateGaussian 0 covMat).map (fun z ↦ σ • z)) =
      ∫ z, Complex.exp (↑⟪z, σ • t⟫_ℝ * Complex.I)
        ∂(ProbabilityTheory.multivariateGaussian 0 covMat) := by
    rw [integral_map (measurable_const_smul σ).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [hmap, ← charFun_apply, charFun_multivariateGaussian hC (σ • t)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_mulVec, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Exact Gaussian trigonometric expectation via Euler's formula and
`ProbabilityTheory.charFun_multivariateGaussian` (`main.tex:406-442`, including the factor `1 / 2`).
-/
theorem integral_sin_mul_sin_multivariateGaussian
    {covMat : Matrix (Fin n) (Fin n) ℝ} (hC : covMat.PosSemidef) (σ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    ∫ x, Real.sin (⟪u, x⟫_ℝ + α) * Real.sin (⟪v, x⟫_ℝ + β)
        ∂(ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)) =
      (1 / 2 : ℝ) *
        (Real.cos (α - β) *
            Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ((u - v).ofLp ⬝ᵥ (covMat *ᵥ (u - v).ofLp))) -
          Real.cos (α + β) *
            Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ((u + v).ofLp ⬝ᵥ (covMat *ᵥ (u + v).ofLp)))) := by
  let μ := ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)
  have hS : ((σ ^ 2) • covMat).PosSemidef := hC.smul (sq_nonneg σ)
  have hcf_eval : ∀ w : EuclideanSpace ℝ (Fin n),
      (∫ x, Complex.exp (↑⟪w, x⟫_ℝ * Complex.I) ∂μ) =
        Complex.exp (↑(-(1 / 2 : ℝ) * σ ^ 2 * (w.ofLp ⬝ᵥ (covMat *ᵥ w.ofLp)))) := by
    intro w
    have hcomm : (fun x ↦ Complex.exp (↑⟪w, x⟫_ℝ * Complex.I)) =
        fun x ↦ Complex.exp (↑⟪x, w⟫_ℝ * Complex.I) := by
      ext x; rw [real_inner_comm]
    rw [hcomm, ← charFun_apply, charFun_multivariateGaussian hS w]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    push_cast
    ring
  have heuler : ∀ x : EuclideanSpace ℝ (Fin n),
      ((Real.sin (⟪u, x⟫_ℝ + α) * Real.sin (⟪v, x⟫_ℝ + β) : ℝ) : ℂ) =
        (1 / 4 : ℂ) *
          (-Complex.exp ((-↑α - ↑β) * Complex.I) *
              Complex.exp (↑⟪-(u + v), x⟫_ℝ * Complex.I) +
            Complex.exp ((↑α - ↑β) * Complex.I) *
              Complex.exp (↑⟪u - v, x⟫_ℝ * Complex.I) +
            Complex.exp ((-↑α + ↑β) * Complex.I) *
              Complex.exp (↑⟪-(u - v), x⟫_ℝ * Complex.I) -
            Complex.exp ((↑α + ↑β) * Complex.I) *
              Complex.exp (↑⟪u + v, x⟫_ℝ * Complex.I)) := by
    intro x
    rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_sin,
      Complex.ofReal_add, Complex.ofReal_add, Complex.sin, Complex.sin]
    let Au := Complex.exp ((↑⟪u, x⟫_ℝ + ↑α) * Complex.I)
    let Au' := Complex.exp (-(↑⟪u, x⟫_ℝ + ↑α) * Complex.I)
    let Bv := Complex.exp ((↑⟪v, x⟫_ℝ + ↑β) * Complex.I)
    let Bv' := Complex.exp (-(↑⟪v, x⟫_ℝ + ↑β) * Complex.I)
    have h1 : Au' * Bv' =
        Complex.exp ((-↑α - ↑β) * Complex.I) * Complex.exp (↑⟪-(u + v), x⟫_ℝ * Complex.I) := by
      dsimp only [Au', Bv']
      rw [← Complex.exp_add, ← Complex.exp_add, inner_neg_left, inner_add_left]
      congr 1; push_cast; ring
    have h2 : Au' * Bv =
        Complex.exp ((-↑α + ↑β) * Complex.I) * Complex.exp (↑⟪-(u - v), x⟫_ℝ * Complex.I) := by
      dsimp only [Au', Bv]
      rw [← Complex.exp_add, ← Complex.exp_add, inner_neg_left, inner_sub_left]
      congr 1; push_cast; ring
    have h3 : Au * Bv' =
        Complex.exp ((↑α - ↑β) * Complex.I) * Complex.exp (↑⟪u - v, x⟫_ℝ * Complex.I) := by
      dsimp only [Au, Bv']
      rw [← Complex.exp_add, ← Complex.exp_add, inner_sub_left]
      congr 1; push_cast; ring
    have h4 : Au * Bv =
        Complex.exp ((↑α + ↑β) * Complex.I) * Complex.exp (↑⟪u + v, x⟫_ℝ * Complex.I) := by
      dsimp only [Au, Bv]
      rw [← Complex.exp_add, ← Complex.exp_add, inner_add_left]
      congr 1; push_cast; ring
    change (Au' - Au) * Complex.I / 2 * ((Bv' - Bv) * Complex.I / 2) = _
    calc
      (Au' - Au) * Complex.I / 2 * ((Bv' - Bv) * Complex.I / 2)
          = (1 / 4 : ℂ) * (-(Au' * Bv') + Au * Bv' + Au' * Bv - Au * Bv) := by
        linear_combination (Au' - Au) * (Bv' - Bv) / 4 * Complex.I_sq
      _ = _ := by rw [h1, h2, h3, h4]; ring
  have hint_exp : ∀ w : EuclideanSpace ℝ (Fin n),
      Integrable (fun x ↦ Complex.exp (↑⟪w, x⟫_ℝ * Complex.I)) μ := by
    intro w
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint1 := (hint_exp (-(u + v))).const_mul (-Complex.exp ((-↑α - ↑β) * Complex.I))
  have hint2 := (hint_exp (u - v)).const_mul (Complex.exp ((↑α - ↑β) * Complex.I))
  have hint3 := (hint_exp (-(u - v))).const_mul (Complex.exp ((-↑α + ↑β) * Complex.I))
  have hint4 := (hint_exp (u + v)).const_mul (Complex.exp ((↑α + ↑β) * Complex.I))
  have hint12 : Integrable (fun x ↦
      -Complex.exp ((-↑α - ↑β) * Complex.I) * Complex.exp (↑⟪-(u + v), x⟫_ℝ * Complex.I) +
        Complex.exp ((↑α - ↑β) * Complex.I) * Complex.exp (↑⟪u - v, x⟫_ℝ * Complex.I)) μ :=
    hint1.add hint2
  have hint123 : Integrable (fun x ↦
      (-Complex.exp ((-↑α - ↑β) * Complex.I) * Complex.exp (↑⟪-(u + v), x⟫_ℝ * Complex.I) +
        Complex.exp ((↑α - ↑β) * Complex.I) * Complex.exp (↑⟪u - v, x⟫_ℝ * Complex.I)) +
        Complex.exp ((-↑α + ↑β) * Complex.I) * Complex.exp (↑⟪-(u - v), x⟫_ℝ * Complex.I)) μ :=
    hint12.add hint3
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal]
  simp_rw [heuler]
  rw [integral_const_mul, integral_sub hint123 hint4,
    integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hcf_eval (-(u + v)), hcf_eval (u - v), hcf_eval (-(u - v)), hcf_eval (u + v)]
  have hqneg : ∀ w : EuclideanSpace ℝ (Fin n),
      ((-w).ofLp ⬝ᵥ (covMat *ᵥ (-w).ofLp)) = w.ofLp ⬝ᵥ (covMat *ᵥ w.ofLp) := by
    intro w
    simp [mulVec_neg, dotProduct_neg, neg_dotProduct]
  rw [hqneg (u + v), hqneg (u - v)]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_cos, Complex.ofReal_exp]
  rw [Complex.cos, Complex.cos]
  push_cast
  have hexp_sub : Complex.exp (-(↑α - ↑β) * Complex.I) = Complex.exp ((-↑α + ↑β) * Complex.I) := by
    congr 1; ring
  have hexp_add : Complex.exp (-(↑α + ↑β) * Complex.I) = Complex.exp ((-↑α - ↑β) * Complex.I) := by
    congr 1; ring
  rw [hexp_sub, hexp_add]
  ring

private lemma frobenius_norm_sq_colsToMatrix (s : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖colsToMatrix s‖ ^ 2 = ∑ j : Fin m, ‖s j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, ‖colsToMatrix s i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, colsToMatrix_apply]

/-- Sharp residual bound for a Rastrigin-type cosine superposition model (`main.tex:370-475`
with the exact factor `1` instead of `2` from keeping the `1/2` factor in Euler's identity),
valid for every `m : ℕ`, `σ : ℝ`, and separation `ε ≥ 0`. -/
theorem rastrigin_residual_bound_sharp {covMat : Matrix (Fin n) (Fin n) ℝ}
    (hC : covMat.PosSemidef) {f r : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)} {s : Fin m → EuclideanSpace ℝ (Fin n)} {ψ : Fin m → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ j ℓ : Fin m, j ≠ ℓ →
      ε ≤ sigmaNorm covMat (s j + s ℓ) ∧ ε ≤ sigmaNorm covMat (s j - s ℓ))
    (σ : ℝ) (hr : IsQuadraticFun r) (hfg : f = r + rastriginDisturbance a s ψ) :
    quadGradResidual (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)) f r ≤
      ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 * (1 + ((m : ℝ) - 1) * Real.exp (-σ ^ 2 * ε ^ 2 / 2)) := by
  let μ := ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)
  let g := rastriginDisturbance a s ψ
  have hr_diff : Differentiable ℝ r := differentiable_of_isQuadraticFun hr
  have hg_diff : Differentiable ℝ g := fun x ↦
    (hasGradientAt_rastriginDisturbance a s ψ x).differentiableAt
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient r x - gradient f x‖ ^ 2 =
        ∑ j : Fin m, ∑ ℓ : Fin m, (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) *
          (Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s ℓ, x⟫_ℝ + ψ ℓ)) := by
    intro x
    rw [hfg, gradient_add_eq hr_diff hg_diff x, sub_add_cancel_left, norm_neg,
      ← real_inner_self_eq_norm_sq, gradient_rastriginDisturbance, inner_neg_neg,
      sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hint_term : ∀ j ℓ : Fin m,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) *
          (Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s ℓ, x⟫_ℝ + ψ ℓ))) μ := by
    intro j ℓ
    refine (integrable_const |a j * a ℓ * ⟪s j, s ℓ⟫_ℝ|).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (Real.sin _)]
    calc
      |a j * a ℓ * ⟪s j, s ℓ⟫_ℝ| *
          (|Real.sin (⟪s j, x⟫_ℝ + ψ j)| * |Real.sin (⟪s ℓ, x⟫_ℝ + ψ ℓ)|)
          ≤ |a j * a ℓ * ⟪s j, s ℓ⟫_ℝ| * (1 * 1) := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_sin_le_one _
      _ = |a j * a ℓ * ⟪s j, s ℓ⟫_ℝ| := by simp only [mul_one]
  have hres_eq : quadGradResidual μ f r =
      ∑ j : Fin m, ∑ ℓ : Fin m, (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) *
        ∫ x, Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s ℓ, x⟫_ℝ + ψ ℓ) ∂μ := by
    rw [quadGradResidual_def]
    simp_rw [hnorm_sq]
    rw [integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun ℓ _ ↦ hint_term j ℓ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun ℓ _ ↦ hint_term j ℓ]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    exact integral_const_mul _ _
  let E := Real.exp (-σ ^ 2 * ε ^ 2 / 2)
  have hdiag : ∀ j : Fin m,
      (a j * a j * ⟪s j, s j⟫_ℝ) *
          (∫ x, Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s j, x⟫_ℝ + ψ j) ∂μ) ≤
        a j ^ 2 * ‖s j‖ ^ 2 := by
    intro j
    have hint_sin : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s j, x⟫_ℝ + ψ j)) μ := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |Real.sin (⟪s j, x⟫_ℝ + ψ j)| * |Real.sin (⟪s j, x⟫_ℝ + ψ j)| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hI_le : ∫ x, Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s j, x⟫_ℝ + ψ j) ∂μ ≤ 1 := by
      calc
        ∫ x, Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s j, x⟫_ℝ + ψ j) ∂μ
            ≤ ∫ _x, (1 : ℝ) ∂μ := by
          refine integral_mono hint_sin (integrable_const 1) fun x ↦ ?_
          rw [← sq]
          exact Real.sin_sq_le_one _
        _ = 1 := by simp
    have hcoeff : a j * a j * ⟪s j, s j⟫_ℝ = a j ^ 2 * ‖s j‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rw [hcoeff]
    exact mul_le_of_le_one_right (by positivity) hI_le
  have hoff : ∀ j ℓ : Fin m, j ≠ ℓ →
      (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) *
          (∫ x, Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s ℓ, x⟫_ℝ + ψ ℓ) ∂μ) ≤
        ((a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2) * E := by
    intro j ℓ hjl
    have hid := integral_sin_mul_sin_multivariateGaussian hC σ (s j) (s ℓ) (ψ j) (ψ ℓ)
    change _ * (∫ x, Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s ℓ, x⟫_ℝ + ψ ℓ) ∂μ) ≤ _
    rw [hid, ← sigmaNorm_sq hC (s j - s ℓ), ← sigmaNorm_sq hC (s j + s ℓ)]
    obtain ⟨hsep_add, hsep_sub⟩ := hsep j ℓ hjl
    have hexp_sub :
        Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * sigmaNorm covMat (s j - s ℓ) ^ 2) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ε ^ 2 ≤ sigmaNorm covMat (s j - s ℓ) ^ 2 := by nlinarith [hε, hsep_sub]
      nlinarith [sq_nonneg σ]
    have hexp_add :
        Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * sigmaNorm covMat (s j + s ℓ) ^ 2) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ε ^ 2 ≤ sigmaNorm covMat (s j + s ℓ) ^ 2 := by nlinarith [hε, hsep_add]
      nlinarith [sq_nonneg σ]
    let eSub := Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * sigmaNorm covMat (s j - s ℓ) ^ 2)
    let eAdd := Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * sigmaNorm covMat (s j + s ℓ) ^ 2)
    let Ival := (1 / 2 : ℝ) * (Real.cos (ψ j - ψ ℓ) * eSub - Real.cos (ψ j + ψ ℓ) * eAdd)
    have hIabs : |Ival| ≤ E := by
      dsimp only [Ival]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hterm1 : |Real.cos (ψ j - ψ ℓ) * eSub| ≤ E := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          |Real.cos (ψ j - ψ ℓ)| * eSub ≤ 1 * E :=
            mul_le_mul (Real.abs_cos_le_one _) hexp_sub (Real.exp_pos _).le zero_le_one
          _ = E := one_mul E
      have hterm2 : |Real.cos (ψ j + ψ ℓ) * eAdd| ≤ E := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          |Real.cos (ψ j + ψ ℓ)| * eAdd ≤ 1 * E :=
            mul_le_mul (Real.abs_cos_le_one _) hexp_add (Real.exp_pos _).le zero_le_one
          _ = E := one_mul E
      have htri := (abs_sub _ _).trans (add_le_add hterm1 hterm2)
      linarith
    have hcbs : |a j * a ℓ * ⟪s j, s ℓ⟫_ℝ| ≤ (|a j| * ‖s j‖) * (|a ℓ| * ‖s ℓ‖) := by
      rw [abs_mul, abs_mul]
      calc
        |a j| * |a ℓ| * |⟪s j, s ℓ⟫_ℝ| ≤ |a j| * |a ℓ| * (‖s j‖ * ‖s ℓ‖) := by
          gcongr; exact abs_real_inner_le_norm (s j) (s ℓ)
        _ = (|a j| * ‖s j‖) * (|a ℓ| * ‖s ℓ‖) := by ring
    have hamgm : (|a j| * ‖s j‖) * (|a ℓ| * ‖s ℓ‖) ≤
        (a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a j| * ‖s j‖ - |a ℓ| * ‖s ℓ‖), sq_abs (a j), sq_abs (a ℓ)]
    change (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) * Ival ≤ _
    calc
      (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) * Ival ≤ |a j * a ℓ * ⟪s j, s ℓ⟫_ℝ| * |Ival| := by
        rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2) * E :=
        mul_le_mul (hcbs.trans hamgm) hIabs (abs_nonneg _) (by positivity)
  have hsplit : quadGradResidual μ f r ≤
      ∑ j : Fin m, a j ^ 2 * ‖s j‖ ^ 2 +
        (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
          (a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2) * E := by
    rw [hres_eq]
    have hrow : ∀ j : Fin m,
        (∑ ℓ : Fin m, (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) *
            ∫ x, Real.sin (⟪s j, x⟫_ℝ + ψ j) * Real.sin (⟪s ℓ, x⟫_ℝ + ψ ℓ) ∂μ) ≤
          a j ^ 2 * ‖s j‖ ^ 2 +
            (∑ ℓ ∈ Finset.univ.erase j,
              (a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2) * E := by
      intro j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Finset.sum_mul]
      exact add_le_add (hdiag j)
        (Finset.sum_le_sum fun ℓ hℓ ↦ hoff j ℓ (Finset.ne_of_mem_erase hℓ).symm)
    calc
      ∑ j : Fin m, ∑ ℓ : Fin m, _ ≤
          ∑ j : Fin m, (a j ^ 2 * ‖s j‖ ^ 2 +
            (∑ ℓ ∈ Finset.univ.erase j,
              (a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2) * E) :=
        Finset.sum_le_sum fun j _ ↦ hrow j
      _ = ∑ j : Fin m, a j ^ 2 * ‖s j‖ ^ 2 +
          (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            (a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2) * E := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hcount :
      ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
          (a j ^ 2 * ‖s j‖ ^ 2 + a ℓ ^ 2 * ‖s ℓ‖ ^ 2) / 2 =
        ((m : ℝ) - 1) * ∑ j : Fin m, a j ^ 2 * ‖s j‖ ^ 2 := by
    cases m with
    | zero => simp
    | succ k =>
      let c : Fin (k + 1) → ℝ := fun j ↦ a j ^ 2 * ‖s j‖ ^ 2
      have hrow_sum : ∀ j : Fin (k + 1),
          ∑ ℓ ∈ Finset.univ.erase j, (c j + c ℓ) / 2 =
            ((k : ℝ) * c j + (∑ ℓ : Fin (k + 1), c ℓ - c j)) / 2 := by
        intro j
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      calc
        ∑ j : Fin (k + 1), ∑ ℓ ∈ Finset.univ.erase j, (c j + c ℓ) / 2
            = ∑ j : Fin (k + 1), ((k : ℝ) * c j + (∑ ℓ : Fin (k + 1), c ℓ - c j)) / 2 :=
          Finset.sum_congr rfl fun j _ ↦ hrow_sum j
        _ = (∑ j : Fin (k + 1), ((k : ℝ) * c j + (∑ ℓ : Fin (k + 1), c ℓ - c j))) / 2 := by
          rw [← Finset.sum_div]
        _ = ((k : ℝ) * ∑ j : Fin (k + 1), c j +
              (((k + 1 : ℕ) : ℝ) * ∑ ℓ : Fin (k + 1), c ℓ - ∑ j : Fin (k + 1), c j)) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (((k + 1 : ℕ) : ℝ) - 1) * ∑ j : Fin (k + 1), c j := by
          rw [Nat.cast_succ]; ring
  have hfactor : 0 ≤ 1 + ((m : ℝ) - 1) * E := by
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, neg_one_mul, ← sub_eq_add_neg, sub_nonneg]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ε])
    | succ k =>
      have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_succ]; linarith
      exact add_nonneg zero_le_one (mul_nonneg hk (Real.exp_pos _).le)
  have hcbs_outer :
      ∑ j : Fin m, a j ^ 2 * ‖s j‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_colsToMatrix]
    have hmul := Finset.sum_mul_sum (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin m))
      (fun j ↦ a j ^ 2) (fun j ↦ ‖s j‖ ^ 2)
    rw [hmul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact Finset.single_le_sum (f := fun ℓ ↦ a j ^ 2 * ‖s ℓ‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  calc
    quadGradResidual μ f r
        ≤ (1 + ((m : ℝ) - 1) * E) * ∑ j : Fin m, a j ^ 2 * ‖s j‖ ^ 2 := by
      rw [hcount] at hsplit; linarith
    _ ≤ (1 + ((m : ℝ) - 1) * E) * (‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcbs_outer hfactor
    _ = ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 * (1 + ((m : ℝ) - 1) * Real.exp (-σ ^ 2 * ε ^ 2 / 2)) :=
      by ring

/-- Paper-strength residual bound (`main.tex:384-385`) with leading factor `2`, deduced from
`rastrigin_residual_bound_sharp` for any `m : ℕ`, `σ : ℝ`, and separation `ε ≥ 0`. -/
theorem rastrigin_residual_bound_of_sep {covMat : Matrix (Fin n) (Fin n) ℝ}
    (hC : covMat.PosSemidef) {f r : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)} {s : Fin m → EuclideanSpace ℝ (Fin n)} {ψ : Fin m → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ j ℓ : Fin m, j ≠ ℓ →
      ε ≤ sigmaNorm covMat (s j + s ℓ) ∧ ε ≤ sigmaNorm covMat (s j - s ℓ))
    (σ : ℝ) (hr : IsQuadraticFun r) (hfg : f = r + rastriginDisturbance a s ψ) :
    quadGradResidual (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)) f r ≤
      2 * ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 *
        (1 + ((m : ℝ) - 1) * Real.exp (-σ ^ 2 * ε ^ 2 / 2)) := by
  have hsharp := rastrigin_residual_bound_sharp hC hε hsep σ hr hfg
  have hfactor : 0 ≤ 1 + ((m : ℝ) - 1) * Real.exp (-σ ^ 2 * ε ^ 2 / 2) := by
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, neg_one_mul, ← sub_eq_add_neg, sub_nonneg]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ε])
    | succ k =>
      have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by rw [Nat.cast_succ]; linarith
      exact add_nonneg zero_le_one (mul_nonneg hk (Real.exp_pos _).le)
  have hrhs_nonneg :
      0 ≤ ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 *
        (1 + ((m : ℝ) - 1) * Real.exp (-σ ^ 2 * ε ^ 2 / 2)) := by
    positivity
  linarith

/-- Theorem 2.3 (`main.tex:370-387`): residual bound for a Rastrigin-type model
with `m ≥ 2` cosine modes, positive definite covariance `covMat`, and minimum covariance-weighted
separation `ε = rastriginMinSep hm covMat s`. -/
theorem rastrigin_residual_bound (hm : 2 ≤ m) {covMat : Matrix (Fin n) (Fin n) ℝ}
    (hC : covMat.PosDef) {f r : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)} {s : Fin m → EuclideanSpace ℝ (Fin n)} {ψ : Fin m → ℝ}
    (σ : ℝ) (hr : IsQuadraticFun r) (hfg : f = r + rastriginDisturbance a s ψ) :
    quadGradResidual (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)) f r ≤
      2 * ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 *
        (1 + ((m : ℝ) - 1) * Real.exp (-σ ^ 2 * rastriginMinSep hm covMat s ^ 2 / 2)) :=
  rastrigin_residual_bound_of_sep hC.posSemidef (rastriginMinSep_nonneg hm covMat s)
    (fun _ _ hjl ↦ rastriginMinSep_le hm covMat s hjl) σ hr hfg

end RastriginBound

end Papers.arxiv_2308_09556
