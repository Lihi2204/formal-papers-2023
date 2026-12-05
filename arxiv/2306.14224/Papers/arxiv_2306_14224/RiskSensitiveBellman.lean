module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2306_14224.AverageBellman

/-!
# Risk-Sensitive Bellman Operator and Local Contraction (`Proposition 2`)

Formalization of Section 3 (Part I) of Łukasz Stettner, *Long run stochastic control problems
with general discounting* (`arXiv:2306.14224`, Section 3 lines 378–437, Equations
`\eqref{B2n}`–`\eqref{eqpom3}`):

## Main declarations

- `Papers.«arxiv-2306.14224».riskBellmanSlice` and `Papers.«arxiv-2306.14224».riskBellmanOp`:
  the risk-sensitive Bellman operators $\Psi^{rg-}$ (`isMax = false`, $\gamma < 0$) and
  $\Psi^{rg+}$ (`isMax = true`, $\gamma > 0$) on $C_{sp}$ (`TimeSpanBCF E`).
- `Papers.«arxiv-2306.14224».riskBellmanRadius`: explicit local contraction factor
  $\Lambda(M) = 1 - (1 - \Delta) e^{-M} \in (0, 1)$.
- `Papers.«arxiv-2306.14224».prop2`: local contraction of $\Psi^{rgs}$ on the open ball
  $\{\|w\|_{sp} < M\}$ in $C_{sp}$ under `(A.1)` and `(A.2)`.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 3 lines
378–437).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Exponential Moment Integrals and Tilted Measures -/

section ExponentialIntegrals

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma integrable_exp_bcf (μ : Measure E) [IsFiniteMeasure μ] (f : E →ᵇ ℝ) :
    Integrable (fun y ↦ Real.exp (f y)) μ :=
  Integrable.of_bound ((Real.continuous_exp.comp f.continuous).measurable.aestronglyMeasurable)
    (Real.exp ‖f‖) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm y)))

lemma integral_exp_pos (μ : Measure E) [IsProbabilityMeasure μ] (f : E →ᵇ ℝ) :
    0 < ∫ y, Real.exp (f y) ∂μ := by
  have hlow : Real.exp (-‖f‖) ≤ ∫ y, Real.exp (f y) ∂μ := by
    calc
      Real.exp (-‖f‖) = ∫ _y, Real.exp (-‖f‖) ∂μ := by simp
      _ ≤ ∫ y, Real.exp (f y) ∂μ :=
        integral_mono (integrable_const _) (integrable_exp_bcf μ f) fun y ↦
          Real.exp_le_exp.mpr (neg_le_of_abs_le (f.norm_coe_le_norm y))
  exact lt_of_lt_of_le (Real.exp_pos _) hlow

lemma log_integral_exp_add_const (μ : Measure E) [IsProbabilityMeasure μ] (f : E →ᵇ ℝ) (r : ℝ) :
    Real.log (∫ y, Real.exp ((f + BoundedContinuousFunction.const E r) y) ∂μ) =
      Real.log (∫ y, Real.exp (f y) ∂μ) + r := by
  have heq : (fun y ↦ Real.exp ((f + BoundedContinuousFunction.const E r) y)) =
      fun y ↦ Real.exp (f y) * Real.exp r := by
    ext y; simp [Real.exp_add]
  rw [heq, integral_mul_const, Real.log_mul (integral_exp_pos μ f).ne' (Real.exp_pos r).ne',
    Real.log_exp]

/-- Exponentially tilted probability measure $d\nu_f = \frac{e^f}{\int e^f\,d\mu}\,d\mu$. -/
def tiltedProb (μ : Measure E) (f : E →ᵇ ℝ) : Measure E :=
  (ENNReal.ofReal ((∫ y, Real.exp (f y) ∂μ)⁻¹)) •
    μ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (f y)))

lemma isProbabilityMeasure_tiltedProb (μ : Measure E) [IsProbabilityMeasure μ] (f : E →ᵇ ℝ) :
    IsProbabilityMeasure (tiltedProb μ f) := by
  refine ⟨?_⟩
  unfold tiltedProb
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_bcf μ f)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hpos := integral_exp_pos μ f
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

lemma integral_tiltedProb (μ : Measure E) [IsProbabilityMeasure μ] (f g : E →ᵇ ℝ) :
    ∫ y, g y ∂tiltedProb μ f =
      (∫ y, Real.exp (f y) ∂μ)⁻¹ * ∫ y, Real.exp (f y) * g y ∂μ := by
  unfold tiltedProb
  have hpos := integral_exp_pos μ f
  have hexp_meas : Measurable (fun y ↦ Real.exp (f y)) :=
    (Real.continuous_exp.comp f.continuous).measurable
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hexp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos (f y)).le, smul_eq_mul]

lemma tiltedProb_apply_ge_of_bounds (μ : Measure E) [IsProbabilityMeasure μ] (f : E →ᵇ ℝ)
    {M : ℝ} (hlow : ∀ y, 0 ≤ f y) (hhigh : ∀ y, f y ≤ M)
    {D : Set E} (hD : MeasurableSet D) :
    Real.exp (-M) * (μ D).toReal ≤ (tiltedProb μ f D).toReal := by
  have hpos := integral_exp_pos μ f
  have hint := integrable_exp_bcf μ f
  have hZ_le : ∫ y, Real.exp (f y) ∂μ ≤ Real.exp M := by
    calc
      ∫ y, Real.exp (f y) ∂μ ≤ ∫ _y, Real.exp M ∂μ :=
        integral_mono hint (integrable_const _) fun y ↦ Real.exp_le_exp.mpr (hhigh y)
      _ = Real.exp M := by simp
  have hnum_ge : μ D ≤ ∫⁻ y in D, ENNReal.ofReal (Real.exp (f y)) ∂μ := by
    calc
      μ D = ∫⁻ _ in D, 1 ∂μ := by rw [setLIntegral_one]
      _ ≤ ∫⁻ y in D, ENNReal.ofReal (Real.exp (f y)) ∂μ :=
        setLIntegral_mono' hD fun y _ ↦
          ENNReal.one_le_ofReal.mpr (Real.one_le_exp (hlow y))
  unfold tiltedProb
  rw [smul_apply, withDensity_apply _ hD, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
  have hfin : (∫⁻ y in D, ENNReal.ofReal (Real.exp (f y)) ∂μ) ≠ ⊤ := by
    have hle_univ :=
      setLIntegral_le_lintegral (μ := μ) D (fun y ↦ ENNReal.ofReal (Real.exp (f y)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      at hle_univ
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_univ
  have htoReal_ge : (μ D).toReal ≤ (∫⁻ y in D, ENNReal.ofReal (Real.exp (f y)) ∂μ).toReal :=
    ENNReal.toReal_mono hfin hnum_ge
  have hinv_ge : Real.exp (-M) ≤ (∫ y, Real.exp (f y) ∂μ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hZ_le
  calc
    Real.exp (-M) * (μ D).toReal ≤ (∫ y, Real.exp (f y) ∂μ)⁻¹ * (μ D).toReal :=
      mul_le_mul_of_nonneg_right hinv_ge ENNReal.toReal_nonneg
    _ ≤ (∫ y, Real.exp (f y) ∂μ)⁻¹ *
          (∫⁻ y in D, ENNReal.ofReal (Real.exp (f y)) ∂μ).toReal :=
      mul_le_mul_of_nonneg_left htoReal_ge (inv_nonneg.mpr hpos.le)

/-- Local contraction factor $\Lambda(M) = 1 - (1 - \Delta) e^{-M} \in (0, 1)$ for the
risk-sensitive Bellman operator on functions with span `< M`. -/
def riskBellmanRadius (Δ M : ℝ) : ℝ :=
  1 - (1 - Δ) * Real.exp (-M)

lemma riskBellmanRadius_def (Δ M : ℝ) :
    riskBellmanRadius Δ M = 1 - (1 - Δ) * Real.exp (-M) := rfl

lemma riskBellmanRadius_pos {Δ M : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1) (hM : 0 < M) :
    0 < riskBellmanRadius Δ M := by
  unfold riskBellmanRadius
  have h1 : 1 - Δ ≤ 1 := by linarith
  have h2 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : 0 ≤ 1 - Δ := by linarith
  have h4 : 0 < Real.exp (-M) := Real.exp_pos _
  nlinarith

lemma riskBellmanRadius_lt_one {Δ M : ℝ} (hΔ1 : Δ < 1) :
    riskBellmanRadius Δ M < 1 := by
  unfold riskBellmanRadius
  have : 0 < (1 - Δ) * Real.exp (-M) := mul_pos (by linarith) (Real.exp_pos _)
  linarith

/-- Mean-value-theorem oscillation contraction for $\ln \int e^f\,d\mu_1 - \ln \int e^f\,d\mu_2$
on bounded continuous functions with span $\le M$. -/
lemma log_integral_exp_sub_le_of_measure_sub_le [Nonempty E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Δ M : ℝ} (hM : 0 < M)
    (hmeas : ∀ {D : Set E}, MeasurableSet D → (μ₁ D).toReal - (μ₂ D).toReal ≤ Δ)
    (f₁ f₂ : E →ᵇ ℝ) (hsp₁ : rawSpan f₁ ≤ M) (hsp₂ : rawSpan f₂ ≤ M) :
    (Real.log (∫ y, Real.exp (f₁ y) ∂μ₁) - Real.log (∫ y, Real.exp (f₂ y) ∂μ₁)) -
      (Real.log (∫ y, Real.exp (f₁ y) ∂μ₂) - Real.log (∫ y, Real.exp (f₂ y) ∂μ₂)) ≤
      riskBellmanRadius Δ M * rawSpan (f₁ - f₂) := by
  let m₁ : ℝ := ⨅ y, f₁ y
  let m₂ : ℝ := ⨅ y, f₂ y
  let g₁ : E →ᵇ ℝ := f₁ - BoundedContinuousFunction.const E m₁
  let g₂ : E →ᵇ ℝ := f₂ - BoundedContinuousFunction.const E m₂
  have hg₁_low : ∀ y, 0 ≤ g₁ y := fun y ↦ sub_nonneg.mpr (ciInf_le f₁.isBounded_range.bddBelow y)
  have hg₂_low : ∀ y, 0 ≤ g₂ y := fun y ↦ sub_nonneg.mpr (ciInf_le f₂.isBounded_range.bddBelow y)
  have hg₁_high : ∀ y, g₁ y ≤ M := fun y ↦
    (sub_le_sub_right (le_ciSup f₁.isBounded_range.bddAbove y) _).trans hsp₁
  have hg₂_high : ∀ y, g₂ y ≤ M := fun y ↦
    (sub_le_sub_right (le_ciSup f₂.isBounded_range.bddAbove y) _).trans hsp₂
  have hshift₁ : f₁ = g₁ + BoundedContinuousFunction.const E m₁ := by ext y; simp [g₁]
  have hshift₂ : f₂ = g₂ + BoundedContinuousFunction.const E m₂ := by ext y; simp [g₂]
  have hspan_g : rawSpan (g₁ - g₂) = rawSpan (f₁ - f₂) := by
    have heq : ((g₁ - g₂ : E →ᵇ ℝ) : E → ℝ) = fun y ↦ (f₁ - f₂) y - (m₁ - m₂) := by
      ext y; simp [g₁, g₂]; ring
    rw [heq]
    exact rawSpan_sub_const_right (f₁ - f₂).isBounded_range.bddAbove
      (f₁ - f₂).isBounded_range.bddBelow (m₁ - m₂)
  rw [← hspan_g, hshift₁, hshift₂, log_integral_exp_add_const μ₁ g₁ m₁,
    log_integral_exp_add_const μ₁ g₂ m₂, log_integral_exp_add_const μ₂ g₁ m₁,
    log_integral_exp_add_const μ₂ g₂ m₂]
  have hcancel :
      ((Real.log (∫ y, Real.exp (g₁ y) ∂μ₁) + m₁) - (Real.log (∫ y, Real.exp (g₂ y) ∂μ₁) + m₂)) -
      ((Real.log (∫ y, Real.exp (g₁ y) ∂μ₂) + m₁) - (Real.log (∫ y, Real.exp (g₂ y) ∂μ₂) + m₂)) =
      (Real.log (∫ y, Real.exp (g₁ y) ∂μ₁) - Real.log (∫ y, Real.exp (g₁ y) ∂μ₂)) -
      (Real.log (∫ y, Real.exp (g₂ y) ∂μ₁) - Real.log (∫ y, Real.exp (g₂ y) ∂μ₂)) := by ring
  rw [hcancel]
  let h_t : ℝ → E →ᵇ ℝ := fun t ↦ g₂ + t • (g₁ - g₂)
  let φ_log : Measure E → ℝ → ℝ := fun μ t ↦ Real.log (∫ y, Real.exp (h_t t y) ∂μ)
  have hderiv_log : ∀ (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ),
      HasDerivAt (φ_log μ) (∫ y, (g₁ - g₂) y ∂tiltedProb μ (h_t t)) t := by
    intro μ _ t₀
    let B : ℝ := M + (|t₀| + 1) * (2 * M)
    let bound : E → ℝ := fun _ ↦ Real.exp B * (2 * M)
    have hdiff_bd : ∀ y, |(g₁ - g₂) y| ≤ 2 * M := by
      intro y
      have h1 := hg₁_low y; have h2 := hg₁_high y; have h3 := hg₂_low y; have h4 := hg₂_high y
      change |g₁ y - g₂ y| ≤ 2 * M
      rw [abs_le]; constructor <;> linarith
    have hderiv_Z : HasDerivAt (fun t ↦ ∫ y, Real.exp (h_t t y) ∂μ)
        (∫ y, Real.exp (h_t t₀ y) * (g₁ - g₂) y ∂μ) t₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t y ↦ Real.exp (h_t t y))
        (F' := fun t y ↦ Real.exp (h_t t y) * (g₁ - g₂) y)
        (bound := bound)
        (Metric.ball_mem_nhds t₀ zero_lt_one)
        (Filter.Eventually.of_forall fun t ↦
          ((Real.continuous_exp.comp (h_t t).continuous).measurable.aestronglyMeasurable))
        (integrable_exp_bcf μ (h_t t₀))
        (((Real.continuous_exp.comp (h_t t₀).continuous).mul
          (g₁ - g₂).continuous).measurable.aestronglyMeasurable)
        (ae_of_all _ fun y t ht ↦ ?_)
        (integrable_const (Real.exp B * (2 * M)))
        (ae_of_all _ fun y t _ ↦ ?_)).2
      · rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_abs : |t| ≤ |t₀| + 1 := by linarith [(abs_sub_abs_le_abs_sub t t₀)]
        have hht_le : h_t t y ≤ B := by
          have h1 : t * (g₁ - g₂) y ≤ |t| * |(g₁ - g₂) y| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          have h2 : |t| * |(g₁ - g₂) y| ≤ (|t₀| + 1) * (2 * M) :=
            mul_le_mul ht_abs (hdiff_bd y) (abs_nonneg _) (by positivity)
          change g₂ y + t * (g₁ - g₂) y ≤ M + (|t₀| + 1) * (2 * M)
          linarith [hg₂_high y]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr hht_le) (hdiff_bd y) (abs_nonneg _)
          (Real.exp_pos _).le
      · have hlin : HasDerivAt (fun s : ℝ ↦ g₂ y + s * (g₁ - g₂) y) ((g₁ - g₂) y) t := by
          simpa using ((hasDerivAt_id t).mul_const ((g₁ - g₂) y)).const_add (g₂ y)
        simpa [h_t] using hlin.exp
    rw [integral_tiltedProb μ (h_t t₀) (g₁ - g₂), mul_comm]
    exact hderiv_Z.log (integral_exp_pos μ (h_t t₀)).ne'
  let ψ : ℝ → ℝ := fun t ↦ φ_log μ₁ t - φ_log μ₂ t
  have hψ_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ
        ((∫ y, (g₁ - g₂) y ∂tiltedProb μ₁ (h_t t)) - (∫ y, (g₁ - g₂) y ∂tiltedProb μ₂ (h_t t)))
        t := fun t _ ↦ (hderiv_log μ₁ t).sub (hderiv_log μ₂ t)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ _) zero_lt_one
    (fun t ht ↦ (hψ_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ_diff t (Set.Ioo_subset_Icc_self ht))
  have hξ_low : ∀ y, 0 ≤ h_t ξ y := by
    intro y
    have h0 : 0 ≤ ξ := hξ_mem.1.le
    have h1 : ξ ≤ 1 := hξ_mem.2.le
    have heq : h_t ξ y = (1 - ξ) * g₂ y + ξ * g₁ y := by simp [h_t]; ring
    rw [heq]
    exact add_nonneg (mul_nonneg (by linarith) (hg₂_low y)) (mul_nonneg h0 (hg₁_low y))
  have hξ_high : ∀ y, h_t ξ y ≤ M := by
    intro y
    have h0 : 0 ≤ ξ := hξ_mem.1.le
    have h1 : ξ ≤ 1 := hξ_mem.2.le
    have heq : h_t ξ y = (1 - ξ) * g₂ y + ξ * g₁ y := by simp [h_t]; ring
    rw [heq]
    nlinarith [hg₁_high y, hg₂_high y]
  have : IsProbabilityMeasure (tiltedProb μ₁ (h_t ξ)) :=
    isProbabilityMeasure_tiltedProb μ₁ (h_t ξ)
  have : IsProbabilityMeasure (tiltedProb μ₂ (h_t ξ)) :=
    isProbabilityMeasure_tiltedProb μ₂ (h_t ξ)
  have htilt_sub : ∀ {D : Set E}, MeasurableSet D →
      (tiltedProb μ₁ (h_t ξ) D).toReal - (tiltedProb μ₂ (h_t ξ) D).toReal ≤
        riskBellmanRadius Δ M := by
    intro D hD
    have h1 := tiltedProb_apply_ge_of_bounds μ₁ (h_t ξ) hξ_low hξ_high hD.compl
    have h2 := tiltedProb_apply_ge_of_bounds μ₂ (h_t ξ) hξ_low hξ_high hD
    have hprob1 : (tiltedProb μ₁ (h_t ξ) D).toReal + (tiltedProb μ₁ (h_t ξ) Dᶜ).toReal = 1 := by
      have hc := congrArg ENNReal.toReal (prob_compl_eq_one_sub (μ := tiltedProb μ₁ (h_t ξ)) hD)
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
      linarith
    have hprob2 : (μ₁ D).toReal + (μ₁ Dᶜ).toReal = 1 := by
      have hc := congrArg ENNReal.toReal (prob_compl_eq_one_sub (μ := μ₁) hD)
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
      linarith
    have hD_le := hmeas hD
    unfold riskBellmanRadius
    have hexp0 : 0 ≤ Real.exp (-M) := (Real.exp_pos _).le
    nlinarith
  have hslope_le := integral_sub_integral_le_dobrushin_mul_rawSpan htilt_sub
    (g₁ - g₂).continuous.measurable (g₁ - g₂).isBounded_range.bddAbove
    (g₁ - g₂).isBounded_range.bddBelow
  have h10 : ψ 1 - ψ 0 =
      (Real.log (∫ y, Real.exp (g₁ y) ∂μ₁) - Real.log (∫ y, Real.exp (g₁ y) ∂μ₂)) -
      (Real.log (∫ y, Real.exp (g₂ y) ∂μ₁) - Real.log (∫ y, Real.exp (g₂ y) ∂μ₂)) := by
    have h_at_1 : h_t 1 = g₁ := by ext y; simp [h_t]
    have h_at_0 : h_t 0 = g₂ := by ext y; simp [h_t]
    simp [ψ, φ_log, h_at_1, h_at_0]
  rw [← h10]
  have hdiv : (ψ 1 - ψ 0) / (1 - 0) = ψ 1 - ψ 0 := by simp
  rw [← hdiv, ← hξ_eq]
  exact hslope_le

end ExponentialIntegrals

/-! ### 2. Risk-Sensitive Bellman Operators and Local Contraction (`Proposition 2`) -/

section RiskBellmanOperator

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [Nonempty E] [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]

omit [Nonempty E] [CompactSpace U] [Nonempty U] in
private lemma log_exp_mul_integral_exp (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ)
    (f : E →ᵇ ℝ) :
    Real.log (Real.exp r * ∫ y, Real.exp (f y) ∂μ) =
      r + Real.log (∫ y, Real.exp (f y) ∂μ) := by
  rw [Real.log_mul (Real.exp_pos r).ne' (integral_exp_pos μ f).ne', Real.log_exp]

/-- One-step risk-sensitive Bellman action objective
$\ln\bigl[e^{\phi(i) c(x, a) \gamma} \int_E e^{w(i+1, y)}\,\mathbb{P}^a(x, dy)\bigr]$. -/
def riskBellmanKernel (P : Kernel (E × U) E)
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (w : TimeSpanBCF E) (i : ℕ) (q : E × U) : ℝ :=
  Real.log (Real.exp (φ i * c q * γ) * ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q)

omit [OpensMeasurableSpace E] [CompactSpace U] [Nonempty U] in
lemma riskBellmanKernel_def (P : Kernel (E × U) E)
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (w : TimeSpanBCF E) (i : ℕ) (q : E × U) :
    riskBellmanKernel P φ c γ w i q =
      Real.log (Real.exp (φ i * c q * γ) * ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q) := rfl

omit [CompactSpace U] [Nonempty U] in
lemma riskBellmanKernel_eq (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (w : TimeSpanBCF E) (i : ℕ) (q : E × U) :
    riskBellmanKernel P φ c γ w i q =
      φ i * c q * γ + Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q) :=
  log_exp_mul_integral_exp (P q) _ (w.toSeq (i + 1))

omit [CompactSpace U] [Nonempty U] in
lemma continuous_riskBellmanKernel {P : Kernel (E × U) E} [IsMarkovKernel P]
    (hA2 : SatisfiesA2 P) (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (w : TimeSpanBCF E) (i : ℕ) :
    Continuous (riskBellmanKernel P φ c γ w i) := by
  have heq : riskBellmanKernel P φ c γ w i = fun q : E × U ↦
      φ i * c q * γ + Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q) := by
    ext q; exact riskBellmanKernel_eq P φ c γ w i q
  rw [heq]
  let expW : E →ᵇ ℝ :=
    { toFun := fun y ↦ Real.exp (w.toSeq (i + 1) y)
      continuous_toFun := Real.continuous_exp.comp (w.toSeq (i + 1)).continuous
      map_bounded' := ⟨2 * Real.exp ‖w.toSeq (i + 1)‖, fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        have h1 : |Real.exp (w.toSeq (i + 1) y₁)| ≤ Real.exp ‖w.toSeq (i + 1)‖ := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((w.toSeq (i + 1)).norm_coe_le_norm y₁))
        have h2 : |Real.exp (w.toSeq (i + 1) y₂)| ≤ Real.exp ‖w.toSeq (i + 1)‖ := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((w.toSeq (i + 1)).norm_coe_le_norm y₂))
        have htri := abs_sub (Real.exp (w.toSeq (i + 1) y₁)) (Real.exp (w.toSeq (i + 1) y₂))
        linarith⟩ }
  exact ((continuous_const.mul c.continuous).mul continuous_const).add
    ((hA2 expW).log fun q ↦ (integral_exp_pos (P q) (w.toSeq (i + 1))).ne')

omit [CompactSpace U] [Nonempty U] in
lemma abs_riskBellmanKernel_le {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (w : TimeSpanBCF E) (i : ℕ) (q : E × U) :
    |riskBellmanKernel P φ c γ w i q| ≤ |γ| * ‖c‖ + w.spanSupNorm := by
  rw [riskBellmanKernel_eq]
  have h1 : |φ i * c q * γ| ≤ |γ| * ‖c‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hφ.nonneg i)]
    calc
      φ i * |c q| * |γ| ≤ 1 * ‖c‖ * |γ| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hφ.le_one i) (c.norm_coe_le_norm q) (abs_nonneg _) zero_le_one)
          (abs_nonneg γ)
      _ = |γ| * ‖c‖ := by ring
  have hw_bd := w.norm_toSeq_le_spanSupNorm (i + 1)
  have hZ_low : Real.exp (-w.spanSupNorm) ≤ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q := by
    calc
      Real.exp (-w.spanSupNorm) = ∫ _y, Real.exp (-w.spanSupNorm) ∂P q := by simp
      _ ≤ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q :=
        integral_mono (integrable_const _) (integrable_exp_bcf (P q) (w.toSeq (i + 1))) fun y ↦
          Real.exp_le_exp.mpr (by
            have hy := (abs_le.mp (((w.toSeq (i + 1)).norm_coe_le_norm y).trans hw_bd)).1
            linarith)
  have hZ_high : ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q ≤ Real.exp w.spanSupNorm := by
    calc
      ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q ≤ ∫ _y, Real.exp w.spanSupNorm ∂P q :=
        integral_mono (integrable_exp_bcf (P q) (w.toSeq (i + 1))) (integrable_const _) fun y ↦
          Real.exp_le_exp.mpr (((le_abs_self _).trans ((w.toSeq (i + 1)).norm_coe_le_norm y)).trans
            hw_bd)
      _ = Real.exp w.spanSupNorm := by simp
  have h2 : |Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P q)| ≤ w.spanSupNorm := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hZ_low
      rwa [Real.log_exp] at this
    · have := Real.log_le_log (integral_exp_pos (P q) (w.toSeq (i + 1))) hZ_high
      rwa [Real.log_exp] at this
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Unnormalized risk-sensitive Bellman slice at time index `i` (`isMax = true` for $\Psi^{rg+}$
when $\gamma > 0$, `isMax = false` for $\Psi^{rg-}$ when $\gamma < 0$). -/
def riskBellmanSlice {P : Kernel (E × U) E} [IsMarkovKernel P]
    (hA2 : SatisfiesA2 P) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (isMax : Bool) (w : TimeSpanBCF E) (i : ℕ) : E →ᵇ ℝ where
  toFun x := if isMax then ⨆ a : U, riskBellmanKernel P φ c γ w i (x, a)
    else ⨅ a : U, riskBellmanKernel P φ c γ w i (x, a)
  continuous_toFun := by
    cases isMax
    · exact continuous_iInf_compact (continuous_riskBellmanKernel hA2 φ c γ w i)
    · exact continuous_iSup_compact (continuous_riskBellmanKernel hA2 φ c γ w i)
  map_bounded' := ⟨2 * (|γ| * ‖c‖ + w.spanSupNorm), fun x₁ x₂ ↦ by
    have hbd_x : ∀ x : E,
        |(if isMax then ⨆ a : U, riskBellmanKernel P φ c γ w i (x, a)
          else ⨅ a : U, riskBellmanKernel P φ c γ w i (x, a))| ≤ |γ| * ‖c‖ + w.spanSupNorm := by
      intro x
      have hcont_a : Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w i (x, a)) :=
        (continuous_riskBellmanKernel hA2 φ c γ w i).comp (continuous_const.prodMk continuous_id)
      cases isMax
      · simp only [Bool.false_eq_true, ↓reduceIte, abs_le]
        constructor
        · exact le_ciInf fun a ↦ (abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, a))).1
        · exact (ciInf_le (by simpa using isCompact_univ.bddBelow_image hcont_a.continuousOn)
            (Classical.arbitrary U)).trans
            (abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, Classical.arbitrary U))).2
      · simp only [↓reduceIte, abs_le]
        constructor
        · exact (abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, Classical.arbitrary U))).1.trans
            (le_ciSup (by simpa using isCompact_univ.bddAbove_image hcont_a.continuousOn)
              (Classical.arbitrary U))
        · exact ciSup_le fun a ↦ (abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, a))).2
    rw [Real.dist_eq]
    have htri := abs_sub
      (if isMax then ⨆ a : U, riskBellmanKernel P φ c γ w i (x₁, a)
        else ⨅ a : U, riskBellmanKernel P φ c γ w i (x₁, a))
      (if isMax then ⨆ a : U, riskBellmanKernel P φ c γ w i (x₂, a)
        else ⨅ a : U, riskBellmanKernel P φ c γ w i (x₂, a))
    linarith [hbd_x x₁, hbd_x x₂]⟩

@[simp]
lemma riskBellmanSlice_apply {P : Kernel (E × U) E} [IsMarkovKernel P]
    (hA2 : SatisfiesA2 P) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (isMax : Bool) (w : TimeSpanBCF E) (i : ℕ) (x : E) :
    riskBellmanSlice hA2 hφ c γ isMax w i x =
      if isMax then ⨆ a : U, riskBellmanKernel P φ c γ w i (x, a)
      else ⨅ a : U, riskBellmanKernel P φ c γ w i (x, a) := rfl

/-- Quotient risk-sensitive Bellman operator $\Psi^{rgs} : C_{sp} \to C_{sp}$ (`\eqref{B2n}`,
`\eqref{B2p}`). -/
def riskBellmanOp {P : Kernel (E × U) E} [IsMarkovKernel P]
    (hA2 : SatisfiesA2 P) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (isMax : Bool) (w : TimeSpanBCF E) : TimeSpanBCF E :=
  TimeSpanBCF.ofSeq (riskBellmanSlice hA2 hφ c γ isMax w) <| by
    refine ⟨2 * (|γ| * ‖c‖ + w.spanSupNorm), ?_⟩
    rintro _ ⟨i, rfl⟩
    refine rawSpan_le_two_mul_of_abs_le fun x ↦ ?_
    have hcont_a : Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w i (x, a)) :=
      (continuous_riskBellmanKernel hA2 φ c γ w i).comp (continuous_const.prodMk continuous_id)
    cases isMax
    · change |⨅ a : U, riskBellmanKernel P φ c γ w i (x, a)| ≤ |γ| * ‖c‖ + w.spanSupNorm
      rw [abs_le]
      exact ⟨le_ciInf fun a ↦ (abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, a))).1,
        (ciInf_le (by simpa using isCompact_univ.bddBelow_image hcont_a.continuousOn)
          (Classical.arbitrary U)).trans
          (abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, Classical.arbitrary U))).2⟩
    · change |⨆ a : U, riskBellmanKernel P φ c γ w i (x, a)| ≤ |γ| * ‖c‖ + w.spanSupNorm
      rw [abs_le]
      exact ⟨(abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, Classical.arbitrary U))).1.trans
          (le_ciSup (by simpa using isCompact_univ.bddAbove_image hcont_a.continuousOn)
            (Classical.arbitrary U)),
        ciSup_le fun a ↦ (abs_le.mp (abs_riskBellmanKernel_le hφ c γ w i (x, a))).2⟩

@[simp]
lemma riskBellmanOp_toSeq {P : Kernel (E × U) E} [IsMarkovKernel P]
    (hA2 : SatisfiesA2 P) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (isMax : Bool) (w : TimeSpanBCF E) (i : ℕ) :
    (riskBellmanOp hA2 hφ c γ isMax w).toSeq i =
      riskBellmanSlice hA2 hφ c γ isMax w i -
        BoundedContinuousFunction.const E
          (riskBellmanSlice hA2 hφ c γ isMax w i (Classical.arbitrary E)) := rfl

lemma riskBellmanOp_rawSpan_toSeq_eq {P : Kernel (E × U) E} [IsMarkovKernel P]
    (hA2 : SatisfiesA2 P) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (isMax : Bool) (w : TimeSpanBCF E) (i : ℕ) :
    rawSpan ((riskBellmanOp hA2 hφ c γ isMax w).toSeq i) =
      rawSpan (riskBellmanSlice hA2 hφ c γ isMax w i) :=
  rawSpan_sub_const_right (riskBellmanSlice hA2 hφ c γ isMax w i).isBounded_range.bddAbove
    (riskBellmanSlice hA2 hφ c γ isMax w i).isBounded_range.bddBelow _

/-- **Proposition 2** (`Ge.tex`, `\label{prop2}`): Under `(A.1)` and `(A.2)`, the risk-sensitive
Bellman operators $\Psi^{rg-}$ and $\Psi^{rg+}$ are local contractions on $C_{sp}$: whenever
$\|w_1\|_{sp} < M$ and $\|w_2\|_{sp} < M$,
$$\|\Psi^{rgs} w_1 - \Psi^{rgs} w_2\|_{sp} \le \Lambda(M) \|w_1 - w_2\|_{sp}$$
with $\Lambda(M) = 1 - (1 - \Delta) e^{-M} \in (0, 1)$. -/
theorem prop2 {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (isMax : Bool)
    {M : ℝ} (hM : 0 < M) {w₁ w₂ : TimeSpanBCF E} (hw₁ : ‖w₁‖ < M) (hw₂ : ‖w₂‖ < M) :
    dist (riskBellmanOp hA2 hφ c γ isMax w₁) (riskBellmanOp hA2 hφ c γ isMax w₂) ≤
      riskBellmanRadius Δ M * dist w₁ w₂ := by
  rw [dist_eq_norm, dist_eq_norm, TimeSpanBCF.norm_def, TimeSpanBCF.norm_def]
  refine TimeSpanBCF.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
  have hsp₁ : rawSpan (w₁.toSeq (i + 1)) ≤ M := (w₁.rawSpan_le_spanSupNorm (i + 1)).trans hw₁.le
  have hsp₂ : rawSpan (w₂.toSeq (i + 1)) ≤ M := (w₂.rawSpan_le_spanSupNorm (i + 1)).trans hw₂.le
  have hdiff_eq :
      (((riskBellmanOp hA2 hφ c γ isMax w₁ - riskBellmanOp hA2 hφ c γ isMax w₂).toSeq i :
        E →ᵇ ℝ) : E → ℝ) =
      fun x ↦ (riskBellmanSlice hA2 hφ c γ isMax w₁ i x -
        riskBellmanSlice hA2 hφ c γ isMax w₂ i x) -
        (riskBellmanSlice hA2 hφ c γ isMax w₁ i (Classical.arbitrary E) -
        riskBellmanSlice hA2 hφ c γ isMax w₂ i (Classical.arbitrary E)) := by
    ext x
    change (riskBellmanOp hA2 hφ c γ isMax w₁).toSeq i x -
      (riskBellmanOp hA2 hφ c γ isMax w₂).toSeq i x = _
    simp only [riskBellmanOp_toSeq, sub_apply, BoundedContinuousFunction.const_apply]
    ring
  rw [hdiff_eq, rawSpan_sub_const_right
    (f := fun x ↦ riskBellmanSlice hA2 hφ c γ isMax w₁ i x -
      riskBellmanSlice hA2 hφ c γ isMax w₂ i x)
    ((riskBellmanSlice hA2 hφ c γ isMax w₁ i -
      riskBellmanSlice hA2 hφ c γ isMax w₂ i).isBounded_range.bddAbove)
    ((riskBellmanSlice hA2 hφ c γ isMax w₁ i -
      riskBellmanSlice hA2 hφ c γ isMax w₂ i).isBounded_range.bddBelow)]
  refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
  have hkernel_diff : ∀ a : U,
      riskBellmanKernel P φ c γ w₁ i (x, a) - riskBellmanKernel P φ c γ w₂ i (x, a) =
        Real.log (∫ y, Real.exp (w₁.toSeq (i + 1) y) ∂P (x, a)) -
          Real.log (∫ y, Real.exp (w₂.toSeq (i + 1) y) ∂P (x, a)) := by
    intro a; simp only [riskBellmanKernel_eq]; ring
  have hkernel_diff' : ∀ a : U,
      riskBellmanKernel P φ c γ w₁ i (x', a) - riskBellmanKernel P φ c γ w₂ i (x', a) =
        Real.log (∫ y, Real.exp (w₁.toSeq (i + 1) y) ∂P (x', a)) -
          Real.log (∫ y, Real.exp (w₂.toSeq (i + 1) y) ∂P (x', a)) := by
    intro a; simp only [riskBellmanKernel_eq]; ring
  have hcont₁ : ∀ z : E, Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w₁ i (z, a)) :=
    fun z ↦ (continuous_riskBellmanKernel hA2 φ c γ w₁ i).comp
      (continuous_const.prodMk continuous_id)
  have hcont₂ : ∀ z : E, Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w₂ i (z, a)) :=
    fun z ↦ (continuous_riskBellmanKernel hA2 φ c γ w₂ i).comp
      (continuous_const.prodMk continuous_id)
  have hex_action : ∃ a a' : U,
      (riskBellmanSlice hA2 hφ c γ isMax w₁ i x - riskBellmanSlice hA2 hφ c γ isMax w₂ i x) -
      (riskBellmanSlice hA2 hφ c γ isMax w₁ i x' - riskBellmanSlice hA2 hφ c γ isMax w₂ i x') ≤
      (riskBellmanKernel P φ c γ w₁ i (x, a) - riskBellmanKernel P φ c γ w₂ i (x, a)) -
      (riskBellmanKernel P φ c γ w₁ i (x', a') - riskBellmanKernel P φ c γ w₂ i (x', a')) := by
    cases isMax
    · obtain ⟨a, _, ha⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont₂ x).continuousOn
      obtain ⟨a', _, ha'⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont₁ x').continuousOn
      refine ⟨a, a', ?_⟩
      simp only [riskBellmanSlice, Bool.false_eq_true, ↓reduceIte, BoundedContinuousFunction.coe_mk]
      have h1 : (⨅ b : U, riskBellmanKernel P φ c γ w₁ i (x, b)) ≤
          riskBellmanKernel P φ c γ w₁ i (x, a) :=
        ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont₁ x).continuousOn) a
      have h2 : (⨅ b : U, riskBellmanKernel P φ c γ w₂ i (x, b)) =
          riskBellmanKernel P φ c γ w₂ i (x, a) :=
        le_antisymm
          (ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont₂ x).continuousOn) a)
          (le_ciInf fun b ↦ ha (Set.mem_univ b))
      have h3 : (⨅ b : U, riskBellmanKernel P φ c γ w₁ i (x', b)) =
          riskBellmanKernel P φ c γ w₁ i (x', a') :=
        le_antisymm
          (ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont₁ x').continuousOn) a')
          (le_ciInf fun b ↦ ha' (Set.mem_univ b))
      have h4 : (⨅ b : U, riskBellmanKernel P φ c γ w₂ i (x', b)) ≤
          riskBellmanKernel P φ c γ w₂ i (x', a') :=
        ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont₂ x').continuousOn) a'
      linarith
    · obtain ⟨a, _, ha⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont₁ x).continuousOn
      obtain ⟨a', _, ha'⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont₂ x').continuousOn
      refine ⟨a, a', ?_⟩
      simp only [riskBellmanSlice, ↓reduceIte, BoundedContinuousFunction.coe_mk]
      have h1 : (⨆ b : U, riskBellmanKernel P φ c γ w₁ i (x, b)) =
          riskBellmanKernel P φ c γ w₁ i (x, a) :=
        le_antisymm (ciSup_le fun b ↦ ha (Set.mem_univ b))
          (le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont₁ x).continuousOn) a)
      have h2 : riskBellmanKernel P φ c γ w₂ i (x, a) ≤
          ⨆ b : U, riskBellmanKernel P φ c γ w₂ i (x, b) :=
        le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont₂ x).continuousOn) a
      have h3 : riskBellmanKernel P φ c γ w₁ i (x', a') ≤
          ⨆ b : U, riskBellmanKernel P φ c γ w₁ i (x', b) :=
        le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont₁ x').continuousOn) a'
      have h4 : (⨆ b : U, riskBellmanKernel P φ c γ w₂ i (x', b)) =
          riskBellmanKernel P φ c γ w₂ i (x', a') :=
        le_antisymm (ciSup_le fun b ↦ ha' (Set.mem_univ b))
          (le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont₂ x').continuousOn) a')
      linarith
  obtain ⟨a, a', haa'⟩ := hex_action
  rw [hkernel_diff a, hkernel_diff' a'] at haa'
  have hmvt := log_integral_exp_sub_le_of_measure_sub_le hM
    (fun {D} hD ↦ hA1.measure_sub_le x x' a a' hD)
    (w₁.toSeq (i + 1)) (w₂.toSeq (i + 1)) hsp₁ hsp₂
  have hsp_diff : rawSpan (w₁.toSeq (i + 1) - w₂.toSeq (i + 1)) ≤ (w₁ - w₂).spanSupNorm :=
    (w₁ - w₂).rawSpan_le_spanSupNorm (i + 1)
  have hrad_nonneg : 0 ≤ riskBellmanRadius Δ M :=
    (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le
  exact haa'.trans (hmvt.trans (mul_le_mul_of_nonneg_left hsp_diff hrad_nonneg))

end RiskBellmanOperator

end Papers.arxiv_2306_14224
