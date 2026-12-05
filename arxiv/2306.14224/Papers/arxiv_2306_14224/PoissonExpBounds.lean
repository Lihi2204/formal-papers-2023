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

public import Papers.arxiv_2306_14224.RiskSensitiveSolutions
public import Papers.arxiv_2306_14224.TimeSpanBM

/-!
# Exponential Integrals and Action-Uniform Ratio Dominance on `BoundedMeasurable E`

Helper exponential integral oscillation bounds (`log_integral_exp_sub_le_bm`) and
action-uniform moment-generating-function ratio dominance (`SatisfiesB1Uniform`) for
Łukasz Stettner, *Long run stochastic control problems with general discounting*
(`arXiv:2306.14224`, Section 3 lines 555–589).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

section BoundedMeasurableExp

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_exp_bm (μ : Measure E) [IsFiniteMeasure μ] (f : BoundedMeasurable E) :
    Integrable (fun y ↦ Real.exp (f y)) μ :=
  Integrable.of_bound
    (Real.continuous_exp.measurable.comp f.measurable_toFun).aestronglyMeasurable
    (Real.exp f.supNorm) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.abs_coe_le_supNorm y)))

lemma integral_exp_pos_bm (μ : Measure E) [IsProbabilityMeasure μ] (f : BoundedMeasurable E) :
    0 < ∫ y, Real.exp (f y) ∂μ := by
  have hlow : Real.exp (-f.supNorm) ≤ ∫ y, Real.exp (f y) ∂μ := by
    calc
      Real.exp (-f.supNorm) = ∫ _y, Real.exp (-f.supNorm) ∂μ := by simp
      _ ≤ ∫ y, Real.exp (f y) ∂μ :=
        integral_mono (integrable_const _) (integrable_exp_bm μ f) fun y ↦
          Real.exp_le_exp.mpr (neg_le_of_abs_le (f.abs_coe_le_supNorm y))
  exact lt_of_lt_of_le (Real.exp_pos _) hlow

lemma log_integral_exp_add_const_bm (μ : Measure E) [IsProbabilityMeasure μ]
    (f : BoundedMeasurable E) (m : ℝ) :
    Real.log (∫ y, Real.exp (f y + m) ∂μ) = Real.log (∫ y, Real.exp (f y) ∂μ) + m := by
  have heq : (fun y : E ↦ Real.exp (f y + m)) = fun y : E ↦ Real.exp (f y) * Real.exp m := by
    ext y; exact Real.exp_add (f y) m
  rw [heq, integral_mul_const,
    Real.log_mul (integral_exp_pos_bm μ f).ne' (Real.exp_pos m).ne', Real.log_exp]

private noncomputable def tiltedProbBM (μ : Measure E) (f : BoundedMeasurable E) : Measure E :=
  ENNReal.ofReal (∫ z, Real.exp (f z) ∂μ)⁻¹ •
    μ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (f y)))

private lemma isProbabilityMeasure_tiltedProbBM (μ : Measure E) [IsProbabilityMeasure μ]
    (f : BoundedMeasurable E) : IsProbabilityMeasure (tiltedProbBM μ f) := by
  have hpos := integral_exp_pos_bm μ f
  refine ⟨?_⟩
  unfold tiltedProbBM
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_bm μ f)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

private lemma integral_tiltedProbBM (μ : Measure E) [IsProbabilityMeasure μ]
    (f g : BoundedMeasurable E) :
    ∫ y, g y ∂tiltedProbBM μ f =
      (∫ z, Real.exp (f z) ∂μ)⁻¹ * ∫ y, Real.exp (f y) * g y ∂μ := by
  have hpos := integral_exp_pos_bm μ f
  unfold tiltedProbBM
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul]
  change ((∫ y, Real.exp (f y) ∂μ)⁻¹ *
      ∫ x, g x ∂μ.withDensity (ENNReal.ofReal ∘ Real.exp ∘ f.toFun)) =
    (∫ z, Real.exp (f z) ∂μ)⁻¹ * ∫ y, Real.exp (f y) * g y ∂μ
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp f.measurable_toFun))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private lemma tiltedProbBM_apply_ge_of_bounds (μ : Measure E) [IsProbabilityMeasure μ]
    (f : BoundedMeasurable E) {M : ℝ} (hlow : ∀ y, 0 ≤ f y) (hhigh : ∀ y, f y ≤ M)
    {D : Set E} (hD : MeasurableSet D) :
    Real.exp (-M) * (μ D).toReal ≤ (tiltedProbBM μ f D).toReal := by
  have hpos := integral_exp_pos_bm μ f
  have hint := integrable_exp_bm μ f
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
  unfold tiltedProbBM
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hD,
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

/-- Differential mean-value contraction for $\ln\int e^f\,d\mu_1 - \ln\int e^f\,d\mu_2$ on
`BoundedMeasurable E`. -/
lemma log_integral_exp_sub_le_bm [Nonempty E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Δ M : ℝ} (hM : 0 < M)
    (hmeas : ∀ {D : Set E}, MeasurableSet D → (μ₁ D).toReal - (μ₂ D).toReal ≤ Δ)
    (f₁ f₂ : BoundedMeasurable E) (hsp₁ : rawSpan f₁ ≤ M) (hsp₂ : rawSpan f₂ ≤ M) :
    (Real.log (∫ y, Real.exp (f₁ y) ∂μ₁) - Real.log (∫ y, Real.exp (f₂ y) ∂μ₁)) -
      (Real.log (∫ y, Real.exp (f₁ y) ∂μ₂) - Real.log (∫ y, Real.exp (f₂ y) ∂μ₂)) ≤
      riskBellmanRadius Δ M * rawSpan (f₁ - f₂) := by
  let m₁ : ℝ := ⨅ y, f₁ y
  let m₂ : ℝ := ⨅ y, f₂ y
  let g₁ : BoundedMeasurable E :=
    { toFun := fun y ↦ f₁ y - m₁
      measurable_toFun := f₁.measurable_toFun.sub measurable_const
      bdd_range := ⟨f₁.supNorm + |m₁|, fun y ↦
        (abs_sub _ _).trans (add_le_add (f₁.abs_coe_le_supNorm y) le_rfl)⟩ }
  let g₂ : BoundedMeasurable E :=
    { toFun := fun y ↦ f₂ y - m₂
      measurable_toFun := f₂.measurable_toFun.sub measurable_const
      bdd_range := ⟨f₂.supNorm + |m₂|, fun y ↦
        (abs_sub _ _).trans (add_le_add (f₂.abs_coe_le_supNorm y) le_rfl)⟩ }
  have hg₁_low : ∀ y, 0 ≤ g₁ y := fun y ↦ sub_nonneg.mpr (ciInf_le f₁.bddBelow_range y)
  have hg₂_low : ∀ y, 0 ≤ g₂ y := fun y ↦ sub_nonneg.mpr (ciInf_le f₂.bddBelow_range y)
  have hg₁_high : ∀ y, g₁ y ≤ M := fun y ↦
    (sub_le_sub_right (le_ciSup f₁.bddAbove_range y) _).trans hsp₁
  have hg₂_high : ∀ y, g₂ y ≤ M := fun y ↦
    (sub_le_sub_right (le_ciSup f₂.bddAbove_range y) _).trans hsp₂
  have hshift₁ : (f₁ : E → ℝ) = fun y ↦ g₁ y + m₁ := by ext y; dsimp only [g₁]; ring
  have hshift₂ : (f₂ : E → ℝ) = fun y ↦ g₂ y + m₂ := by ext y; dsimp only [g₂]; ring
  have hspan_g : rawSpan (g₁ - g₂) = rawSpan (f₁ - f₂) := by
    have heq : ((g₁ - g₂ : BoundedMeasurable E) : E → ℝ) = fun y ↦ (f₁ - f₂) y - (m₁ - m₂) := by
      ext y; simp [g₁, g₂]; ring
    rw [heq]
    exact rawSpan_sub_const_right (f₁ - f₂).bddAbove_range (f₁ - f₂).bddBelow_range (m₁ - m₂)
  rw [← hspan_g, hshift₁, hshift₂, log_integral_exp_add_const_bm μ₁ g₁ m₁,
    log_integral_exp_add_const_bm μ₁ g₂ m₂, log_integral_exp_add_const_bm μ₂ g₁ m₁,
    log_integral_exp_add_const_bm μ₂ g₂ m₂]
  have hcancel :
      ((Real.log (∫ y, Real.exp (g₁ y) ∂μ₁) + m₁) - (Real.log (∫ y, Real.exp (g₂ y) ∂μ₁) + m₂)) -
      ((Real.log (∫ y, Real.exp (g₁ y) ∂μ₂) + m₁) - (Real.log (∫ y, Real.exp (g₂ y) ∂μ₂) + m₂)) =
      (Real.log (∫ y, Real.exp (g₁ y) ∂μ₁) - Real.log (∫ y, Real.exp (g₁ y) ∂μ₂)) -
      (Real.log (∫ y, Real.exp (g₂ y) ∂μ₁) - Real.log (∫ y, Real.exp (g₂ y) ∂μ₂)) := by ring
  rw [hcancel]
  let h_t : ℝ → BoundedMeasurable E := fun t ↦ g₂ + t • (g₁ - g₂)
  let φ_log : Measure E → ℝ → ℝ := fun μ t ↦ Real.log (∫ y, Real.exp (h_t t y) ∂μ)
  have hderiv_log : ∀ (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ),
      HasDerivAt (φ_log μ) (∫ y, (g₁ - g₂) y ∂tiltedProbBM μ (h_t t)) t := by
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
          (Real.continuous_exp.measurable.comp (h_t t).measurable_toFun).aestronglyMeasurable)
        (Integrable.of_bound
          (Real.continuous_exp.measurable.comp (h_t t₀).measurable_toFun).aestronglyMeasurable
          (Real.exp (h_t t₀).supNorm) (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((h_t t₀).abs_coe_le_supNorm y))))
        ((Real.continuous_exp.measurable.comp (h_t t₀).measurable_toFun).mul
          (g₁ - g₂).measurable_toFun).aestronglyMeasurable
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
    rw [integral_tiltedProbBM μ (h_t t₀) (g₁ - g₂), mul_comm]
    exact hderiv_Z.log (integral_exp_pos_bm μ (h_t t₀)).ne'
  let ψ : ℝ → ℝ := fun t ↦ φ_log μ₁ t - φ_log μ₂ t
  have hψ_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ
        ((∫ y, (g₁ - g₂) y ∂tiltedProbBM μ₁ (h_t t)) -
          (∫ y, (g₁ - g₂) y ∂tiltedProbBM μ₂ (h_t t)))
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
  have : IsProbabilityMeasure (tiltedProbBM μ₁ (h_t ξ)) :=
    isProbabilityMeasure_tiltedProbBM μ₁ (h_t ξ)
  have : IsProbabilityMeasure (tiltedProbBM μ₂ (h_t ξ)) :=
    isProbabilityMeasure_tiltedProbBM μ₂ (h_t ξ)
  have htilt_sub : ∀ {D : Set E}, MeasurableSet D →
      (tiltedProbBM μ₁ (h_t ξ) D).toReal - (tiltedProbBM μ₂ (h_t ξ) D).toReal ≤
        riskBellmanRadius Δ M := by
    intro D hD
    have h1 := tiltedProbBM_apply_ge_of_bounds μ₁ (h_t ξ) hξ_low hξ_high hD.compl
    have h2 := tiltedProbBM_apply_ge_of_bounds μ₂ (h_t ξ) hξ_low hξ_high hD
    have hprob1 : (tiltedProbBM μ₁ (h_t ξ) D).toReal +
        (tiltedProbBM μ₁ (h_t ξ) Dᶜ).toReal = 1 := by
      have hc := congrArg ENNReal.toReal
        (prob_compl_eq_one_sub (μ := tiltedProbBM μ₁ (h_t ξ)) hD)
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
      linarith
    have hprob2 : (μ₁ D).toReal + (μ₁ Dᶜ).toReal = 1 := by
      have hc := congrArg ENNReal.toReal (prob_compl_eq_one_sub (μ := μ₁) hD)
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
      linarith
    have hD_le := hmeas hD
    rw [riskBellmanRadius_def]
    have hexp0 : 0 ≤ Real.exp (-M) := (Real.exp_pos _).le
    nlinarith
  have hslope_le := integral_sub_integral_le_dobrushin_mul_rawSpan htilt_sub
    (g₁ - g₂).measurable_toFun (g₁ - g₂).bddAbove_range (g₁ - g₂).bddBelow_range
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

end BoundedMeasurableExp

section ActionUniformB1

variable {E U : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace U]

/-- Action-uniform moment-generating-function ratio bound with constant $K \ge 1$ across pairs
$(x, a)$ and $(x', a')$:
$$\sup_{w \in C_b(E)} \sup_{x, x' \in E} \sup_{a, a' \in U}
  \frac{\int_E e^{w(y)}\,\mathbb{P}^a(x, dy)}{\int_E e^{w(y)}\,\mathbb{P}^{a'}(x', dy)} \le K.$$ -/
structure SatisfiesB1Uniform (P : Kernel (E × U) E) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  ratio_le : ∀ (w : E →ᵇ ℝ) (x x' : E) (a a' : U),
    (∫ y, Real.exp (w y) ∂P (x, a)) / (∫ y, Real.exp (w y) ∂P (x', a')) ≤ K

omit [PolishSpace E] [BorelSpace E] in
lemma SatisfiesB1Uniform.satisfiesB1 {P : Kernel (E × U) E} {K : ℝ}
    (h : SatisfiesB1Uniform P K) : SatisfiesB1 P K where
  one_le := h.one_le
  ratio_le w x x' a := h.ratio_le w x x' a a

/-- Uniform measure dominance $\mathbb{P}^a(x, B) \le K\,\mathbb{P}^{a'}(x', B)$ on a Polish
Borel state space under `SatisfiesB1Uniform`. -/
lemma measure_le_of_satisfiesB1Uniform {P : Kernel (E × U) E} [IsMarkovKernel P] {K : ℝ}
    (hB1 : SatisfiesB1Uniform P K) (x x' : E) (a a' : U) {B : Set E} (hB : MeasurableSet B) :
    (P (x, a) B).toReal ≤ K * (P (x', a') B).toReal := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hB1.one_le
  have hcomp_le : ∀ C : Set E, IsCompact C → (P (x, a) C).toReal ≤ K * (P (x', a') C).toReal := by
    intro C hC
    by_cases hC_ne : C.Nonempty
    · have hmeasC : MeasurableSet C := hC.isClosed.measurableSet
      have hstep_n : ∀ n : ℕ,
          Real.exp n * (P (x, a) C).toReal + (P (x, a) Cᶜ).toReal ≤
            K * (Real.exp n * (P (x', a') C).toReal + (P (x', a') Cᶜ).toReal) := by
        intro n
        let g : ℕ → E →ᵇ ℝ := fun m ↦
          { toFun := fun y ↦ (n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y C)
            continuous_toFun := continuous_const.mul
              (continuous_const.max (continuous_const.sub
                (continuous_const.mul (Metric.continuous_infDist_pt C))))
            map_bounded' := ⟨2 * (n : ℝ), fun y₁ y₂ ↦ by
              have hb : ∀ y : E,
                  |(n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y C)| ≤ (n : ℝ) := by
                intro y
                rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_max_left _ _))]
                refine mul_le_of_le_one_right (Nat.cast_nonneg n) (max_le zero_le_one ?_)
                have : 0 ≤ ((m : ℝ) + 1) * Metric.infDist y C :=
                  mul_nonneg (by positivity) Metric.infDist_nonneg
                linarith
              rw [Real.dist_eq]
              linarith [abs_sub ((n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y₁ C))
                ((n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y₂ C)), hb y₁, hb y₂]⟩ }
        have hratio_m : ∀ m : ℕ,
            ∫ y, Real.exp (g m y) ∂P (x, a) ≤ K * ∫ y, Real.exp (g m y) ∂P (x', a') := fun m ↦
          (div_le_iff₀ (integral_exp_pos (P (x', a')) (g m))).mp (hB1.ratio_le (g m) x x' a a')
        have hlim : ∀ μ : Measure E, IsProbabilityMeasure μ →
            Tendsto (fun m ↦ ∫ y, Real.exp (g m y) ∂μ) atTop
              (𝓝 (Real.exp n * (μ C).toReal + (μ Cᶜ).toReal)) := by
          intro μ _
          have heq_lim : Real.exp n * (μ C).toReal + (μ Cᶜ).toReal =
              ∫ y, C.indicator (fun _ ↦ Real.exp n) y + Cᶜ.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
            rw [integral_add ((integrable_const _).indicator hmeasC)
              ((integrable_const _).indicator hmeasC.compl),
              integral_indicator_const _ hmeasC, integral_indicator_const _ hmeasC.compl,
              smul_eq_mul, smul_eq_mul, Measure.real, Measure.real]
            ring
          rw [heq_lim]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp n)
            (fun m ↦ ((Real.continuous_exp.comp (g m).continuous).measurable.aestronglyMeasurable))
            (integrable_const _)
            (fun m ↦ ae_of_all _ fun y ↦ ?_)
            (ae_of_all _ fun y ↦ ?_)
          · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ?_
            dsimp only [g, BoundedContinuousFunction.coe_mk]
            refine mul_le_of_le_one_right (Nat.cast_nonneg n) (max_le zero_le_one ?_)
            have : 0 ≤ ((m : ℝ) + 1) * Metric.infDist y C :=
              mul_nonneg (by positivity) Metric.infDist_nonneg
            linarith
          · by_cases hyC : y ∈ C
            · have hinf : Metric.infDist y C = 0 := Metric.infDist_zero_of_mem hyC
              have hconst : (fun m : ℕ ↦ Real.exp (g m y)) = fun _ ↦ Real.exp n := by
                ext m; simp [g, hinf]
              rw [hconst, Set.indicator_of_mem hyC,
                Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyC), add_zero]
              exact tendsto_const_nhds
            · have hpos_d : 0 < Metric.infDist y C := by
                obtain ⟨z, hzC, hz_eq⟩ := hC.exists_infDist_eq_dist hC_ne y
                rw [hz_eq, dist_pos]
                exact (ne_of_mem_of_not_mem hzC hyC).symm
              have hev_zero : ∀ᶠ m : ℕ in atTop, Real.exp (g m y) = 1 := by
                obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist y C)
                refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
                have hm_gt : 1 / Metric.infDist y C < (m : ℝ) + 1 := by
                  have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
                  linarith
                have hprod : 1 ≤ ((m : ℝ) + 1) * Metric.infDist y C := by
                  have := (div_lt_iff₀ hpos_d).mp hm_gt
                  linarith
                have hmax : max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y C) = 0 :=
                  max_eq_left (by linarith)
                simp [g, hmax]
              rw [Set.indicator_of_notMem hyC, Set.indicator_of_mem (Set.mem_compl hyC), zero_add]
              exact tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
        exact le_of_tendsto_of_tendsto (hlim (P (x, a)) inferInstance)
          ((hlim (P (x', a')) inferInstance).const_mul K)
          (eventually_atTop.mpr ⟨0, fun m _ ↦ hratio_m m⟩)
      have hdiv_n : ∀ n : ℕ,
          (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal ≤
            K * ((P (x', a') C).toReal + Real.exp (-n) * (P (x', a') Cᶜ).toReal) := by
        intro n
        have h1 := mul_le_mul_of_nonneg_left (hstep_n n) (Real.exp_pos (-n)).le
        have hexp_cancel : Real.exp (-n) * Real.exp n = 1 := by
          rw [← Real.exp_add]; simp
        have hL :
            Real.exp (-n) * (Real.exp n * (P (x, a) C).toReal + (P (x, a) Cᶜ).toReal) =
              (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal := by
          calc
            Real.exp (-n) * (Real.exp n * (P (x, a) C).toReal + (P (x, a) Cᶜ).toReal)
              = (Real.exp (-n) * Real.exp n) * (P (x, a) C).toReal +
                  Real.exp (-n) * (P (x, a) Cᶜ).toReal := by ring
            _ = (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal := by
              rw [hexp_cancel, one_mul]
        have hR :
            Real.exp (-n) * (K * (Real.exp n * (P (x', a') C).toReal + (P (x', a') Cᶜ).toReal)) =
              K * ((P (x', a') C).toReal + Real.exp (-n) * (P (x', a') Cᶜ).toReal) := by
          calc
            Real.exp (-n) * (K * (Real.exp n * (P (x', a') C).toReal + (P (x', a') Cᶜ).toReal))
              = K * ((Real.exp (-n) * Real.exp n) * (P (x', a') C).toReal +
                  Real.exp (-n) * (P (x', a') Cᶜ).toReal) := by ring
            _ = K * ((P (x', a') C).toReal + Real.exp (-n) * (P (x', a') Cᶜ).toReal) := by
              rw [hexp_cancel, one_mul]
        rwa [hL, hR] at h1
      have hneg_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hL_lim : Tendsto
          (fun n : ℕ ↦ (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal)
          atTop (𝓝 (P (x, a) C).toReal) := by
        simpa using tendsto_const_nhds.add (hneg_tendsto.mul_const _)
      have hR_lim : Tendsto
          (fun n : ℕ ↦ K * ((P (x', a') C).toReal + Real.exp (-n) * (P (x', a') Cᶜ).toReal))
          atTop (𝓝 (K * (P (x', a') C).toReal)) := by
        simpa using (tendsto_const_nhds.add (hneg_tendsto.mul_const _)).const_mul K
      exact le_of_tendsto_of_tendsto hL_lim hR_lim
        (eventually_atTop.mpr ⟨0, fun n _ ↦ hdiv_n n⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      simp [hC_ne]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨C, hCB, hC_comp, hC_lt⟩ := hB.exists_isCompact_lt_add (measure_ne_top (P (x, a)) B) hε0
  have hmeasC : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hBC_sub : (P (x, a) B).toReal ≤ (P (x, a) C).toReal + ε := by
    have hdiff_eq : P (x, a) B = P (x, a) (B \ C) + P (x, a) C := by
      have h1 : P (x, a) (B \ C) + P (x, a) (B ∩ C) = P (x, a) B :=
        measure_sdiff_add_inter B hmeasC
      rw [Set.inter_eq_right.mpr hCB] at h1
      exact h1.symm
    have hlt' := hC_lt
    rw [hdiff_eq, add_comm (P (x, a) (B \ C)) (P (x, a) C)] at hlt'
    have hrem_lt : P (x, a) (B \ C) < ENNReal.ofReal ε :=
      (ENNReal.add_lt_add_iff_left (measure_ne_top _ _)).mp hlt'
    have hrem_le : (P (x, a) (B \ C)).toReal ≤ ε :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrem_lt.le).trans_eq (ENNReal.toReal_ofReal hε.le)
    rw [hdiff_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
  have hC_right : (P (x', a') C).toReal ≤ (P (x', a') B).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hCB)
  calc
    (P (x, a) B).toReal ≤ (P (x, a) C).toReal + ε := hBC_sub
    _ ≤ K * (P (x', a') C).toReal + ε := add_le_add_left (hcomp_le C hC_comp) ε
    _ ≤ K * (P (x', a') B).toReal + ε :=
      add_le_add_left (mul_le_mul_of_nonneg_left hC_right hK0.le) ε

end ActionUniformB1

end Papers.arxiv_2306_14224
