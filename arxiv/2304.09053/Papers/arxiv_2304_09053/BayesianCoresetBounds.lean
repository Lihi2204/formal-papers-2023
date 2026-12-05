module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Wynne, "Bayes Hilbert Spaces for
   Posterior Approximation", arXiv:2304.09053, https://arxiv.org/abs/2304.09053. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09053.PosteriorBounds

/-!
# Bayesian Coreset CLR Bounds (`cor:bounds`), Counterexamples, and Repair

Formalization of Section 4 (`Bayesian_Coresets.tex:31–41`, Lemma `cor:bounds`) of George Wynne's
*"Bayes Hilbert Spaces for Posterior Approximation"* (`arXiv:2304.09053`), including explicit
genuine-carrier `Bool` counterexamples to the literal lemma statement, the sharp repaired CLR
upper bound, and its combination with `posterior_bounds` (`thm:bounds`). All results are proved
under standard Lean axioms.

## Main declarations

* `DiscreteBool.instMetricSpaceBool`, `boolUniformMeasure`: discrete metric space on `Bool`
  (`MeasurableSpace Bool = ⊤`, `dist b₁ b₂ = if b₁ = b₂ then 0 else 1`) and uniform probability
  measure with finite second moment.
* `counterexample_cor_bounds_mixed_signs`: failure of literal `cor:bounds` when individual
  log-likelihoods have mixed signs (`N = 2`, `l₁ = (e⁻¹, e¹)`, `l₂ = (e¹, e⁻¹)`, `w = ![1, 0]`).
* `counterexample_cor_bounds_positive_C`: failure of literal `cor:bounds` when `C > 0` and `W > 1`
  (`N = 1`, `l₁ ≡ e¹`, `w = ![2]`, `C = 1`, `B_paper = -1`).
* `counterexample_cor_bounds_nonprior_base`: failure of literal `cor:bounds` when `μ ≠ π₀`
  (`N = 1`, `l₁ ≡ 1`, `π₀ = (1/4) • dirac false + (3/4) • dirac true`).
* `cor_bounds_repaired`, `cor_bounds_repaired_self_zero`: sharp upper bounds on the CLR transforms
  of both `postBHS` and `coresetBHS`.
* `coreset_posterior_bounds`, `coreset_posterior_bounds_self_zero`: combined Hellinger, KL
  divergence, and `1`-Wasserstein bounds between normalized `bayesPosteriorBM` and
  `coresetPosteriorBM` via `posterior_bounds` (`thm:bounds`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09053

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators

/-! ### 1. Discrete `Bool` Model and Counterexamples to Literal `cor:bounds` -/

namespace DiscreteBool

/-- Discrete `{0, 1}` metric space on `Bool`, sharing `instUniformSpaceBool` and
`instTopologicalSpaceBool` so `CompleteSpace Bool`, `SeparableSpace Bool`, and
`BorelSpace Bool` hold directly. -/
scoped instance instMetricSpaceBool : MetricSpace Bool :=
  let raw : MetricSpace Bool :=
    MetricSpace.ofDistTopology (fun b₁ b₂ ↦ if b₁ = b₂ then 0 else 1)
      (fun b ↦ by simp)
      (fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> simp)
      (fun b₁ b₂ b₃ ↦ by cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num)
      (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        by_cases h : x = y
        · subst h; exact hx
        · simp [h] at hy; norm_num at hy⟩, fun _ ↦ isOpen_discrete s⟩)
      (fun b₁ b₂ h ↦ by by_contra hne; simp [hne] at h)
  @MetricSpace.replaceUniformity Bool instUniformSpaceBool raw (by
    rw [DiscreteUniformity.eq_bot (X := Bool),
      @PseudoMetricSpace.uniformity_dist Bool raw.toPseudoMetricSpace]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun ε ↦ le_iInf fun hε ↦ Filter.principal_mono.mpr ?_
      rintro ⟨x, y⟩ hxy
      change x = y at hxy
      subst hxy
      change (if x = x then (0 : ℝ) else 1) < ε
      simpa using hε
    · refine (iInf₂_le (1 / 2 : ℝ) (by norm_num)).trans (Filter.principal_mono.mpr ?_)
      rintro ⟨x, y⟩ hxy
      change x = y
      by_contra hne
      have hlt : @dist Bool raw.toDist x y < 1 / 2 := hxy
      change (if x = y then (0 : ℝ) else 1) < 1 / 2 at hlt
      simp [hne] at hlt
      norm_num at hlt)

/-- Distance formula for `DiscreteBool.instMetricSpaceBool`:
`dist b₁ b₂ = if b₁ = b₂ then 0 else 1`. -/
@[simp]
theorem dist_eq (b₁ b₂ : Bool) : dist b₁ b₂ = if b₁ = b₂ then 0 else 1 := rfl

end DiscreteBool

section BoolCounterexamples

open scoped DiscreteBool

/-- Uniform probability measure on `Bool`:
`μ = (1 / 2) • Measure.dirac false + (1 / 2) • Measure.dirac true`. -/
def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private lemma boolUniformMeasure_def_aux :
    boolUniformMeasure = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := rfl

/-- Definitional formula for `boolUniformMeasure`. -/
theorem boolUniformMeasure_def :
    boolUniformMeasure = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) :=
  boolUniformMeasure_def_aux

/-- `boolUniformMeasure` assigns mass `1 / 2` to `{true}`. -/
@[simp]
theorem boolUniformMeasure_singleton_true :
    boolUniformMeasure {true} = (1 / 2 : ℝ≥0∞) := by
  simp [boolUniformMeasure_def]

/-- `boolUniformMeasure` assigns mass `1 / 2` to `{false}`. -/
@[simp]
theorem boolUniformMeasure_singleton_false :
    boolUniformMeasure {false} = (1 / 2 : ℝ≥0∞) := by
  simp [boolUniformMeasure_def]

/-- `boolUniformMeasure` is a probability measure. -/
theorem boolUniformMeasure_isProbability : IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  rw [boolUniformMeasure_def, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `boolUniformMeasure` has finite second moment relative to the discrete `{0, 1}` metric. -/
theorem boolUniformMeasure_hasFiniteMoment_two :
    TauCeti.HasFiniteMoment 2 boolUniformMeasure := by
  have : IsProbabilityMeasure boolUniformMeasure := boolUniformMeasure_isProbability
  refine TauCeti.hasFiniteMoment_def.mpr ⟨false, (memLp_dist_iff_memLp_edist).mp ?_⟩
  refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b ↦ ?_)
  rw [Real.norm_of_nonneg dist_nonneg, DiscreteBool.dist_eq]
  split_ifs <;> norm_num

private lemma bool_ae_iff_forall {μ : Measure Bool} (hμ : ∀ b : Bool, μ {b} ≠ 0)
    {P : Bool → Prop} : (∀ᵐ b ∂μ, P b) ↔ ∀ b : Bool, P b := by
  constructor
  · intro hae b
    by_contra hb
    exact hμ b (measure_mono_null (Set.singleton_subset_iff.mpr hb) (ae_iff.mp hae))
  · exact Filter.Eventually.of_forall

private lemma boolUniform_pos : ∀ b : Bool, boolUniformMeasure {b} ≠ 0 := by
  intro b
  cases b <;> simp

private lemma boolUniform_integral_eq (f : Bool → ℝ) :
    ∫ b, f b ∂boolUniformMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsProbabilityMeasure boolUniformMeasure := boolUniformMeasure_isProbability
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.real, boolUniformMeasure_singleton_true,
    boolUniformMeasure_singleton_false]
  simp

private lemma bool_memLp_of_discrete (μ : Measure Bool) [IsFiniteMeasure μ] (f : Bool → ℝ) :
    MemLp f 2 μ := by
  refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable
    (max |f true| |f false|) (Filter.Eventually.of_forall fun b ↦ ?_)
  cases b <;> simp [Real.norm_eq_abs]

private lemma bool_integrable_of_discrete (μ : Measure Bool) [IsFiniteMeasure μ] (f : Bool → ℝ) :
    Integrable f μ :=
  (bool_memLp_of_discrete μ f).integrable one_le_two

/-- **Failure Mode 1 of literal `cor:bounds` (`Bayesian_Coresets.tex:31–41`)**:
Even with `π₀ = BayesMeasure.self μ`, `C = 0`, `logLikelihood ≤ 0`, and `W = 1`, mixed signs
among individual datum log-likelihoods (`l₁ = (e⁻¹, e¹)`, `l₂ = (e¹, e⁻¹)`, `w = ![1, 0]`) give
`B_paper = 0`, while on `{true}` (of `μ`-measure `1 / 2`) the coreset CLR equals `1 > 0`. -/
theorem counterexample_cor_bounds_mixed_signs :
    let μ := boolUniformMeasure
    let l : Bool → Fin 2 → ℝ := fun θ i ↦
      if i = 0 then (if θ then Real.exp 1 else Real.exp (-1))
      else (if θ then Real.exp (-1) else Real.exp 1)
    let x : Fin 2 → Fin 2 := id
    let w : Fin 2 → ℝ := ![1, 0]
    let W : ℝ := 1
    let C : ℝ := 0
    ∃ (_ : IsProbabilityMeasure μ) (instM : MetricSpace Bool)
      (_ : @CompleteSpace Bool instM.toUniformSpace)
      (_ : @TopologicalSpace.SeparableSpace Bool instM.toUniformSpace.toTopologicalSpace)
      (_ : @BorelSpace Bool instM.toUniformSpace.toTopologicalSpace Bool.instMeasurableSpace)
      (hlm : ∀ n : Fin 2, AEMeasurable (fun θ ↦ l θ (x n)) μ)
      (hlpos : ∀ n : Fin 2, ∀ᵐ θ ∂μ, 0 < l θ (x n))
      (hlL2 : ∀ n : Fin 2, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
      (hLint : Integrable (fullLikelihood l x) (BayesMeasure.self μ).toMeasure)
      (hwLint : Integrable (coresetLikelihood l w x) (BayesMeasure.self μ).toMeasure),
      let π₀BHS : BayesHilbertSpace μ :=
        ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩
      (Bool.instMeasurableSpace : MeasurableSpace Bool) = ⊤ ∧
      @TauCeti.HasFiniteMoment Bool Bool.instMeasurableSpace instM.toEDist 2 μ ∧
      (∀ b₁ b₂ : Bool, @dist Bool instM.toDist b₁ b₂ = if b₁ = b₂ then 0 else 1) ∧
      (∀ n : Fin 2, 0 ≤ w n ∧ w n ≤ W) ∧
      (∀ θ : Bool, logLikelihood l x θ ≤ C) ∧
      μ {true} = (1 / 2 : ℝ≥0∞) ∧
      (Quotient.mk (bayesSetoid μ) (bayesPosteriorBM (BayesMeasure.self μ) hlm hlpos hLint) :
        BayesLinearSpace μ) = (postBHS π₀BHS l x hlm hlpos hlL2).toLinear ∧
      (Quotient.mk (bayesSetoid μ)
          (coresetPosteriorBM (BayesMeasure.self μ) w x hlm hlpos hwLint) :
        BayesLinearSpace μ) = (coresetBHS π₀BHS l w x hlm hlpos hlL2).toLinear ∧
      (-max 1 W * ⨍ θ, logLikelihood l x θ ∂μ + C = 0) ∧
      (∀ θ : Bool, θ = true →
        ((clrEquiv μ (coresetBHS π₀BHS l w x hlm hlpos hlL2) : meanZeroLp ℝ μ) :
          Lp ℝ 2 μ) θ = 1) ∧
      ¬ (∀ᵐ θ ∂μ,
        ((clrEquiv μ (coresetBHS π₀BHS l w x hlm hlpos hlL2) : meanZeroLp ℝ μ) :
          Lp ℝ 2 μ) θ ≤ -max 1 W * ⨍ t, logLikelihood l x t ∂μ + C) := by
  intro μ l x w W C
  have hμ_prob : IsProbabilityMeasure μ := boolUniformMeasure_isProbability
  have hlm : ∀ n : Fin 2, AEMeasurable (fun θ ↦ l θ (x n)) μ :=
    fun _ ↦ (Measurable.of_discrete).aemeasurable
  have hlpos : ∀ n : Fin 2, ∀ᵐ θ ∂μ, 0 < l θ (x n) := fun n ↦
    Filter.Eventually.of_forall fun θ ↦ by
      fin_cases n <;> cases θ <;> simp [l, x, Real.exp_pos]
  have hlL2 : ∀ n : Fin 2, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ :=
    fun n ↦ bool_memLp_of_discrete μ _
  have hLint : Integrable (fullLikelihood l x) (BayesMeasure.self μ).toMeasure :=
    bool_integrable_of_discrete μ _
  have hwLint : Integrable (coresetLikelihood l w x) (BayesMeasure.self μ).toMeasure :=
    bool_integrable_of_discrete μ _
  have hlog0 : ∀ θ : Bool, logLikelihood l x θ = 0 := fun θ ↦ by
    cases θ <;> simp [logLikelihood_def, l, x, Fin.sum_univ_two]
  have havg0 : ⨍ t, logLikelihood l x t ∂μ = 0 := by simp [hlog0]
  have h0 : (0 : BayesHilbertSpace μ) =
      ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩ :=
    BayesHilbertSpace.ext BayesLinearSpace.zero_def
  have hae := clrEquiv_coresetBHS_self_ae l w x hlm hlpos hlL2
  rw [h0] at hae
  have hcor : ∀ θ : Bool, coresetLogLikelihood l w x θ = if θ then 1 else -1 := fun θ ↦ by
    cases θ <;> simp [coresetLogLikelihood_def, l, x, w, Fin.sum_univ_two]
  have havg_cor : ⨍ t, coresetLogLikelihood l w x t ∂μ = 0 := by
    rw [average_eq_integral]
    change ∫ t, coresetLogLikelihood l w x t ∂boolUniformMeasure = 0
    rw [boolUniform_integral_eq]
    simp [hcor]
  refine ⟨hμ_prob, DiscreteBool.instMetricSpaceBool, inferInstance, inferInstance, inferInstance,
    hlm, hlpos, hlL2, hLint, hwLint, rfl, boolUniformMeasure_hasFiniteMoment_two,
    DiscreteBool.dist_eq, ?_, ?_, boolUniformMeasure_singleton_true, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; fin_cases n <;> norm_num [w, W]
  · intro θ; rw [hlog0 θ]
  · exact postBHS_represents_bayesPosterior (BayesMeasure.self μ) (memBayesL2_zero μ)
      hlm hlpos hlL2 hLint
  · exact coresetBHS_represents_coresetPosterior (BayesMeasure.self μ) (memBayesL2_zero μ)
      w x hlm hlpos hlL2 hwLint
  · simp [havg0, C]
  · have hall := (bool_ae_iff_forall boolUniform_pos).mp hae
    intro θ hθ; subst hθ
    have ht := hall true; dsimp only at ht
    rw [ht, hcor true, havg_cor]; norm_num
  · intro hle
    have hall := (bool_ae_iff_forall boolUniform_pos).mp (hae.and hle)
    have htrue := (hall true).2
    have hpt := (hall true).1; dsimp only at hpt
    rw [hpt, hcor true, havg_cor, havg0] at htrue
    norm_num [C, W] at htrue

/-- **Failure Mode 2 of literal `cor:bounds` (`Bayesian_Coresets.tex:31–41`)**:
When `C = 1 > 0` and `W = 2 > 1` (`N = 1`, `l₁ ≡ e¹`, `w = ![2]`, `π₀ = BayesMeasure.self μ`),
`B_paper = -max 1 2 * 1 + 1 = -1`, yet `clrEquiv μ (postBHS ...) =ᵐ[μ] 0 > -1`. -/
theorem counterexample_cor_bounds_positive_C :
    let μ := boolUniformMeasure
    let l : Bool → Unit → ℝ := fun _ _ ↦ Real.exp 1
    let x : Fin 1 → Unit := fun _ ↦ ()
    let w : Fin 1 → ℝ := ![2]
    let W : ℝ := 2
    let C : ℝ := 1
    ∃ (_ : IsProbabilityMeasure μ) (instM : MetricSpace Bool)
      (_ : @CompleteSpace Bool instM.toUniformSpace)
      (_ : @TopologicalSpace.SeparableSpace Bool instM.toUniformSpace.toTopologicalSpace)
      (_ : @BorelSpace Bool instM.toUniformSpace.toTopologicalSpace Bool.instMeasurableSpace)
      (hlm : ∀ n : Fin 1, AEMeasurable (fun θ ↦ l θ (x n)) μ)
      (hlpos : ∀ n : Fin 1, ∀ᵐ θ ∂μ, 0 < l θ (x n))
      (hlL2 : ∀ n : Fin 1, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
      (hLint : Integrable (fullLikelihood l x) (BayesMeasure.self μ).toMeasure)
      (hwLint : Integrable (coresetLikelihood l w x) (BayesMeasure.self μ).toMeasure),
      let π₀BHS : BayesHilbertSpace μ :=
        ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩
      (Bool.instMeasurableSpace : MeasurableSpace Bool) = ⊤ ∧
      @TauCeti.HasFiniteMoment Bool Bool.instMeasurableSpace instM.toEDist 2 μ ∧
      (∀ b₁ b₂ : Bool, @dist Bool instM.toDist b₁ b₂ = if b₁ = b₂ then 0 else 1) ∧
      (∀ n : Fin 1, 0 ≤ w n ∧ w n ≤ W) ∧
      (∀ θ : Bool, logLikelihood l x θ ≤ C) ∧
      (Quotient.mk (bayesSetoid μ) (bayesPosteriorBM (BayesMeasure.self μ) hlm hlpos hLint) :
        BayesLinearSpace μ) = (postBHS π₀BHS l x hlm hlpos hlL2).toLinear ∧
      (Quotient.mk (bayesSetoid μ)
          (coresetPosteriorBM (BayesMeasure.self μ) w x hlm hlpos hwLint) :
        BayesLinearSpace μ) = (coresetBHS π₀BHS l w x hlm hlpos hlL2).toLinear ∧
      (-max 1 W * ⨍ θ, logLikelihood l x θ ∂μ + C = -1) ∧
      (((clrEquiv μ (postBHS π₀BHS l x hlm hlpos hlL2) : meanZeroLp ℝ μ) :
        Lp ℝ 2 μ) =ᵐ[μ] fun _ ↦ 0) ∧
      ¬ (∀ᵐ θ ∂μ,
        ((clrEquiv μ (postBHS π₀BHS l x hlm hlpos hlL2) : meanZeroLp ℝ μ) :
          Lp ℝ 2 μ) θ ≤ -max 1 W * ⨍ t, logLikelihood l x t ∂μ + C) := by
  intro μ l x w W C
  have hμ_prob : IsProbabilityMeasure μ := boolUniformMeasure_isProbability
  have hlm : ∀ n : Fin 1, AEMeasurable (fun θ ↦ l θ (x n)) μ :=
    fun _ ↦ (Measurable.of_discrete).aemeasurable
  have hlpos : ∀ n : Fin 1, ∀ᵐ θ ∂μ, 0 < l θ (x n) :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Real.exp_pos 1
  have hlL2 : ∀ n : Fin 1, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ :=
    fun _ ↦ bool_memLp_of_discrete μ _
  have hLint : Integrable (fullLikelihood l x) (BayesMeasure.self μ).toMeasure :=
    bool_integrable_of_discrete μ _
  have hwLint : Integrable (coresetLikelihood l w x) (BayesMeasure.self μ).toMeasure :=
    bool_integrable_of_discrete μ _
  have hlog1 : ∀ θ : Bool, logLikelihood l x θ = 1 := fun θ ↦ by simp [logLikelihood_def, l, x]
  have havg1 : ⨍ t, logLikelihood l x t ∂μ = 1 := by simp [hlog1, average_const]
  have h0 : (0 : BayesHilbertSpace μ) =
      ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩ :=
    BayesHilbertSpace.ext BayesLinearSpace.zero_def
  have hae := clrEquiv_postBHS_self_ae l x hlm hlpos hlL2
  rw [h0] at hae
  refine ⟨hμ_prob, DiscreteBool.instMetricSpaceBool, inferInstance, inferInstance, inferInstance,
    hlm, hlpos, hlL2, hLint, hwLint, rfl, boolUniformMeasure_hasFiniteMoment_two,
    DiscreteBool.dist_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; fin_cases n; norm_num [w, W]
  · intro θ; rw [hlog1 θ]
  · exact postBHS_represents_bayesPosterior (BayesMeasure.self μ) (memBayesL2_zero μ)
      hlm hlpos hlL2 hLint
  · exact coresetBHS_represents_coresetPosterior (BayesMeasure.self μ) (memBayesL2_zero μ)
      w x hlm hlpos hlL2 hwLint
  · rw [havg1]; norm_num [W, C]
  · filter_upwards [hae] with θ hθ
    rw [hθ, hlog1 θ, havg1, sub_self]
  · intro hle
    have hall := (bool_ae_iff_forall boolUniform_pos).mp (hae.and hle)
    have htrue := (hall true).2
    have hpt := (hall true).1; dsimp only at hpt
    rw [hpt, hlog1 true, havg1, sub_self] at htrue
    norm_num [W, C] at htrue

/-- **Failure Mode 3 of literal `cor:bounds` (`Bayesian_Coresets.tex:31–41`)**:
When `μ ≠ π₀` (`μ` uniform on `Bool`, `π₀ = (1/4) • dirac false + (3/4) • dirac true`, `N = 1`,
`l₁ ≡ 1`, `w = ![1]`, `W = 1`, `C = 0`), `B_paper = 0`, yet on `{true}` the posterior CLR equals
`(1 / 2) * Real.log 3 > 0`, violating `≤ᵐ[μ] B_paper`. -/
theorem counterexample_cor_bounds_nonprior_base :
    let μ := boolUniformMeasure
    let l : Bool → Unit → ℝ := fun _ _ ↦ 1
    let x : Fin 1 → Unit := fun _ ↦ ()
    let w : Fin 1 → ℝ := ![1]
    let W : ℝ := 1
    let C : ℝ := 0
    ∃ (_ : IsProbabilityMeasure μ) (instM : MetricSpace Bool)
      (_ : @CompleteSpace Bool instM.toUniformSpace)
      (_ : @TopologicalSpace.SeparableSpace Bool instM.toUniformSpace.toTopologicalSpace)
      (_ : @BorelSpace Bool instM.toUniformSpace.toTopologicalSpace Bool.instMeasurableSpace)
      (π₀ : BayesMeasure μ) (_ : IsProbabilityMeasure π₀.toMeasure)
      (hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀))
      (hlm : ∀ n : Fin 1, AEMeasurable (fun θ ↦ l θ (x n)) μ)
      (hlpos : ∀ n : Fin 1, ∀ᵐ θ ∂μ, 0 < l θ (x n))
      (hlL2 : ∀ n : Fin 1, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
      (hLint : Integrable (fullLikelihood l x) π₀.toMeasure)
      (hwLint : Integrable (coresetLikelihood l w x) π₀.toMeasure),
      let π₀BHS : BayesHilbertSpace μ := ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩
      (Bool.instMeasurableSpace : MeasurableSpace Bool) = ⊤ ∧
      @TauCeti.HasFiniteMoment Bool Bool.instMeasurableSpace instM.toEDist 2 μ ∧
      (∀ b₁ b₂ : Bool, @dist Bool instM.toDist b₁ b₂ = if b₁ = b₂ then 0 else 1) ∧
      π₀.toMeasure = (1 / 4 : ℝ≥0∞) • Measure.dirac false +
        (3 / 4 : ℝ≥0∞) • Measure.dirac true ∧
      (∀ n : Fin 1, 0 ≤ w n ∧ w n ≤ W) ∧
      (∀ θ : Bool, logLikelihood l x θ ≤ C) ∧
      (Quotient.mk (bayesSetoid μ) (bayesPosteriorBM π₀ hlm hlpos hLint) :
        BayesLinearSpace μ) = (postBHS π₀BHS l x hlm hlpos hlL2).toLinear ∧
      (Quotient.mk (bayesSetoid μ) (coresetPosteriorBM π₀ w x hlm hlpos hwLint) :
        BayesLinearSpace μ) = (coresetBHS π₀BHS l w x hlm hlpos hlL2).toLinear ∧
      (-max 1 W * ⨍ θ, logLikelihood l x θ ∂μ + C = 0) ∧
      (∀ θ : Bool, θ = true →
        ((clrEquiv μ (postBHS π₀BHS l x hlm hlpos hlL2) : meanZeroLp ℝ μ) :
          Lp ℝ 2 μ) θ = (1 / 2 : ℝ) * Real.log 3) ∧
      (0 : ℝ) < (1 / 2 : ℝ) * Real.log 3 ∧
      ¬ (∀ᵐ θ ∂μ,
        ((clrEquiv μ (postBHS π₀BHS l x hlm hlpos hlL2) : meanZeroLp ℝ μ) :
          Lp ℝ 2 μ) θ ≤ -max 1 W * ⨍ t, logLikelihood l x t ∂μ + C) := by
  intro μ l x w W C
  have hμ_prob : IsProbabilityMeasure μ := boolUniformMeasure_isProbability
  let d₀ : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  have hd₀_meas : AEMeasurable d₀ μ := (Measurable.of_discrete).aemeasurable
  have hd₀_pos : ∀ᵐ b ∂μ, 0 < d₀ b := Filter.Eventually.of_forall fun b ↦ by
    cases b <;> norm_num [d₀]
  have hd₀_L2 : MemLp (fun b ↦ Real.log (d₀ b)) 2 μ := bool_memLp_of_discrete μ _
  let π₀ : BayesMeasure μ := BayesMeasure.ofWithDensityOfReal hd₀_meas hd₀_pos
  have hπ₀_meas :
      π₀.toMeasure = (1 / 4 : ℝ≥0∞) • Measure.dirac false +
        (3 / 4 : ℝ≥0∞) • Measure.dirac true := by
    rw [BayesMeasure.ofWithDensityOfReal_toMeasure, Measure.ext_iff_singleton]
    intro b
    rw [withDensity_apply _ (MeasurableSet.singleton b), lintegral_singleton,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton b),
      Measure.dirac_apply' _ (MeasurableSet.singleton b)]
    cases b
    · dsimp only [μ]
      rw [boolUniformMeasure_singleton_false]
      simp only [d₀, Bool.false_eq_true, ↓reduceIte, Set.indicator_singleton, Pi.one_apply,
        smul_eq_mul]
      norm_num
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal,
        show (2⁻¹ : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num,
        show (4⁻¹ : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul]
      congr 1; norm_num
    · dsimp only [μ]
      rw [boolUniformMeasure_singleton_true]
      simp only [d₀, ↓reduceIte, Set.indicator_singleton, Pi.one_apply, smul_eq_mul]
      norm_num
      rw [show (3 / 2 : ℝ) = ((3 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal,
        show (2⁻¹ : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num,
        show (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul]
      congr 1; norm_num
  have hπ₀_prob : IsProbabilityMeasure π₀.toMeasure := by
    refine ⟨?_⟩
    rw [hπ₀_meas, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one,
      show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num,
      show (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_add,
      ← ENNReal.coe_one]
    congr 1; norm_num
  have hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀) :=
    memBayesL2_of_withDensity_ofReal hd₀_meas hd₀_pos hd₀_L2
  have hlm : ∀ n : Fin 1, AEMeasurable (fun θ ↦ l θ (x n)) μ :=
    fun _ ↦ (Measurable.of_discrete).aemeasurable
  have hlpos : ∀ n : Fin 1, ∀ᵐ θ ∂μ, 0 < l θ (x n) :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_lt_one
  have hlL2 : ∀ n : Fin 1, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ :=
    fun _ ↦ bool_memLp_of_discrete μ _
  have hLint : Integrable (fullLikelihood l x) π₀.toMeasure :=
    bool_integrable_of_discrete π₀.toMeasure _
  have hwLint : Integrable (coresetLikelihood l w x) π₀.toMeasure :=
    bool_integrable_of_discrete π₀.toMeasure _
  have hrn_eq : ∀ b : Bool, (π₀.toMeasure.rnDeriv μ b).toReal = d₀ b := by
    have hae := Measure.rnDeriv_withDensity₀ μ hd₀_meas.ennreal_ofReal
    have hall := (bool_ae_iff_forall boolUniform_pos).mp hae
    intro b
    rw [BayesMeasure.ofWithDensityOfReal_toMeasure, hall b,
      ENNReal.toReal_ofReal (by cases b <;> norm_num [d₀])]
  have hclr_true : clrRaw μ π₀.toMeasure true = (1 / 2 : ℝ) * Real.log 3 := by
    rw [clrRaw_def]
    have hlog_eq : (fun t : Bool ↦ Real.log (π₀.toMeasure.rnDeriv μ t).toReal) =
        fun t ↦ Real.log (d₀ t) := funext fun t ↦ by rw [hrn_eq t]
    dsimp only [μ] at hlog_eq ⊢
    rw [hrn_eq true, hlog_eq, average_eq_integral, boolUniform_integral_eq]
    simp only [d₀, ↓reduceIte, Bool.false_eq_true]
    have hdiv : Real.log (3 / 2) - Real.log (1 / 2) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlog0 : ∀ θ : Bool, logLikelihood l x θ = 0 := fun θ ↦ by simp [logLikelihood_def, l, x]
  have havg0 : ⨍ t, logLikelihood l x t ∂μ = 0 := by simp [hlog0]
  have hpos_log : (0 : ℝ) < (1 / 2 : ℝ) * Real.log 3 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hae := clrEquiv_postBHS_ae π₀ hπ₀L2 l x hlm hlpos hlL2
  refine ⟨hμ_prob, DiscreteBool.instMetricSpaceBool, inferInstance, inferInstance, inferInstance,
    π₀, hπ₀_prob, hπ₀L2, hlm, hlpos, hlL2, hLint, hwLint, rfl,
    boolUniformMeasure_hasFiniteMoment_two, DiscreteBool.dist_eq, hπ₀_meas, ?_, ?_, ?_, ?_, ?_,
    ?_, hpos_log, ?_⟩
  · intro n; fin_cases n; norm_num [w, W]
  · intro θ; rw [hlog0 θ]
  · exact postBHS_represents_bayesPosterior π₀ hπ₀L2 hlm hlpos hlL2 hLint
  · exact coresetBHS_represents_coresetPosterior π₀ hπ₀L2 w x hlm hlpos hlL2 hwLint
  · simp [havg0, C]
  · have hall := (bool_ae_iff_forall boolUniform_pos).mp hae
    intro θ hθ; subst hθ
    have ht := hall true; dsimp only at ht
    rw [ht, hlog0 true, havg0, sub_self, zero_add, hclr_true]
  · intro hle
    have hall := (bool_ae_iff_forall boolUniform_pos).mp (hae.and hle)
    have htrue := (hall true).2
    have hpt := (hall true).1; dsimp only at hpt
    rw [hpt, hlog0 true, havg0, sub_self, zero_add, hclr_true] at htrue
    norm_num [C] at htrue
    linarith

end BoolCounterexamples

/-! ### 2. Sharp Repaired Coreset CLR Bound (`cor:bounds` Repair) -/

section RepairedBounds

private lemma average_log_le_of_ae_le {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] [NeZero μ]
    {f : Θ → ℝ} (hf : MemLp f 2 μ) {c : ℝ} (hfc : ∀ᵐ θ ∂μ, f θ ≤ c) :
    ⨍ t, f t ∂μ ≤ c := by
  have hmono := integral_mono_ae (hf.integrable one_le_two) (integrable_const c) hfc
  rw [integral_const, smul_eq_mul] at hmono
  have hpos : 0 < μ.real Set.univ := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (measure_ne_top μ Set.univ)
  change ∫ t, f t ∂((μ Set.univ)⁻¹ • μ) ≤ c
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real_def]
  calc (μ.real Set.univ)⁻¹ * ∫ t, f t ∂μ
      ≤ (μ.real Set.univ)⁻¹ * (μ.real Set.univ * c) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = c := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Repaired Lemma `cor:bounds` (`Bayesian_Coresets.tex:31–41`)**:
For any finite base measure `μ`, prior `π₀ : BayesMeasure μ` with `clrRaw μ π₀.toMeasure ≤ B₀`
`μ`-a.e., data `{xₙ}ₙ₌₁ᴺ` with per-datum log-likelihood bounds `log l(θ, xₙ) ≤ Cₙ` `μ`-a.e.,
and coreset weights `0 ≤ wₙ ≤ W`, the CLR transforms of both the full posterior `postBHS` and
the coreset posterior `coresetBHS` are bounded `μ`-a.e. by
`B = B₀ + max 1 W * ∑ n, (Cₙ - ⨍ t, log l(t, xₙ) ∂μ)`. -/
theorem cor_bounds_repaired {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesMeasure μ) (hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀))
    {l : Θ → 𝒳 → ℝ} (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    {B₀ : ℝ} (hπ₀B : ∀ᵐ θ ∂μ, clrRaw μ π₀.toMeasure θ ≤ B₀)
    {C : Fin N → ℝ} (hlC : ∀ n : Fin N, ∀ᵐ θ ∂μ, Real.log (l θ (x n)) ≤ C n)
    {W : ℝ} {w : Fin N → ℝ} (hw : ∀ n : Fin N, 0 ≤ w n ∧ w n ≤ W) :
    let B := B₀ + max 1 W * ∑ n : Fin N, (C n - ⨍ t, Real.log (l t (x n)) ∂μ)
    (∀ᵐ θ ∂μ,
      ((clrEquiv μ (postBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l x hlm hlpos hlL2) :
        meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) ∧
    (∀ᵐ θ ∂μ,
      ((clrEquiv μ (coresetBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l w x hlm hlpos hlL2) :
        meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) := by
  intro B
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  have : NeZero μ := ⟨hμ0⟩
  have hd_nn : ∀ n : Fin N, 0 ≤ C n - ⨍ t, Real.log (l t (x n)) ∂μ := fun n ↦
    sub_nonneg.mpr (average_log_le_of_ae_le (hlL2 n) (hlC n))
  have havg_post : ⨍ t, logLikelihood l x t ∂μ = ∑ n : Fin N, ⨍ t, Real.log (l t (x n)) ∂μ := by
    simp only [logLikelihood_def]
    exact average_fun_finsetSum fun n _ ↦ (hlL2 n).integrable one_le_two
  have havg_cor : ⨍ t, coresetLogLikelihood l w x t ∂μ =
      ∑ n : Fin N, w n * ⨍ t, Real.log (l t (x n)) ∂μ := by
    simp only [coresetLogLikelihood_def]
    rw [average_fun_finsetSum fun n _ ↦ ((hlL2 n).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun n _ ↦ average_const_mul μ (w n) _
  constructor
  · filter_upwards [clrEquiv_postBHS_ae π₀ hπ₀L2 l x hlm hlpos hlL2, hπ₀B,
      ae_all_iff.mpr hlC] with θ hclr hπ₀ hCθ
    rw [hclr, havg_post, logLikelihood_def, ← Finset.sum_sub_distrib]
    have hsum_le : ∑ n : Fin N, (Real.log (l θ (x n)) - ⨍ t, Real.log (l t (x n)) ∂μ) ≤
        max 1 W * ∑ n : Fin N, (C n - ⨍ t, Real.log (l t (x n)) ∂μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact (sub_le_sub_right (hCθ n) _).trans (le_mul_of_one_le_left (hd_nn n) (le_max_left 1 W))
    exact (add_le_add hsum_le hπ₀).trans_eq (add_comm _ _)
  · filter_upwards [clrEquiv_coresetBHS_ae π₀ hπ₀L2 l w x hlm hlpos hlL2, hπ₀B,
      ae_all_iff.mpr hlC] with θ hclr hπ₀ hCθ
    rw [hclr, havg_cor, coresetLogLikelihood_def, ← Finset.sum_sub_distrib]
    have hsum_le : ∑ n : Fin N, (w n * Real.log (l θ (x n)) -
          w n * ⨍ t, Real.log (l t (x n)) ∂μ) ≤
        max 1 W * ∑ n : Fin N, (C n - ⨍ t, Real.log (l t (x n)) ∂μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [← mul_sub]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hCθ n) _) (hw n).1).trans
        (mul_le_mul_of_nonneg_right ((hw n).2.trans (le_max_right 1 W)) (hd_nn n))
    exact (add_le_add hsum_le hπ₀).trans_eq (add_comm _ _)

/-- Special case of `cor_bounds_repaired` when `μ = π₀` (`B₀ = 0`) and each datum likelihood
satisfies `l(θ, xₙ) ≤ 1` `μ`-a.e. (`Cₙ = 0`): the shared upper bound simplifies to
`B = -max 1 W * ⨍ t, logLikelihood l x t ∂μ`. -/
theorem cor_bounds_repaired_self_zero {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    {μ : Measure Θ} [IsFiniteMeasure μ]
    {l : Θ → 𝒳 → ℝ} (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    (hl1 : ∀ n : Fin N, ∀ᵐ θ ∂μ, l θ (x n) ≤ 1)
    {W : ℝ} {w : Fin N → ℝ} (hw : ∀ n : Fin N, 0 ≤ w n ∧ w n ≤ W) :
    let B := -max 1 W * ⨍ t, logLikelihood l x t ∂μ
    (∀ᵐ θ ∂μ,
      ((clrEquiv μ (postBHS 0 l x hlm hlpos hlL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) ∧
    (∀ᵐ θ ∂μ,
      ((clrEquiv μ (coresetBHS 0 l w x hlm hlpos hlL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) := by
  intro B
  have hπ₀B : ∀ᵐ θ ∂μ, clrRaw μ (BayesMeasure.self μ).toMeasure θ ≤ 0 := by
    rw [BayesMeasure.self_toMeasure, clrRaw_def]
    have hlog0 : (fun θ ↦ Real.log (μ.rnDeriv μ θ).toReal) =ᵐ[μ] 0 := by
      filter_upwards [Measure.rnDeriv_self μ] with θ hθ
      simp [hθ]
    have havg0 : ⨍ t, Real.log (μ.rnDeriv μ t).toReal ∂μ = 0 := by
      rw [average_congr hlog0, Pi.zero_def, average_zero]
    filter_upwards [hlog0] with θ hθ
    simp [hθ, havg0]
  have hlC : ∀ n : Fin N, ∀ᵐ θ ∂μ, Real.log (l θ (x n)) ≤ 0 := fun n ↦
    ((hlpos n).and (hl1 n)).mono fun _ ⟨hpos, hle⟩ ↦ Real.log_nonpos hpos.le hle
  have hrep := cor_bounds_repaired (BayesMeasure.self μ) (memBayesL2_zero μ)
    x hlm hlpos hlL2 hπ₀B hlC hw
  have h0 : (0 : BayesHilbertSpace μ) =
      ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩ :=
    BayesHilbertSpace.ext BayesLinearSpace.zero_def
  have hB : 0 + max 1 W * ∑ n : Fin N, ((0 : ℝ) - ⨍ t, Real.log (l t (x n)) ∂μ) = B := by
    have havg : ⨍ t, logLikelihood l x t ∂μ = ∑ n : Fin N, ⨍ t, Real.log (l t (x n)) ∂μ := by
      simp only [logLikelihood_def]
      exact average_fun_finsetSum fun n _ ↦ (hlL2 n).integrable one_le_two
    simp only [zero_sub, Finset.sum_neg_distrib, zero_add, mul_neg, havg, neg_mul, B]
  dsimp only at hrep
  rwa [← h0, hB] at hrep

end RepairedBounds

/-! ### 3. Combined Posterior Discrepancy Bounds (`cor:bounds` + `thm:bounds`) -/

section CombinedPosteriorBounds

/-- The normalized full posterior `bayesPosteriorBM` is a probability measure. -/
theorem isProbabilityMeasure_bayesPosteriorBM {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    {μ : Measure Θ} [NeZero μ] (π₀ : BayesMeasure μ)
    {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀.toMeasure) :
    IsProbabilityMeasure (bayesPosteriorBM π₀ hlm hlpos hLint).toMeasure := by
  have : NeZero π₀.toMeasure :=
    ⟨fun h ↦ NeZero.ne μ (Measure.absolutelyContinuous_zero_iff.mp (h ▸ π₀.base_ac))⟩
  rw [bayesPosteriorBM_toMeasure]
  exact isProbabilityMeasure_bayesPosterior (fun n ↦ π₀.ac_base (hlpos n)) hLint

/-- The normalized coreset posterior `coresetPosteriorBM` is a probability measure. -/
theorem isProbabilityMeasure_coresetPosteriorBM {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    {μ : Measure Θ} [NeZero μ] (π₀ : BayesMeasure μ)
    {l : Θ → 𝒳 → ℝ} (w : Fin N → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hwLint : Integrable (coresetLikelihood l w x) π₀.toMeasure) :
    IsProbabilityMeasure (coresetPosteriorBM π₀ w x hlm hlpos hwLint).toMeasure := by
  have : NeZero π₀.toMeasure :=
    ⟨fun h ↦ NeZero.ne μ (Measure.absolutelyContinuous_zero_iff.mp (h ▸ π₀.base_ac))⟩
  rw [coresetPosteriorBM_toMeasure]
  exact isProbabilityMeasure_coresetPosterior (fun n ↦ π₀.ac_base (hlpos n)) hwLint

/-- Bayes Hilbert space norm identity for the posterior-to-coreset residual when `z = x`:
`‖postBHS π₀ l x - coresetBHS π₀ l w x‖ = ‖∑ n, (w n - 1) • phiMuLp μ l (x n)‖`. -/
theorem norm_postBHS_sub_coresetBHS_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    {μ : Measure Θ} [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ)
    (l : Θ → 𝒳 → ℝ) (w : Fin N → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    ‖postBHS π₀ l x hlm hlpos hlL2 - coresetBHS π₀ l w x hlm hlpos hlL2‖ =
      ‖∑ n : Fin N, (w n - 1) • phiMuLp μ l (x n) (hlL2 n)‖ := by
  rw [norm_sub_rev, norm_coresetBHS_sub_postBHS_eq, ← Finset.sum_sub_distrib]
  refine congrArg norm (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [sub_smul, one_smul]

/-- **Combined Bayesian Coreset Discrepancy Bounds (`cor:bounds` + `thm:bounds`)**:
Under the Polish finite-second-moment setting of `posterior_bounds` (`thm:bounds`), together with
prior CLR bound `clrRaw μ π₀.toMeasure ≤ B₀`, per-datum log-likelihood bounds
`log l(θ, xₙ) ≤ Cₙ`, and weight bounds `0 ≤ wₙ ≤ W`, the Bayes Hilbert space distance
`‖η - ν‖` between `postBHS` and `coresetBHS` simultaneously upper bounds the Hellinger distance,
Kullback–Leibler divergence, and `1`-Wasserstein distance between the normalized posterior
measures `bayesPosteriorBM` and `coresetPosteriorBM` with shared constant
`B = B₀ + max 1 W * ∑ n, (Cₙ - ⨍ t, log l(t, xₙ) ∂μ)`. -/
theorem coreset_posterior_bounds {Θ 𝒳 : Type*}
    [MetricSpace Θ] [CompleteSpace Θ] [TopologicalSpace.SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {N : ℕ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    (π₀ : BayesMeasure μ) (hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀))
    {l : Θ → 𝒳 → ℝ} (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    (hLint : Integrable (fullLikelihood l x) π₀.toMeasure)
    {B₀ : ℝ} (hπ₀B : ∀ᵐ θ ∂μ, clrRaw μ π₀.toMeasure θ ≤ B₀)
    {C : Fin N → ℝ} (hlC : ∀ n : Fin N, ∀ᵐ θ ∂μ, Real.log (l θ (x n)) ≤ C n)
    {W : ℝ} {w : Fin N → ℝ} (hw : ∀ n : Fin N, 0 ≤ w n ∧ w n ≤ W)
    (hwLint : Integrable (coresetLikelihood l w x) π₀.toMeasure) :
    let π₀BHS : BayesHilbertSpace μ := ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩
    let η := postBHS π₀BHS l x hlm hlpos hlL2
    let ν := coresetBHS π₀BHS l w x hlm hlpos hlL2
    let η₀ := bayesPosteriorBM π₀ hlm hlpos hLint
    let ν₀ := coresetPosteriorBM π₀ w x hlm hlpos hwLint
    let B := B₀ + max 1 W * ∑ n : Fin N, (C n - ⨍ t, Real.log (l t (x n)) ∂μ)
    InformationTheory.hellingerDist η₀.toMeasure ν₀.toMeasure / Real.sqrt 2 ≤
        (1 / 2) * Real.sqrt (Real.exp B + Real.exp (2 * B)) * ‖η - ν‖ ∧
      InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure ≠ ⊤ ∧
      (InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure).toReal ≤ 2 * Real.exp B * ‖η - ν‖ ∧
      TauCeti.wassersteinEDist 1 η₀.toMeasure ν₀.toMeasure ≤
        ENNReal.ofReal ((Real.exp B + Real.exp (2 * B)) * normP2 μ * ‖η - ν‖) := by
  have : IsProbabilityMeasure (bayesPosteriorBM π₀ hlm hlpos hLint).toMeasure :=
    isProbabilityMeasure_bayesPosteriorBM π₀ hlm hlpos hLint
  have : IsProbabilityMeasure (coresetPosteriorBM π₀ w x hlm hlpos hwLint).toMeasure :=
    isProbabilityMeasure_coresetPosteriorBM π₀ w x hlm hlpos hwLint
  have hηrep := postBHS_represents_bayesPosterior π₀ hπ₀L2 hlm hlpos hlL2 hLint
  have hνrep := coresetBHS_represents_coresetPosterior π₀ hπ₀L2 w x hlm hlpos hlL2 hwLint
  obtain ⟨hηB, hνB⟩ := cor_bounds_repaired π₀ hπ₀L2 x hlm hlpos hlL2 hπ₀B hlC hw
  exact posterior_bounds hμ2 hηrep hνrep hηB hνB

/-- Specialization of `coreset_posterior_bounds` to `μ = π₀` (`BayesMeasure.self μ`, `B₀ = 0`)
and bounded likelihoods `l(θ, xₙ) ≤ 1` (`Cₙ = 0`), with error norm expressed via `phiMuLp`. -/
theorem coreset_posterior_bounds_self_zero {Θ 𝒳 : Type*}
    [MetricSpace Θ] [CompleteSpace Θ] [TopologicalSpace.SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {N : ℕ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    {l : Θ → 𝒳 → ℝ} (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    (hl1 : ∀ n : Fin N, ∀ᵐ θ ∂μ, l θ (x n) ≤ 1)
    {W : ℝ} {w : Fin N → ℝ} (hw : ∀ n : Fin N, 0 ≤ w n ∧ w n ≤ W)
    (hLint : Integrable (fullLikelihood l x) (BayesMeasure.self μ).toMeasure)
    (hwLint : Integrable (coresetLikelihood l w x) (BayesMeasure.self μ).toMeasure) :
    let η₀ := bayesPosteriorBM (BayesMeasure.self μ) hlm hlpos hLint
    let ν₀ := coresetPosteriorBM (BayesMeasure.self μ) w x hlm hlpos hwLint
    let B := -max 1 W * ⨍ t, logLikelihood l x t ∂μ
    let err := ‖∑ n : Fin N, (w n - 1) • phiMuLp μ l (x n) (hlL2 n)‖
    InformationTheory.hellingerDist η₀.toMeasure ν₀.toMeasure / Real.sqrt 2 ≤
        (1 / 2) * Real.sqrt (Real.exp B + Real.exp (2 * B)) * err ∧
      InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure ≠ ⊤ ∧
      (InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure).toReal ≤ 2 * Real.exp B * err ∧
      TauCeti.wassersteinEDist 1 η₀.toMeasure ν₀.toMeasure ≤
        ENNReal.ofReal ((Real.exp B + Real.exp (2 * B)) * normP2 μ * err) := by
  have : IsProbabilityMeasure
      (bayesPosteriorBM (BayesMeasure.self μ) hlm hlpos hLint).toMeasure :=
    isProbabilityMeasure_bayesPosteriorBM (BayesMeasure.self μ) hlm hlpos hLint
  have : IsProbabilityMeasure
      (coresetPosteriorBM (BayesMeasure.self μ) w x hlm hlpos hwLint).toMeasure :=
    isProbabilityMeasure_coresetPosteriorBM (BayesMeasure.self μ) w x hlm hlpos hwLint
  have hηrep := postBHS_represents_bayesPosterior (BayesMeasure.self μ) (memBayesL2_zero μ)
    hlm hlpos hlL2 hLint
  have hνrep := coresetBHS_represents_coresetPosterior (BayesMeasure.self μ) (memBayesL2_zero μ)
    w x hlm hlpos hlL2 hwLint
  have h0 : (0 : BayesHilbertSpace μ) =
      ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩ :=
    BayesHilbertSpace.ext BayesLinearSpace.zero_def
  rw [← h0] at hηrep hνrep
  obtain ⟨hηB, hνB⟩ := cor_bounds_repaired_self_zero x hlm hlpos hlL2 hl1 hw
  have hpb := posterior_bounds hμ2 hηrep hνrep hηB hνB
  rwa [norm_postBHS_sub_coresetBHS_eq] at hpb

end CombinedPosteriorBounds

end Papers.arxiv_2304_09053

end

end
