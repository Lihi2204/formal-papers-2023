module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13461.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2311_13461.KaratzasDynkin
import Papers.arxiv_2311_13461.ResolventODE
import Papers.arxiv_2311_13461.SmoothFitBarrier
import TauCeti.Probability.Process.HittingTime

/-!
# Karatzas's Theorem and Analytic Gittins Index Identities

This module proves the main stochastic Gittins index theorems of Section 2 of Max-Olivier
Hongler and Renaud Rivier, *An exact bandit model for the risk-volatility tradeoff*
(`arXiv:2311.13461v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2311.13461».karatzas_gittins_analytic`,
  `Papers.«arxiv-2311.13461».karatzas_gittins_analytic_exists`: identification of the
  stochastic diffusion Gittins index with the homogeneous-ODE integral formula.
* `Papers.«arxiv-2311.13461».karatzas_gittins_wronskian`,
  `Papers.«arxiv-2311.13461».karatzas_gittins_wronskian_of_phi`,
  `Papers.«arxiv-2311.13461».karatzas_gittins_wronskian_exists`,
  `Papers.«arxiv-2311.13461».karatzas_cor_alternative_gittins`: Wronskian representation and
  alternative homogeneous-ODE form for the stochastic Gittins index.
* `Papers.«arxiv-2311.13461».bm_diffusionGittinsIndex_eq`: closed-form stochastic Gittins
  index formula for driftless Brownian motion.

## Source correspondence

* `BAND_MR.tex:436-462` (Theorem 2.1, `\label{KARA}`, `\label{GITTINS-FORMULA-WRONSKIAN}`):
  `karatzas_gittins_wronskian`, `karatzas_gittins_wronskian_of_phi`,
  `karatzas_gittins_wronskian_exists`.
* `BAND_MR.tex:467-542` (Corollary 2.2, `\label{COR:ALTERNATIVE-GTTINS}`, `\label{ALTERF}`):
  `karatzas_gittins_analytic`, `karatzas_gittins_analytic_exists`,
  `karatzas_cor_alternative_gittins`.
* `BAND_MR.tex:551-575` (Example 2.4, `\label{PUREBrownian motion}`):
  `bm_diffusionGittinsIndex_eq`.
-/

public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Measurability, domination, and stopped discounted integral limits -/

section StoppedIntegralHelpers

private lemma measurable_untopD_zero :
    Measurable (fun x : WithTop ℝ≥0 ↦ x.untopD 0) := by
  refine measurable_of_Iic fun a ↦ ?_
  have hset : (fun x : WithTop ℝ≥0 ↦ x.untopD 0) ⁻¹' Iic a =
      {⊤} ∪ Set.Iic (a : WithTop ℝ≥0) := by
    ext x
    cases x with
    | top => simp
    | coe r =>
      simp only [mem_preimage, mem_Iic, mem_union, mem_singleton_iff,
        WithTop.untopD_coe, WithTop.coe_ne_top, WithTop.coe_le_coe, false_or]
  rw [hset]
  exact (measurableSet_singleton ⊤).union measurableSet_Iic

private lemma measurableSet_toNNReal_le (τ₀ : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ₀} := by
  cases τ₀ with
  | top => simp only [le_top, ofPred_true, MeasurableSet.univ]
  | coe r =>
    have h : {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} =
        Real.toNNReal ⁻¹' Iic r := by
      ext s
      exact WithTop.coe_le_coe
    rw [h]
    exact measurableSet_Iic.preimage continuous_real_toNNReal.measurable

private lemma integrable_discountedStop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 ≤ α) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Integrable (discountedStop α τ) P := by
  have heq : discountedStop α τ = fun ω ↦
      if τ ω = ⊤ then 0 else Real.exp (-α * (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) := by
    ext ω
    cases h : τ ω with
    | top => simp [discountedStop_top, h]
    | coe r =>
      rw [discountedStop_coe α τ h]
      simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
  have hm : Measurable (discountedStop α τ) := by
    rw [heq]
    refine Measurable.ite ((measurableSet_singleton ⊤).preimage hτ.measurable')
      measurable_const ?_
    exact ((Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      measurable_untopD_zero).comp hτ.measurable'
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (discountedStop_nonneg α τ ω)]
  exact discountedStop_le_one hα τ ω

private lemma integral_Ioi_exp_stopped_eq {α : ℝ} (hα : 0 < α) (τ₀ : WithTop ℝ≥0) :
    α * ∫ s in Ioi (0 : ℝ),
        (if (s.toNNReal : WithTop ℝ≥0) ≤ τ₀ then Real.exp (-α * s) else 0) =
      1 - match τ₀ with
        | ⊤ => 0
        | (t : ℝ≥0) => Real.exp (-α * (t : ℝ)) := by
  cases τ₀ with
  | top =>
    have heq : (fun s : ℝ ↦ if (s.toNNReal : WithTop ℝ≥0) ≤ ⊤ then Real.exp (-α * s) else 0) =
        fun s ↦ Real.exp ((-α) * s) := funext fun s ↦ by
      simp only [le_top, ↓reduceIte, neg_mul]
    rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]
    simp only [mul_zero, Real.exp_zero, sub_zero]
    field_simp [hα.ne']
  | coe t =>
    have heq : EqOn
        (fun s : ℝ ↦ if (s.toNNReal : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then
          Real.exp (-α * s) else 0)
        ((Ioc (0 : ℝ) (t : ℝ)).indicator (fun s ↦ Real.exp (-α * s))) (Ioi (0 : ℝ)) := by
      intro s hs
      by_cases hst : s ≤ (t : ℝ)
      · have hle : (s.toNNReal : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hst)
        simp only [hle, ↓reduceIte, mem_Ioc.mpr ⟨mem_Ioi.mp hs, hst⟩, indicator_of_mem]
      · have hnot : ¬ (s.toNNReal : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
          rw [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
          exact hst
        have hnot_mem : s ∉ Ioc (0 : ℝ) (t : ℝ) := fun hm ↦ hst hm.2
        simp only [hnot, ↓reduceIte, hnot_mem, not_false_eq_true, indicator_of_notMem]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun r ↦ -α⁻¹ * Real.exp (-α * r)) (Real.exp (-α * s)) s := fun s _ ↦ by
      refine (((hasDerivAt_id s).const_mul (-α)).exp.const_mul (-α⁻¹)).congr_deriv ?_
      simp only [id_eq]
      field_simp [hα.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [hα.ne']
    ring

private lemma hdom_of_c2_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ F : ℝ → ℝ} {Kμ : ℝ≥0}
    (hLip : LipschitzWith Kμ μ) (hlin : ∃ C₀ C₁ : ℝ, ∀ y, |μ y| ≤ C₀ + C₁ * |y|)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (σ x B₀ : ℝ) (hB₀ : 0 ≤ B₀)
    (hF_bd : ∀ y, |F y| ≤ B₀ ∧ |deriv F y| ≤ B₀ ∧ |deriv (deriv F) y| ≤ B₀) :
    ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, MemLp Z 2 P ∧
      ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ ω,
        |deriv F (diffusionArmProcess μ σ W x t ω) * μ (diffusionArmProcess μ σ W x t ω) +
          (1 / 2) * deriv (deriv F) (diffusionArmProcess μ σ W x t ω) * σ ^ 2| ≤ Z ω ∧
        |deriv F (diffusionArmProcess μ σ W x t ω) * σ| ≤ Z ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hlin with ⟨C₀, C₁, hμ⟩
  let c₀ : ℝ := max C₀ 0
  let c₁ : ℝ := max C₁ 0
  have hc₀ : 0 ≤ c₀ := le_max_right _ _
  have hc₁ : 0 ≤ c₁ := le_max_right _ _
  intro T
  obtain ⟨Z₀, hZ₀_lp, hZ₀_bd⟩ := memLp_sSup_abs_diffusionArmProcess hLip σ x hW hcW T
  let Z : Ω → ℝ := fun ω ↦ B₀ * (c₀ + c₁ * Z₀ ω) + (1 / 2) * B₀ * σ ^ 2 + B₀ * |σ|
  refine ⟨Z, ((((memLp_const c₀).add (hZ₀_lp.const_mul c₁)).const_mul B₀).add
    (memLp_const ((1 / 2) * B₀ * σ ^ 2))).add (memLp_const (B₀ * |σ|)), fun t ht ω ↦ ?_⟩
  let y := diffusionArmProcess μ σ W x t ω
  have hZ₀_nn : 0 ≤ Z₀ ω := (abs_nonneg _).trans (hZ₀_bd ω 0 (left_mem_Icc.mpr bot_le))
  have hμ_bd : |μ y| ≤ c₀ + c₁ * Z₀ ω := (hμ y).trans (add_le_add (le_max_left _ _)
    (mul_le_mul (le_max_left _ _) (hZ₀_bd ω t ht) (abs_nonneg _) hc₁))
  have h1 : |deriv F y * μ y + (1 / 2) * deriv (deriv F) y * σ ^ 2| ≤
      B₀ * (c₀ + c₁ * Z₀ ω) + (1 / 2) * B₀ * σ ^ 2 := by
    calc |deriv F y * μ y + (1 / 2) * deriv (deriv F) y * σ ^ 2|
        ≤ |deriv F y * μ y| + |(1 / 2) * deriv (deriv F) y * σ ^ 2| := abs_add_le _ _
      _ = |deriv F y| * |μ y| + (1 / 2) * |deriv (deriv F) y| * σ ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg σ)]
      _ ≤ B₀ * (c₀ + c₁ * Z₀ ω) + (1 / 2) * B₀ * σ ^ 2 := by
          gcongr; exacts [(hF_bd y).2.1, (hF_bd y).2.2]
  have h2 : |deriv F y * σ| ≤ B₀ * |σ| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hF_bd y).2.1 (abs_nonneg σ)
  have hterm1_nn : 0 ≤ B₀ * (c₀ + c₁ * Z₀ ω) + (1 / 2) * B₀ * σ ^ 2 := by positivity
  have hterm2_nn : 0 ≤ B₀ * |σ| := by positivity
  change |deriv F y * μ y + (1 / 2) * deriv (deriv F) y * σ ^ 2| ≤ Z ω ∧ |deriv F y * σ| ≤ Z ω
  exact ⟨by dsimp [Z]; linarith, by dsimp [Z]; linarith⟩

private lemma stronglyMeasurable_stoppedIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {g : ℝ → ℝ}
    (α : ℝ) (hX_pred : IsStronglyPredictable ℱ X) (hτ : IsStoppingTime ℱ τ)
    (hg_cont : Continuous g) (S : Set ℝ) :
    StronglyMeasurable (fun ω ↦ ∫ s in S,
      if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
        Real.exp (-α * s) * g (X s.toNNReal ω)
      else 0) := by
  have hX_real : StronglyMeasurable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2) :=
    (hX_pred.mono ℱ.predictable_le_prod).comp_measurable
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hexp : StronglyMeasurable (fun p : ℝ × Ω ↦ Real.exp (-α * p.1)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).stronglyMeasurable
  have hset : MeasurableSet {p : ℝ × Ω | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2} :=
    measurableSet_le
      (WithTop.measurable_coe.comp (continuous_real_toNNReal.measurable.comp measurable_fst))
      (hτ.measurable'.comp measurable_snd)
  exact (StronglyMeasurable.ite hset (hexp.mul (hg_cont.comp_stronglyMeasurable hX_real))
    stronglyMeasurable_const).integral_prod_left (μ := volume.restrict S)

private lemma integrableOn_stoppedKernel_of_bounded {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {g : ℝ → ℝ} {α Mg : ℝ}
    (hα : 0 < α) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hg_cont : Continuous g)
    (hMg : 0 ≤ Mg) (hg_bd : ∀ y, |g y| ≤ Mg) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * g (X s.toNNReal ω)
        else 0) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable (fun s : ℝ ↦
      if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
        Real.exp (-α * s) * g (X s.toNNReal ω)
      else 0) := by
    refine Measurable.ite (measurableSet_toNNReal_le (τ ω)) ?_ measurable_const
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      ((hg_cont.comp ((hX_cont ω).comp continuous_real_toNNReal)).measurable)
  have hdom_int : IntegrableOn (fun s : ℝ ↦ Mg * Real.exp (-α * s)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul Mg
  refine hdom_int.mono' hmeas.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bd _) (Real.exp_pos _).le
  · rw [abs_zero]
    exact mul_nonneg hMg (Real.exp_pos _).le

private lemma tendsto_expectation_stopped_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} {g : ℝ → ℝ} {α Mg : ℝ}
    (hα : 0 < α) (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hτ : IsStoppingTime ℱ τ)
    (hg_cont : Continuous g) (hMg : 0 ≤ Mg) (hg_bd : ∀ y, |g y| ≤ Mg) :
    (∀ n : ℕ, Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * g (X s.toNNReal ω)
        else 0) P) ∧
      Integrable (fun ω ↦ ∫ s in Ioi (0 : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * g (X s.toNNReal ω)
        else 0) P ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, (∫ s in Ioc (0 : ℝ) (n : ℝ),
          if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * g (X s.toNNReal ω)
          else 0) ∂P)
        atTop (𝓝 (∫ ω, (∫ s in Ioi (0 : ℝ),
          if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * g (X s.toNNReal ω)
          else 0) ∂P)) := by
  let K : ℝ → Ω → ℝ := fun s ω ↦
    if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then Real.exp (-α * s) * g (X s.toNNReal ω) else 0
  have hK_bd : ∀ ω s, ‖K s ω‖ ≤ Mg * Real.exp (-α * s) := fun ω s ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [K]
    split_ifs
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bd _) (Real.exp_pos _).le
    · rw [abs_zero]
      exact mul_nonneg hMg (Real.exp_pos _).le
  have hIoi_exp : ∫ s in Ioi (0 : ℝ), Mg * Real.exp (-α * s) = Mg / α := by
    rw [integral_const_mul,
      show ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) = α⁻¹ by
        simpa [neg_mul, div_eq_mul_inv] using integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0,
      div_eq_mul_inv]
  have hdom_exp : IntegrableOn (fun s : ℝ ↦ Mg * Real.exp (-α * s)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul Mg
  have hbd_S : ∀ (S : Set ℝ), S ⊆ Ioi (0 : ℝ) → ∀ ω,
      ‖∫ s in S, K s ω‖ ≤ Mg / α := fun S hS ω ↦ by
    have hK_int := integrableOn_stoppedKernel_of_bounded (τ := τ) hα hX_cont hg_cont hMg hg_bd ω
    calc ‖∫ s in S, K s ω‖ ≤ ∫ s in S, ‖K s ω‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in S, Mg * Real.exp (-α * s) :=
          setIntegral_mono (hK_int.mono_set hS).norm (hdom_exp.mono_set hS) (hK_bd ω)
      _ ≤ ∫ s in Ioi (0 : ℝ), Mg * Real.exp (-α * s) :=
          setIntegral_mono_set hdom_exp
            (.of_forall fun s ↦ mul_nonneg hMg (Real.exp_pos _).le) hS.eventuallySubset
      _ = Mg / α := hIoi_exp
  have hint_n : ∀ n : ℕ, Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ) (n : ℝ), K s ω) P := fun n ↦
    Integrable.of_bound
      (stronglyMeasurable_stoppedIntegral α hX_pred hτ hg_cont (Ioc 0 n)).aestronglyMeasurable
      (Mg / α) (.of_forall fun ω ↦ hbd_S (Ioc 0 n) Ioc_subset_Ioi_self ω)
  have hint_inf : Integrable (fun ω ↦ ∫ s in Ioi (0 : ℝ), K s ω) P :=
    Integrable.of_bound
      (stronglyMeasurable_stoppedIntegral α hX_pred hτ hg_cont (Ioi 0)).aestronglyMeasurable
      (Mg / α) (.of_forall fun ω ↦ hbd_S (Ioi 0) Subset.rfl ω)
  have hpt : ∀ ω, Tendsto (fun n : ℕ ↦ ∫ s in Ioc (0 : ℝ) (n : ℝ), K s ω) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), K s ω)) := fun ω ↦ by
    have hK_int := integrableOn_stoppedKernel_of_bounded (τ := τ) hα hX_cont hg_cont hMg hg_bd ω
    have heq_n : ∀ n : ℕ, ∫ s in Ioc (0 : ℝ) (n : ℝ), K s ω =
        ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) (n : ℝ)).indicator (fun s ↦ K s ω) s := fun n ↦ by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
    simp_rw [heq_n]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ Mg * Real.exp (-α * s))
      (fun n ↦ hK_int.aestronglyMeasurable.indicator measurableSet_Ioc) hdom_exp (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      by_cases hs : s ∈ Ioc (0 : ℝ) (n : ℝ)
      · rw [indicator_of_mem hs]; exact hK_bd ω s
      · rw [indicator_of_notMem hs, norm_zero]
        exact mul_nonneg hMg (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      obtain ⟨N, hN⟩ := exists_nat_ge s
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        exact indicator_of_mem (s := Ioc (0 : ℝ) (n : ℝ))
          ⟨mem_Ioi.mp hs, hN.trans (Nat.cast_le.mpr hn)⟩ _
  exact ⟨hint_n, hint_inf, tendsto_integral_of_dominated_convergence (fun _ ↦ Mg / α)
    (fun n ↦ (hint_n n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun ω ↦ hbd_S (Ioc 0 n) Ioc_subset_Ioi_self ω) (.of_forall hpt)⟩

private lemma integrable_dynkin_rhs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ V : ℝ → ℝ} {Kμ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {σ α x B₀ : ℝ}
    (hα : 0 < α) (hLip : LipschitzWith Kμ μ)
    (hlin : ∃ C₀ C₁ : ℝ, ∀ y, |μ y| ≤ C₀ + C₁ * |y|)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hV_cd : ContDiff ℝ 2 V)
    (hV_bd : ∀ y, |V y| ≤ B₀ ∧ |deriv V y| ≤ B₀ ∧ |deriv (deriv V) y| ≤ B₀)
    (hB₀ : 0 ≤ B₀) (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    (∀ ω, IntegrableOn (fun s : ℝ ↦
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) *
            discountedGenerator σ μ α V (diffusionArmProcess μ σ W x s.toNNReal ω)
        else 0) (Ioc (0 : ℝ) (n : ℝ))) ∧
      Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) *
            discountedGenerator σ μ α V (diffusionArmProcess μ σ W x s.toNNReal ω)
        else 0) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := diffusionArmProcess μ σ W x
  have hX_sa := stronglyAdapted_diffusionArmProcess hLip σ x hW hcW
  have hX_cont := continuous_diffusionArmProcess hLip σ x hcW
  have hX_pred := hX_sa.isStronglyPredictable_of_continuous hX_cont
  have hgen_cont : Continuous (discountedGenerator σ μ α V) := by
    rw [discountedGenerator_def]
    have hV_d2 : Continuous (deriv (deriv V)) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) V from hV_cd)).2.2.continuous_deriv
        le_rfl
    have hito_eq : itoGenerator μ (fun _ ↦ σ) V = fun y ↦
        μ y * deriv V y + (1 / 2) * σ ^ 2 * deriv (deriv V) y := by
      ext y; rw [itoGenerator_apply]
    rw [hito_eq]
    exact ((hLip.continuous.mul (hV_cd.continuous_deriv one_le_two)).add
      (continuous_const.mul hV_d2)).sub (continuous_const.mul hV_cd.continuous)
  rcases hlin with ⟨C₀, C₁, hμ⟩
  let c₀ : ℝ := max C₀ 0; let c₁ : ℝ := max C₁ 0
  have hc₀ : 0 ≤ c₀ := le_max_right _ _; have hc₁ : 0 ≤ c₁ := le_max_right _ _
  obtain ⟨Z, hZ_lp, hZ_bd⟩ := memLp_sSup_abs_diffusionArmProcess hLip σ x hW hcW (n : ℝ≥0)
  have hgen_bd : ∀ y, |discountedGenerator σ μ α V y| ≤
      (σ ^ 2 / 2) * B₀ + (c₀ + c₁ * |y|) * B₀ + α * B₀ := fun y ↦ by
    rw [discountedGenerator_apply]
    have hμy : |μ y| ≤ c₀ + c₁ * |y| := (hμ y).trans (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    calc |(σ ^ 2 / 2) * deriv (deriv V) y + μ y * deriv V y - α * V y|
        ≤ (|(σ ^ 2 / 2) * deriv (deriv V) y| + |μ y * deriv V y|) + |α * V y| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = (σ ^ 2 / 2) * |deriv (deriv V) y| + |μ y| * |deriv V y| + α * |V y| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos hα]
      _ ≤ (σ ^ 2 / 2) * B₀ + (c₀ + c₁ * |y|) * B₀ + α * B₀ := by
          gcongr; exacts [(hV_bd y).2.2, (hV_bd y).2.1, (hV_bd y).1]
  let Mω : Ω → ℝ := fun ω ↦ (σ ^ 2 / 2) * B₀ + (c₀ + c₁ * Z ω) * B₀ + α * B₀
  have hMω_nn : ∀ ω, 0 ≤ Mω ω := fun ω ↦ by
    have hZ0 : 0 ≤ Z ω := (abs_nonneg _).trans (hZ_bd ω 0 (left_mem_Icc.mpr bot_le))
    dsimp [Mω]; positivity
  have hpt_bd : ∀ ω, ∀ s ∈ Ioc (0 : ℝ) (n : ℝ),
      ‖if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * discountedGenerator σ μ α V (X s.toNNReal ω)
        else 0‖ ≤ Mω ω := fun ω s hs ↦ by
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hα])
      have hg : |discountedGenerator σ μ α V (X s.toNNReal ω)| ≤ Mω ω :=
        (hgen_bd _).trans (by
          dsimp [Mω]
          have := hZ_bd ω s.toNNReal ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
          gcongr)
      calc Real.exp (-α * s) * |discountedGenerator σ μ α V (X s.toNNReal ω)|
          ≤ 1 * Mω ω := mul_le_mul hexp hg (abs_nonneg _) zero_le_one
        _ = Mω ω := one_mul _
    · rw [abs_zero]
      exact hMω_nn ω
  have hint_ω : ∀ ω, IntegrableOn (fun s : ℝ ↦
      if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
        Real.exp (-α * s) * discountedGenerator σ μ α V (X s.toNNReal ω)
      else 0) (Ioc (0 : ℝ) (n : ℝ)) := fun ω ↦ by
    have hmeas : Measurable (fun s : ℝ ↦
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * discountedGenerator σ μ α V (X s.toNNReal ω)
        else 0) := by
      refine Measurable.ite (measurableSet_toNNReal_le (τ ω)) ?_ measurable_const
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((hgen_cont.comp ((hX_cont ω).comp continuous_real_toNNReal)).measurable)
    refine (integrableOn_const (C := Mω ω) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hpt_bd ω s hs
  refine ⟨hint_ω, ?_⟩
  let M : Ω → ℝ := fun ω ↦ (n : ℝ) * Mω ω
  have hMω_int : Integrable Mω P :=
    ((integrable_const ((σ ^ 2 / 2) * B₀)).add
      (((integrable_const c₀).add ((hZ_lp.integrable one_le_two).const_mul c₁)).mul_const
        B₀)).add (integrable_const (α * B₀))
  have hM_int : Integrable M P := hMω_int.const_mul (n : ℝ)
  refine hM_int.mono'
    (stronglyMeasurable_stoppedIntegral α hX_pred hτ hgen_cont
      (Ioc 0 n)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  calc ‖∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * discountedGenerator σ μ α V (X s.toNNReal ω)
        else 0‖
      ≤ ∫ s in Ioc (0 : ℝ) (n : ℝ),
          ‖if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * discountedGenerator σ μ α V (X s.toNNReal ω)
          else 0‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc (0 : ℝ) (n : ℝ), Mω ω :=
        setIntegral_mono_on (hint_ω ω).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc (hpt_bd ω)
    _ = M ω := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (Nat.cast_nonneg n),
          sub_zero]

private lemma expectation_stopped_affine_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ h : ℝ → ℝ} {Kμ : ℝ≥0} {σ α x k K : ℝ}
    (hLip : LipschitzWith Kμ μ) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hadm : IsAdmissibleRewardStructure h α k K)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (a c : ℝ) :
    Integrable (stoppedDiscountedReward α h (diffusionArmProcess μ σ W x) τ) P ∧
      (∫ ω, (∫ s in Ioi (0 : ℝ),
          if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * (a * h (diffusionArmProcess μ σ W x s.toNNReal ω) + c)
          else 0) ∂P =
        a * ∫ ω, stoppedDiscountedReward α h (diffusionArmProcess μ σ W x) τ ω ∂P +
          (c / α) * (1 - ∫ ω, discountedStop α τ ω ∂P)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hα : 0 < α := hadm.1
  let X := diffusionArmProcess μ σ W x
  have hX_sa := stronglyAdapted_diffusionArmProcess hLip σ x hW hcW
  have hX_cont := continuous_diffusionArmProcess hLip σ x hcW
  have hX_pred := hX_sa.isStronglyPredictable_of_continuous hX_cont
  let Mh : ℝ := max |α * k| |α * K|
  have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1_bd : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  obtain ⟨-, hint_R, -⟩ := tendsto_expectation_stopped_integral (P := P)
    hα hX_pred hX_cont hτ hadm.continuous hMh0 hadm.abs_le
  obtain ⟨-, hint_1, -⟩ := tendsto_expectation_stopped_integral (P := P)
    hα hX_pred hX_cont hτ continuous_const zero_le_one h1_bd
  have hR_eq : ∀ ω, stoppedDiscountedReward α h X τ ω = ∫ s in Ioi (0 : ℝ),
      if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
        Real.exp (-α * s) * h (X s.toNNReal ω)
      else 0 := fun ω ↦ by
    rw [stoppedDiscountedReward_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    split_ifs <;> [ring; rfl]
  have hR_int : Integrable (stoppedDiscountedReward α h X τ) P :=
    hint_R.congr (.of_forall fun ω ↦ (hR_eq ω).symm)
  have h1_eq : ∀ ω, (∫ s in Ioi (0 : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then Real.exp (-α * s) * (1 : ℝ) else 0) =
      (1 - discountedStop α τ ω) / α := fun ω ↦ by
    have hid := integral_Ioi_exp_stopped_eq hα (τ ω)
    have hds : discountedStop α τ ω = match τ ω with
        | ⊤ => 0
        | (t : ℝ≥0) => Real.exp (-α * (t : ℝ)) := by
      cases hτw : τ ω <;> [simp [discountedStop_top, hτw]; simp [discountedStop_coe α τ hτw]]
    rw [← hds] at hid
    simp_rw [mul_one]
    exact (eq_div_iff hα.ne').mpr (by linarith)
  have hsplit : (fun ω ↦ ∫ s in Ioi (0 : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * (a * h (X s.toNNReal ω) + c)
        else 0) =
      fun ω ↦ a * stoppedDiscountedReward α h X τ ω +
        (c / α) * (1 - discountedStop α τ ω) := by
    ext ω
    have hK_h := integrableOn_stoppedKernel_of_bounded (τ := τ)
      hα hX_cont hadm.continuous hMh0 hadm.abs_le ω
    have hK_1 := integrableOn_stoppedKernel_of_bounded (τ := τ)
      hα hX_cont continuous_const zero_le_one h1_bd ω
    have hcongr : (fun s : ℝ ↦
          if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * (a * h (X s.toNNReal ω) + c)
          else 0) =
        fun s : ℝ ↦
          (a * if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * h (X s.toNNReal ω)
          else 0) +
          (c * if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * (1 : ℝ)
          else 0) := by
      ext s; split_ifs <;> ring
    rw [hcongr, integral_add (hK_h.const_mul a) (hK_1.const_mul c),
      integral_const_mul, integral_const_mul, h1_eq ω, ← hR_eq ω]
    ring
  refine ⟨hR_int, ?_⟩
  rw [hsplit, integral_add (f := fun ω ↦ a * stoppedDiscountedReward α h X τ ω)
      (g := fun ω ↦ (c / α) * (1 - discountedStop α τ ω)) (hR_int.const_mul a)
      (((integrable_const 1).sub (integrable_discountedStop hα.le hτ)).const_mul (c / α)),
    integral_const_mul, integral_const_mul,
    integral_sub (f := fun _ ↦ (1 : ℝ)) (g := discountedStop α τ) (integrable_const 1)
      (integrable_discountedStop hα.le hτ),
    integral_const, smul_eq_mul, probReal_univ, mul_one]

private lemma expectation_stopped_Ioc_le_of_le_generator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ F g : ℝ → ℝ} {Kμ : ℝ≥0} {σ α x B₀ Mg : ℝ}
    (hα : 0 < α) (hLip : LipschitzWith Kμ μ)
    (hlin : ∃ C₀ C₁ : ℝ, ∀ y, |μ y| ≤ C₀ + C₁ * |y|)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hF_cd : ContDiff ℝ 2 F) (hB₀ : 0 ≤ B₀)
    (hF_bd : ∀ y, |F y| ≤ B₀ ∧ |deriv F y| ≤ B₀ ∧ |deriv (deriv F) y| ≤ B₀)
    (hg_cont : Continuous g) (hMg : 0 ≤ Mg) (hg_bd : ∀ y, |g y| ≤ Mg)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hcmp : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω →
      g (diffusionArmProcess μ σ W x t ω) ≤
        discountedGenerator σ μ α F (diffusionArmProcess μ σ W x t ω))
    (n : ℕ) :
    ∫ ω, (∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * g (diffusionArmProcess μ σ W x s.toNNReal ω)
        else 0) ∂P ≤
      ∫ ω, Real.exp (-α *
          (((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) *
        F (diffusionArmProcess μ σ W x
          ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD (0 : ℝ≥0)) ω) ∂P -
        F x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := diffusionArmProcess μ σ W x
  have hX_cont := continuous_diffusionArmProcess hLip σ x hcW
  have hX_pred :=
    (stronglyAdapted_diffusionArmProcess hLip σ x hW hcW).isStronglyPredictable_of_continuous
      hX_cont
  have hdom := hdom_of_c2_bound hLip hlin hW hcW σ x B₀ hB₀ hF_bd
  have hdyn := stopped_discounted_dynkin_finite_of_dom hα hLip hF_cd hW hcW hτ hdom (n : ℝ≥0)
  rw [NNReal.coe_natCast] at hdyn
  obtain ⟨hint_dω, hint_dP⟩ := integrable_dynkin_rhs hα hLip hlin hW hcW hF_cd hF_bd hB₀ hτ n
  obtain ⟨hint_gn, -, -⟩ :=
    tendsto_expectation_stopped_integral (P := P) hα hX_pred hX_cont hτ hg_cont hMg hg_bd
  have hmono : ∫ ω, (∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * g (X s.toNNReal ω)
        else 0) ∂P ≤
      ∫ ω, (∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * discountedGenerator σ μ α F (X s.toNNReal ω)
        else 0) ∂P := by
    refine integral_mono (hint_gn n) hint_dP fun ω ↦ ?_
    refine setIntegral_mono
      ((integrableOn_stoppedKernel_of_bounded (τ := τ) hα hX_cont hg_cont hMg hg_bd ω).mono_set
        Ioc_subset_Ioi_self)
      (hint_dω ω) fun s ↦ ?_
    split_ifs with hsτ
    · exact mul_le_mul_of_nonneg_left (hcmp ω s.toNNReal hsτ) (Real.exp_pos _).le
    · exact le_rfl
  linarith

private lemma le_zero_of_forall_pos_le_mul {L M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ε > 0, L ≤ M * ε) : L ≤ 0 := by
  by_contra! hL
  have h1 := h (L / (M + 1)) (div_pos hL (by linarith))
  have h2 : M * (L / (M + 1)) < L := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end StoppedIntegralHelpers

/-! ### 2. Upper bound: `diffusionGittinsIndex ≤ gittinsAnalyticFormula` -/

section UpperBound

private lemma gittinsStoppingRatio_le_gittinsAnalyticFormula {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ h φ η : ℝ → ℝ} {σ α α₀ β k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : τ ∈ posStoppingTimes ℱ P α) :
    gittinsStoppingRatio P α h (diffusionArmProcess μ σ W x) τ ≤
      gittinsAnalyticFormula σ h φ η x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hα : 0 < α := hadm.1
  rcases mem_posStoppingTimes_iff.mp hτ with ⟨hτ_st, hτ_pos⟩
  obtain ⟨Kμ, hLip⟩ := hK.exists_lipschitzWith (hμ.differentiable one_ne_zero)
  have hlin := hK.linear_growth (hμ.differentiable one_ne_zero)
  let X := diffusionArmProcess μ σ W x
  have hX_cont := continuous_diffusionArmProcess hLip σ x hcW
  have hX_pred :=
    (stronglyAdapted_diffusionArmProcess hLip σ x hW hcW).isStronglyPredictable_of_continuous
      hX_cont
  let Mh : ℝ := max |α * k| |α * K|
  have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg _) (le_max_left _ _)
  let m := gittinsAnalyticFormula σ h φ η
  obtain ⟨C, hC0, hC_x, hC_gen⟩ := exists_generator_bound_smoothFitBarrierReg
    hσ hμ hK hadm hhom x
  have hε_ineq : ∀ ε : ℝ, 0 < ε →
      ∫ ω, stoppedDiscountedReward α h X τ ω ∂P -
        (m x + C * ε / α) * (1 - ∫ ω, discountedStop α τ ω ∂P) ≤ C * ε := fun ε hε ↦ by
    let V := smoothFitBarrierReg σ h φ η x ε
    have hV_cd : ContDiff ℝ 2 V := contDiff_smoothFitBarrierReg hσ hμ hK hadm hhom x hε
    have hV_nn : ∀ y, 0 ≤ V y := smoothFitBarrierReg_nonneg hσ hμ hK hadm hhom x hε
    obtain ⟨B₀, hB₀_bd⟩ := exists_c2_bound_smoothFitBarrierReg hσ hμ hK hadm hhom x hε
    have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀_bd 0).1
    have hnegV_bd : ∀ y, |(-V) y| ≤ B₀ ∧ |deriv (-V) y| ≤ B₀ ∧ |deriv (deriv (-V)) y| ≤ B₀ :=
      fun y ↦ by
        have hd1 : deriv (-V) = fun z ↦ -deriv V z :=
          funext fun z ↦ (hV_cd.differentiable two_ne_zero z).hasDerivAt.neg.deriv
        have hd2 : deriv (deriv (-V)) y = -deriv (deriv V) y := by
          rw [hd1]; exact (hV_cd.differentiable_deriv_two y).hasDerivAt.neg.deriv
        refine ⟨?_, ?_, ?_⟩
        · simpa only [Pi.neg_apply, abs_neg] using (hB₀_bd y).1
        · simpa only [hd1, abs_neg] using (hB₀_bd y).2.1
        · simpa only [hd2, abs_neg] using (hB₀_bd y).2.2
    let cε : ℝ := α * m x + C * ε
    let g₁ : ℝ → ℝ := fun y ↦ 1 * h y + (-cε)
    have hg₁_cont : Continuous g₁ := (continuous_const.mul hadm.continuous).add continuous_const
    let Mg₁ : ℝ := Mh + |cε|
    have hMg₁_nn : 0 ≤ Mg₁ := add_nonneg hMh0 (abs_nonneg _)
    have hg₁_bd : ∀ y, |g₁ y| ≤ Mg₁ := fun y ↦
      (abs_add_le _ _).trans (add_le_add (by rw [one_mul]; exact hadm.abs_le y) (by simp))
    obtain ⟨-, -, htend_g1⟩ := tendsto_expectation_stopped_integral (P := P)
      hα hX_pred hX_cont hτ_st hg₁_cont hMg₁_nn hg₁_bd
    have hn_bound : ∀ n : ℕ, ∫ ω, (∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-α * s) * g₁ (X s.toNNReal ω)
        else 0) ∂P ≤ C * ε := fun n ↦ by
      have hdyn_le := expectation_stopped_Ioc_le_of_le_generator (F := -V) hα hLip hlin hW hcW
        hV_cd.neg hB₀_nn hnegV_bd hg₁_cont hMg₁_nn hg₁_bd hτ_st
        (fun ω t _ ↦ by
          rw [discountedGenerator_neg]
          dsimp only [g₁, cε, m]
          linarith [hC_gen ε hε (X t ω)]) n
      have hterm_le : ∫ ω, Real.exp (-α *
            (((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) *
          (-V) (diffusionArmProcess μ σ W x
            ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD (0 : ℝ≥0)) ω) ∂P ≤ 0 :=
        integral_nonpos fun ω ↦
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr (hV_nn _))
      have hVx : V x ≤ C * ε := hC_x ε hε
      dsimp only [Pi.neg_apply] at hdyn_le hterm_le
      linarith
    have hinf := le_of_tendsto htend_g1 (Eventually.of_forall hn_bound)
    have haff :=
      (expectation_stopped_affine_eq (σ := σ) (x := x) hLip hW hcW hadm hτ_st 1 (-cε)).2
    dsimp only [g₁] at hinf
    rw [haff] at hinf
    have heq : 1 * ∫ ω, stoppedDiscountedReward α h X τ ω ∂P +
          (-cε / α) * (1 - ∫ ω, discountedStop α τ ω ∂P) =
        ∫ ω, stoppedDiscountedReward α h X τ ω ∂P -
          (m x + C * ε / α) * (1 - ∫ ω, discountedStop α τ ω ∂P) := by
      dsimp only [cε]
      field_simp [hα.ne']
      ring
    dsimp only [X] at heq ⊢
    linarith
  have hlimit :
      ∫ ω, stoppedDiscountedReward α h X τ ω ∂P -
        m x * (1 - ∫ ω, discountedStop α τ ω ∂P) ≤ 0 := by
    refine le_zero_of_forall_pos_le_mul (M := C * (1 - ∫ ω, discountedStop α τ ω ∂P) / α + C)
      (add_nonneg (div_nonneg (mul_nonneg hC0 hτ_pos.le) hα.le) hC0) fun ε hε ↦ ?_
    have h1 := hε_ineq ε hε
    linarith [show (m x + C * ε / α) * (1 - ∫ ω, discountedStop α τ ω ∂P) =
        m x * (1 - ∫ ω, discountedStop α τ ω ∂P) +
          (C * (1 - ∫ ω, discountedStop α τ ω ∂P) / α) * ε by ring]
  rw [gittinsStoppingRatio_apply]
  exact (div_le_iff₀ hτ_pos).mpr (by linarith)

private lemma bddAbove_gittinsStoppingRatio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h φ η : ℝ → ℝ}
    {σ α α₀ β k K : ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    BddAbove (gittinsStoppingRatio P α h (diffusionArmProcess μ σ W x) ''
      posStoppingTimes ℱ P α) := by
  refine ⟨gittinsAnalyticFormula σ h φ η x, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact gittinsStoppingRatio_le_gittinsAnalyticFormula hW hcW hσ hμ hK hadm hhom x hτ

private lemma diffusionGittinsIndex_le_gittinsAnalyticFormula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h φ η : ℝ → ℝ}
    {σ α α₀ β k K : ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    diffusionGittinsIndex ℱ W P μ σ α h x ≤ gittinsAnalyticFormula σ h φ η x := by
  rw [diffusionGittinsIndex_apply, gittinsIndex_def]
  refine csSup_le ((posStoppingTimes_nonempty ℱ P α).image _) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact gittinsStoppingRatio_le_gittinsAnalyticFormula hW hcW hσ hμ hK hadm hhom x hτ

end UpperBound

/-! ### 3. Lower bound: `gittinsAnalyticFormula ≤ diffusionGittinsIndex` -/

section LowerBound

private lemma exists_lt_add_of_deriv_pos {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : DifferentiableAt ℝ f x₀) (hd : 0 < deriv f x₀) :
    ∀ b > 0, ∃ t ∈ Ioo 0 b, f x₀ < f (x₀ + t) := fun _ hb ↦ by
  obtain ⟨t, ht_sl, ht_m⟩ := ((hf.hasDerivAt.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds hd)).and (Ioo_mem_nhdsGT hb)).exists
  rw [smul_eq_mul] at ht_sl
  exact ⟨t, ht_m, by linarith [pos_of_mul_pos_right ht_sl (inv_nonneg.mpr ht_m.1.le)]⟩

private lemma abs_deriv_phi_antitone {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β : ℝ} {φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    Antitone (fun z ↦ |deriv φ z|) := by
  obtain ⟨c₁, _, hc₁, _, hφ0, _, hhom_s⟩ := exists_pos_scale_signs hα hhom
  let φs : ℝ → ℝ := fun y ↦ c₁ * φ y
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom_s
  have hφ := hhom_s.phi_pos_and_deriv_neg hσ hα hφ0
  have hcd_dφ1 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φs from hiff.1)).2.2
  have hdφ_cd : ContDiff ℝ 2 (deriv φs) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hcd_dφ1.differentiable one_ne_zero, by simp, ?_⟩
    rw [funext (discountedGenerator_eq_zero_deriv2 hσ hiff.2.2.1)]
    exact (contDiff_const.mul (hiff.1.of_le one_le_two)).sub
      (((contDiff_const.mul hμ).div_const _).mul hcd_dφ1)
  let ψ : ℝ → ℝ := fun y ↦ -deriv φs y
  have hψ_pos : ∀ y, 0 < ψ y := fun y ↦ by dsimp [ψ]; linarith [(hφ y).2]
  have hψ_gen : ∀ y, discountedGenerator σ μ α ψ y = -deriv μ y * ψ y := fun y ↦ by
    have hd_rhs : HasDerivAt (fun t ↦ (2 * α / σ ^ 2) * φs t - (2 * μ t / σ ^ 2) * deriv φs t)
        ((2 * α / σ ^ 2) * deriv φs y - ((2 * deriv μ y / σ ^ 2) * deriv φs y +
          (2 * μ y / σ ^ 2) * deriv (deriv φs) y)) y :=
      ((hiff.1.differentiable two_ne_zero y).hasDerivAt.const_mul _).sub
        ((((hμ.differentiable one_ne_zero y).hasDerivAt.const_mul 2).div_const (σ ^ 2)).mul
          (hdφ_cd.differentiable two_ne_zero y).hasDerivAt)
    have hdψ1 : ∀ t, deriv ψ t = -deriv (deriv φs) t := fun t ↦
      (hdφ_cd.differentiable two_ne_zero t).hasDerivAt.neg.deriv
    have hfun : deriv (deriv φs) =
        fun t ↦ (2 * α / σ ^ 2) * φs t - (2 * μ t / σ ^ 2) * deriv φs t :=
      funext (discountedGenerator_eq_zero_deriv2 hσ hiff.2.2.1)
    have hdψ2 : deriv (deriv ψ) y = -deriv (deriv (deriv φs)) y := by
      rw [show deriv ψ = fun t ↦ -deriv (deriv φs) t from funext hdψ1]
      exact (hdφ_cd.differentiable_deriv_two y).hasDerivAt.neg.deriv
    rw [discountedGenerator_apply, hdψ2, hdψ1 y, hfun, hd_rhs.deriv, hfun]
    dsimp [ψ]; field_simp [pow_ne_zero 2 hσ.ne']; ring
  have hψ_deriv_nonpos : ∀ x₀, deriv ψ x₀ ≤ 0 := fun x₀ ↦ by
    by_contra! hd_pos
    obtain ⟨t, ht_in, hψ_inc⟩ := exists_lt_add_of_deriv_pos
      (hdφ_cd.neg.differentiable two_ne_zero x₀) hd_pos 1 zero_lt_one
    have hψ_ge : ∀ R ≥ x₀ + t, ψ (x₀ + t) ≤ ψ R := fun R hR ↦ by
      obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn
        ⟨x₀, left_mem_Icc.mpr (by linarith [ht_in.1])⟩ hdφ_cd.neg.continuous.continuousOn
      have hlo : x₀ < xm := lt_of_le_of_ne hxm.1 fun he ↦ by
        subst he; exact hψ_inc.not_ge (hmax ⟨by linarith [ht_in.1], hR⟩)
      obtain rfl : xm = R := by
        by_contra hne
        have hlt0 := discountedGenerator_lt_zero_of_isLocalMax (σ := σ) (μ := μ) hK.1 hdφ_cd.neg
          ((hmax.of_subset Ioo_subset_Icc_self).isLocalMax
            (Ioo_mem_nhds hlo (lt_of_le_of_ne hxm.2 hne))) (hψ_pos xm)
        have hg := hψ_gen xm; rw [discountedGenerator_apply] at hlt0 hg
        nlinarith [(hK.2.2 xm).1, hψ_pos xm]
      exact hmax ⟨by linarith [ht_in.1], hR⟩
    let c := ψ (x₀ + t); let R := (x₀ + t) + (φs (x₀ + t) + 1) / c
    have hc_pos : 0 < c := hψ_pos (x₀ + t)
    have hxR : x₀ + t ≤ R :=
      le_add_of_nonneg_right (div_pos (by linarith [(hφ (x₀ + t)).1]) hc_pos).le
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hiff.1.differentiable two_ne_zero y).hasDerivAt)
      ((hiff.1.continuous_deriv one_le_two).intervalIntegrable (x₀ + t) R)
    have hint_le := intervalIntegral.integral_mono_on hxR
      ((hiff.1.continuous_deriv one_le_two).intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ -c) volume (x₀ + t) R)
      fun y hy ↦ by have h1 : c ≤ ψ y := hψ_ge y hy.1; dsimp [ψ] at h1; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmul : (R - (x₀ + t)) * (-c) = -(φs (x₀ + t) + 1) := by
      dsimp [R]; field_simp [hc_pos.ne']; ring
    linarith [(hφ R).1, hint_eq, hint_le, hmul]
  have hψ_anti : Antitone ψ :=
    antitone_of_deriv_nonpos (hdφ_cd.neg.differentiable two_ne_zero) hψ_deriv_nonpos
  intro x y hxy
  have hle : ψ y ≤ ψ x := hψ_anti hxy
  have hsc : ∀ z, |deriv φs z| = |c₁| * |deriv φ z| := fun z ↦ by
    dsimp [φs]; rw [deriv_const_mul_field, abs_mul]
  have hψ_abs : ∀ z, ψ z = |deriv φs z| := fun z ↦ by rw [abs_of_neg (hφ z).2]
  rw [hψ_abs x, hψ_abs y, hsc x, hsc y] at hle
  exact le_of_mul_le_mul_left hle (abs_pos.mpr hc₁)

private lemma hasDerivAt_avg_of_ftc {F G : ℝ → ℝ} {ε : ℝ} (hF : Continuous F)
    (hftc : ∀ y, ∫ u in (0 : ℝ)..ε, G (y + u) = F (y + ε) - F y) (y : ℝ) :
    HasDerivAt (fun t ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, F (t + u))
      (ε⁻¹ * ∫ u in (0 : ℝ)..ε, G (y + u)) y := by
  have heq : (fun t ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, F (t + u)) =
      fun t ↦ ε⁻¹ * ((∫ z in (0 : ℝ)..(t + ε), F z) - ∫ z in (0 : ℝ)..t, F z) := funext fun t ↦ by
    rw [intervalIntegral.integral_comp_add_left F t, add_zero]
    congr 1
    exact (intervalIntegral.integral_interval_sub_left
      (hF.intervalIntegrable 0 (t + ε)) (hF.intervalIntegrable 0 t)).symm
  rw [heq, hftc y]
  exact (((hF.integral_hasStrictDerivAt 0 (y + ε)).hasDerivAt.comp_add_const y ε).sub
    (hF.integral_hasStrictDerivAt 0 y).hasDerivAt).const_mul ε⁻¹

private lemma exists_generator_lower_bound_smoothFitBarrierReg {σ : ℝ} {μ : ℝ → ℝ}
    {α α₀ β k K : ℝ} {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (a : ℝ) :
    ∃ C_a ≥ 0, ∀ ε > 0, ∀ y ≥ a,
      -C_a * ε ≤ discountedGenerator σ μ α (smoothFitBarrierReg σ h φ η a ε) y +
        h y - α * gittinsAnalyticFormula σ h φ η a := by
  have hα : 0 < α := hadm.1
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  obtain ⟨hp_cd, -, hp_gen, -⟩ := resolventSolution_isBounded_and_solves hσ hadm hhom
  let p := resolventSolution σ h φ η; let m := gittinsAnalyticFormula σ h φ η
  let c := deriv p a / deriv φ a; let Wa : ℝ → ℝ := fun z ↦ p z - m a - c * φ z
  have hWa_cd : ContDiff ℝ 2 Wa := (hp_cd.sub contDiff_const).sub (contDiff_const.mul hiff.1)
  have hWa_d1 : Continuous (deriv Wa) := hWa_cd.continuous_deriv one_le_two
  have hWa_d2 : Continuous (deriv (deriv Wa)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Wa from hWa_cd)).2.2.continuous_deriv
      le_rfl
  have hWa_gen : ∀ z, discountedGenerator σ μ α Wa z = -h z + α * m a := fun z ↦ by
    rw [show Wa = (fun t ↦ p t - m a) - fun t ↦ c * φ t from rfl,
      discountedGenerator_sub (hp_cd.sub contDiff_const) (contDiff_const.mul hiff.1) z,
      show (fun t ↦ p t - m a) = p - fun _ ↦ m a from rfl,
      discountedGenerator_sub hp_cd contDiff_const z, discountedGenerator_const_mul,
      discountedGenerator_const, hp_gen z, hiff.2.2.1 z]
    ring
  obtain ⟨Mdp, hMdp0, hMdp⟩ := deriv_resolventSolution_abs_le hσ hμ hK hadm hhom
  have hφ_anti := abs_deriv_phi_antitone hσ hα hμ hK hhom
  let BdV : ℝ := Mdp + |c| * |deriv φ a|
  have hBdV0 : 0 ≤ BdV := add_nonneg hMdp0 (mul_nonneg (abs_nonneg c) (abs_nonneg _))
  have hWa_deriv_bd : ∀ z ≥ a, |deriv Wa z| ≤ BdV := fun z hz ↦ by
    have hd : deriv Wa z = deriv p z - c * deriv φ z :=
      ((((hp_cd.differentiable two_ne_zero z).hasDerivAt.sub (hasDerivAt_const z (m a))).sub
        ((hiff.1.differentiable two_ne_zero z).hasDerivAt.const_mul c)).congr_deriv
        (by ring)).deriv
    rw [hd]
    calc |deriv p z - c * deriv φ z| ≤ |deriv p z| + |c * deriv φ z| := abs_sub _ _
      _ = |deriv p z| + |c| * |deriv φ z| := by rw [abs_mul]
      _ ≤ Mdp + |c| * |deriv φ a| :=
          add_le_add (hMdp z) (mul_le_mul_of_nonneg_left (hφ_anti hz) (abs_nonneg c))
  obtain ⟨Lμ, hLipμ⟩ := hK.exists_lipschitzWith (hμ.differentiable one_ne_zero)
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hadm.2.2.2.2.2.1
  let Mdh : ℝ := max M 0
  have hMdh0 : 0 ≤ Mdh := le_max_right _ _
  have hMdh : ∀ z, |deriv h z| ≤ Mdh := fun z ↦
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨z, rfl⟩ : |deriv h z| ≤ M).trans
      (le_max_left _ _)
  let Ca : ℝ := (Lμ : ℝ) * BdV + Mdh
  refine ⟨Ca, by dsimp [Ca]; positivity, fun ε hε y hy ↦ ?_⟩
  let V := smoothFitBarrierReg σ h φ η a ε
  let Wae : ℝ → ℝ := fun z ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, Wa (z + u)
  have hV_cd : ContDiff ℝ 2 V := contDiff_smoothFitBarrierReg hσ hμ hK hadm hhom a hε
  have hftc1 : ∀ z, ∫ u in (0 : ℝ)..ε, deriv Wa (z + u) = Wa (z + ε) - Wa z := fun z ↦ by
    rw [intervalIntegral.integral_comp_add_left (deriv Wa) z, add_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hWa_cd.differentiable two_ne_zero t).hasDerivAt)
        (hWa_d1.intervalIntegrable z (z + ε))]
  have hftc2 : ∀ z, ∫ u in (0 : ℝ)..ε, deriv (deriv Wa) (z + u) =
      deriv Wa (z + ε) - deriv Wa z := fun z ↦ by
    rw [intervalIntegral.integral_comp_add_left (deriv (deriv Wa)) z, add_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hWa_cd.differentiable_deriv_two t).hasDerivAt)
        (hWa_d2.intervalIntegrable z (z + ε))]
  have hWae_d1 : ∀ z, HasDerivAt Wae (ε⁻¹ * ∫ u in (0 : ℝ)..ε, deriv Wa (z + u)) z :=
    hasDerivAt_avg_of_ftc hWa_cd.continuous hftc1
  have hWae_d2 : ∀ z, HasDerivAt (deriv Wae)
      (ε⁻¹ * ∫ u in (0 : ℝ)..ε, deriv (deriv Wa) (z + u)) z := by
    have hfun : deriv Wae = fun z ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, deriv Wa (z + u) :=
      funext fun z ↦ (hWae_d1 z).deriv
    rw [hfun]; exact hasDerivAt_avg_of_ftc hWa_d1 hftc2
  have hWae_cd : ContDiff ℝ 2 Wae := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun z ↦ (hWae_d1 z).differentiableAt, by simp, contDiff_one_iff_deriv.mpr
      ⟨fun z ↦ (hWae_d2 z).differentiableAt, ?_⟩⟩
    rw [show deriv (deriv Wae) = fun z ↦ ε⁻¹ * (deriv Wa (z + ε) - deriv Wa z) from
      funext fun z ↦ by rw [(hWae_d2 z).deriv, hftc2 z]]
    exact continuous_const.mul ((hWa_d1.comp (continuous_id.add continuous_const)).sub hWa_d1)
  have heq_Ici : ∀ z ≥ a, V z = Wae z := fun z hz ↦ by
    dsimp only [V, Wae]
    rw [smoothFitBarrierReg_apply, intervalIntegral.integral_of_le hε.le,
      intervalIntegral.integral_of_le hε.le]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [smoothFitBarrier_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (by
      linarith [hu.1]))]
  have hderiv1_eq : ∀ z ≥ a, deriv V z = deriv Wae z := fun z hz ↦
    UniqueDiffWithinAt.eq_deriv (Ici z) (uniqueDiffWithinAt_Ici z)
      ((hV_cd.differentiable two_ne_zero z).hasDerivAt.hasDerivWithinAt (s := Ici z))
      (((hWae_cd.differentiable two_ne_zero z).hasDerivAt.hasDerivWithinAt (s := Ici z)).congr
        (fun t ht ↦ heq_Ici t (hz.trans (mem_Ici.mp ht))) (heq_Ici z hz))
  have hderiv2_eq : deriv (deriv V) y = deriv (deriv Wae) y :=
    UniqueDiffWithinAt.eq_deriv (Ici y) (uniqueDiffWithinAt_Ici y)
      ((hV_cd.differentiable_deriv_two y).hasDerivAt.hasDerivWithinAt (s := Ici y))
      (((hWae_cd.differentiable_deriv_two y).hasDerivAt.hasDerivWithinAt (s := Ici y)).congr
        (fun t ht ↦ hderiv1_eq t (hy.trans (mem_Ici.mp ht))) (hderiv1_eq y hy))
  have hgen_eq : discountedGenerator σ μ α V y = discountedGenerator σ μ α Wae y := by
    rw [discountedGenerator_apply, discountedGenerator_apply, hderiv2_eq, hderiv1_eq y hy,
      heq_Ici y hy]
  rw [hgen_eq, discountedGenerator_apply, (hWae_d2 y).deriv, (hWae_d1 y).deriv]
  dsimp only [Wae]
  let F : ℝ → ℝ := fun u ↦ (σ ^ 2 / 2) * deriv (deriv Wa) (y + u) +
    μ (y + u) * deriv Wa (y + u) - α * Wa (y + u) + h (y + u) - α * m a
  let G : ℝ → ℝ := fun u ↦ (μ y - μ (y + u)) * deriv Wa (y + u) + (h y - h (y + u))
  have hF_zero : ∀ u, F u = 0 := fun u ↦ by
    have h1 := hWa_gen (y + u); rw [discountedGenerator_apply] at h1; dsimp only [F]; linarith
  have hG_ge : ∀ u ∈ Icc (0 : ℝ) ε, -Ca * ε ≤ G u := fun u hu ↦ by
    have hμd : |μ y - μ (y + u)| ≤ (Lμ : ℝ) * ε := by
      have h1 := hLipμ.dist_le_mul y (y + u)
      rw [Real.dist_eq, Real.dist_eq, show y - (y + u) = -u by ring, abs_neg,
        abs_of_nonneg hu.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hu.2 Lμ.coe_nonneg)
    have hhd : |h y - h (y + u)| ≤ Mdh * ε := by
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hadm.2.2.2.1 z)
        (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hMdh z) convex_univ (mem_univ y)
        (mem_univ (y + u))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (by linarith [hu.1] : y ≤ y + u)),
        add_sub_cancel_left] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hu.2 hMdh0)
    have hWa_u : |deriv Wa (y + u)| ≤ BdV := hWa_deriv_bd (y + u) (by linarith [hu.1])
    have hG_abs : |G u| ≤ Ca * ε := by
      calc |G u| ≤ |(μ y - μ (y + u)) * deriv Wa (y + u)| + |h y - h (y + u)| := abs_add_le _ _
        _ ≤ ((Lμ : ℝ) * ε) * BdV + Mdh * ε := by rw [abs_mul]; gcongr
        _ = Ca * ε := by dsimp [Ca]; ring
    linarith [(abs_le.mp hG_abs).1]
  have hadd : Continuous (fun u : ℝ ↦ y + u) := continuous_const.add continuous_id
  have hd2i : IntervalIntegrable (fun u ↦ (σ ^ 2 / 2) * deriv (deriv Wa) (y + u)) volume 0 ε :=
    (continuous_const.mul (hWa_d2.comp hadd)).intervalIntegrable 0 ε
  have hdVi : IntervalIntegrable (fun u ↦ deriv Wa (y + u)) volume 0 ε :=
    (hWa_d1.comp hadd).intervalIntegrable 0 ε
  have hVi : IntervalIntegrable (fun u ↦ Wa (y + u)) volume 0 ε :=
    (hWa_cd.continuous.comp hadd).intervalIntegrable 0 ε
  have hGi : IntervalIntegrable G volume 0 ε :=
    (((continuous_const.sub (hLipμ.continuous.comp hadd)).mul (hWa_d1.comp hadd)).add
      (continuous_const.sub (hadm.continuous.comp hadd))).intervalIntegrable 0 ε
  have hFG : (fun u ↦ F u + G u) = fun u ↦ (σ ^ 2 / 2) * deriv (deriv Wa) (y + u) +
      (μ y * deriv Wa (y + u) - α * Wa (y + u) + (h y - α * m a)) :=
    funext fun u ↦ by dsimp [F, G]; ring
  have havg : ε⁻¹ * ∫ u in (0 : ℝ)..ε, G u =
      (σ ^ 2 / 2) * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, deriv (deriv Wa) (y + u)) +
        μ y * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, deriv Wa (y + u)) -
        α * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, Wa (y + u)) + h y - α * m a := by
    have h0 : ∫ u in (0 : ℝ)..ε, G u = ∫ u in (0 : ℝ)..ε, (F u + G u) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [hF_zero u, zero_add]
    rw [h0, hFG, intervalIntegral.integral_add hd2i (((hdVi.const_mul _).sub
        (hVi.const_mul _)).add (intervalIntegrable_const (μ := volume))),
      intervalIntegral.integral_add ((hdVi.const_mul _).sub (hVi.const_mul _))
        (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_sub (hdVi.const_mul _) (hVi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    field_simp [hε.ne']; ring
  rw [← havg]
  have hlb := intervalIntegral.integral_mono_on hε.le
    (intervalIntegrable_const (μ := volume) (c := -Ca * ε)) hGi hG_ge
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlb
  calc -Ca * ε = ε⁻¹ * (ε * (-Ca * ε)) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * ∫ u in (0 : ℝ)..ε, G u := mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hε.le)

private lemma hittingAfter_Iic_properties {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ : ℝ → ℝ} {Kμ : ℝ≥0}
    (hLip : LipschitzWith Kμ μ) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (σ : ℝ) {α a x : ℝ} (hax : a < x) (hα : 0 < α) :
    let X := diffusionArmProcess μ σ W x
    let τa := hittingAfter X (Iic a) 0
    τa ∈ posStoppingTimes ℱ P α ∧
      (∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τa ω → a ≤ X t ω) ∧
      (∀ ω (u : ℝ≥0), τa ω = (u : WithTop ℝ≥0) → X u ω = a) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := diffusionArmProcess μ σ W x; let τa := hittingAfter X (Iic a) 0
  have hX_sa := stronglyAdapted_diffusionArmProcess hLip σ x hW hcW
  have hX_cont := continuous_diffusionArmProcess hLip σ x hcW
  have hτ_st : IsStoppingTime ℱ τa :=
    hX_sa.adapted.isStoppingTime_hittingAfter_of_isClosed hX_cont isClosed_Iic 0
  have hτ_pos : ∀ ω, (0 : WithTop ℝ≥0) < τa ω := fun ω ↦ by
    by_contra! hle
    have h0 : τa ω = 0 := le_antisymm hle (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)
    obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Iic.exists_hittingAfter_eq (hX_cont ω)
      (show τa ω ≠ ⊤ from by rw [h0]; exact WithTop.coe_ne_top)
    have hXa : X 0 ω ≤ a := WithTop.coe_injective (hu_eq.symm.trans h0) ▸ hu_mem
    rw [show X 0 ω = x from diffusionArmProcess_zero μ σ W x ω] at hXa; linarith
  have hτ_mem : τa ∈ posStoppingTimes ℱ P α := by
    refine mem_posStoppingTimes_iff.mpr ⟨hτ_st, ?_⟩
    have hpos : ∀ ω, 0 < 1 - discountedStop α τa ω := fun ω ↦ by
      cases h : τa ω with
      | top => simp [discountedStop_top α τa h]
      | coe u =>
        rw [discountedStop_coe α τa h]
        have hu_pos : 0 < (u : ℝ) := by
          have := hτ_pos ω; rwa [h, ← WithTop.coe_zero, WithTop.coe_lt_coe] at this
        linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -α * (u : ℝ) < 0)]
    have hpos_int : 0 < ∫ ω, (1 - discountedStop α τa ω) ∂P := by
      have hsupp : Function.support (fun ω ↦ 1 - discountedStop α τa ω) = univ :=
        eq_univ_of_forall fun ω ↦ (hpos ω).ne'
      rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le)
          ((integrable_const 1).sub (integrable_discountedStop hα.le hτ_st)), hsupp,
        measure_univ]
      exact zero_lt_one
    rwa [integral_sub (integrable_const 1) (integrable_discountedStop hα.le hτ_st),
      integral_const, smul_eq_mul, probReal_univ, mul_one] at hpos_int
  have hge : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τa ω → a ≤ X t ω := fun ω t ht ↦ by
    by_contra! hlt
    obtain ⟨u, hu_mem, hua⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t)
      (hX_cont ω).continuousOn ⟨hlt.le, by
        rw [diffusionArmProcess_zero μ σ W x ω]; exact hax.le⟩
    have hut : u < t := lt_of_le_of_ne hu_mem.2 fun heq ↦ by subst heq; linarith
    have hle_τ := (isClosed_Iic.hittingAfter_le_iff (hX_cont ω)).mpr
      ⟨u, ⟨hu_mem.1, le_rfl⟩, hua.le⟩
    exact hut.not_ge (WithTop.coe_le_coe.mp (ht.trans hle_τ))
  have heq_hit : ∀ ω (u : ℝ≥0), τa ω = (u : WithTop ℝ≥0) → X u ω = a := fun ω u hu ↦ by
    obtain ⟨v, hv_eq, _, hv_mem⟩ := isClosed_Iic.exists_hittingAfter_eq (hX_cont ω)
      (show τa ω ≠ ⊤ from by rw [hu]; exact WithTop.coe_ne_top)
    exact le_antisymm (WithTop.coe_injective (hu.symm.trans hv_eq) ▸ hv_mem)
      (hge ω u (le_of_eq hu.symm))
  exact ⟨hτ_mem, hge, heq_hit⟩

private lemma gittinsAnalyticFormula_le_diffusionGittinsIndex_of_lt {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ h φ η : ℝ → ℝ} {σ α α₀ β k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) {a x : ℝ} (hax : a < x) :
    gittinsAnalyticFormula σ h φ η a ≤ diffusionGittinsIndex ℱ W P μ σ α h x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hα : 0 < α := hadm.1
  obtain ⟨Kμ, hLip⟩ := hK.exists_lipschitzWith (hμ.differentiable one_ne_zero)
  have hlin := hK.linear_growth (hμ.differentiable one_ne_zero)
  let X := diffusionArmProcess μ σ W x
  let τa := hittingAfter X (Iic a) 0
  obtain ⟨hτ_mem, hge, heq_hit⟩ := hittingAfter_Iic_properties hLip hW hcW σ hax hα
  rcases mem_posStoppingTimes_iff.mp hτ_mem with ⟨hτ_st, hτ_pos⟩
  have hX_cont := continuous_diffusionArmProcess hLip σ x hcW
  have hX_pred :=
    (stronglyAdapted_diffusionArmProcess hLip σ x hW hcW).isStronglyPredictable_of_continuous
      hX_cont
  let Mh : ℝ := max |α * k| |α * K|
  have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg _) (le_max_left _ _)
  let m := gittinsAnalyticFormula σ h φ η
  obtain ⟨C, hC0, hC_a, _⟩ := exists_generator_bound_smoothFitBarrierReg hσ hμ hK hadm hhom a
  obtain ⟨Ca, hCa0, hCa_gen⟩ := exists_generator_lower_bound_smoothFitBarrierReg
    hσ hμ hK hadm hhom a
  have hε_ineq : ∀ ε : ℝ, 0 < ε →
      (m a - Ca * ε / α) * (1 - ∫ ω, discountedStop α τa ω ∂P) -
        ∫ ω, stoppedDiscountedReward α h X τa ω ∂P ≤ C * ε := fun ε hε ↦ by
    let V := smoothFitBarrierReg σ h φ η a ε
    have hV_cd : ContDiff ℝ 2 V := contDiff_smoothFitBarrierReg hσ hμ hK hadm hhom a hε
    have hV_nn : ∀ y, 0 ≤ V y := smoothFitBarrierReg_nonneg hσ hμ hK hadm hhom a hε
    obtain ⟨B₀, hB₀_bd⟩ := exists_c2_bound_smoothFitBarrierReg hσ hμ hK hadm hhom a hε
    have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀_bd 0).1
    let cε : ℝ := α * m a - Ca * ε
    let g₂ : ℝ → ℝ := fun y ↦ (-1) * h y + cε
    have hg₂_cont : Continuous g₂ := (continuous_const.mul hadm.continuous).add continuous_const
    let Mg₂ : ℝ := Mh + |cε|
    have hMg₂_nn : 0 ≤ Mg₂ := add_nonneg hMh0 (abs_nonneg _)
    have hg₂_bd : ∀ y, |g₂ y| ≤ Mg₂ := fun y ↦
      (abs_add_le _ _).trans
        (add_le_add (by rw [neg_one_mul, abs_neg]; exact hadm.abs_le y) le_rfl)
    obtain ⟨-, -, htend_g2⟩ := tendsto_expectation_stopped_integral (P := P)
      hα hX_pred hX_cont hτ_st hg₂_cont hMg₂_nn hg₂_bd
    let T_n : ℕ → Ω → ℝ := fun n ω ↦
      Real.exp (-α *
          (((min ((n : ℝ≥0) : WithTop ℝ≥0) (τa ω)).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) *
        V (X ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τa ω)).untopD (0 : ℝ≥0)) ω)
    have hT_meas : ∀ n : ℕ, Measurable (T_n n) := fun n ↦ by
      let uτ : Ω → ℝ≥0 := fun ω ↦ (min ((n : ℝ≥0) : WithTop ℝ≥0) (τa ω)).untopD (0 : ℝ≥0)
      have huτ_meas : Measurable uτ :=
        measurable_untopD_zero.comp (measurable_const.min hτ_st.measurable')
      exact ((Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe)).measurable.comp huτ_meas).mul
        ((hV_cd.continuous.comp_stronglyMeasurable
          (hX_pred.mono ℱ.predictable_le_prod)).measurable.comp (huτ_meas.prodMk measurable_id))
    have hT_bd : ∀ n : ℕ, ∀ ω, ‖T_n n ω‖ ≤ B₀ := fun n ω ↦ by
      dsimp only [T_n]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α *
            (((min ((n : ℝ≥0) : WithTop ℝ≥0) (τa ω)).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          nlinarith [hα, NNReal.coe_nonneg
            ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τa ω)).untopD (0 : ℝ≥0))])
      calc Real.exp (-α * _) * |V _| ≤ 1 * B₀ :=
            mul_le_mul hexp (by dsimp only [V]; exact (hB₀_bd _).1) (abs_nonneg _) zero_le_one
        _ = B₀ := one_mul B₀
    have hT_pt : ∀ ω, Tendsto (fun n : ℕ ↦ T_n n ω) atTop
        (𝓝 (discountedStop α τa ω * V a)) := fun ω ↦ by
      cases hτw : τa ω with
      | top =>
        rw [discountedStop_top α τa hτw, zero_mul]
        have heq_T : ∀ n : ℕ, T_n n ω = Real.exp (-α * (n : ℝ)) * V (X n ω) := fun n ↦ by
          dsimp only [T_n]
          rw [hτw, min_eq_left le_top, WithTop.untopD_coe, NNReal.coe_natCast]
        simp_rw [heq_T]
        have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ)) * B₀) atTop (𝓝 0) := by
          have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp <|
              (tendsto_neg_atTop_atBot.comp
                (tendsto_natCast_atTop_atTop.const_mul_atTop hα)).congr fun n ↦ by simp [neg_mul]
          simpa [zero_mul] using hexp0.mul_const B₀
        exact squeeze_zero_norm (fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (by dsimp only [V]; exact (hB₀_bd _).1) (Real.exp_pos _).le) hlim
      | coe u =>
        rw [discountedStop_coe α τa hτw]
        obtain ⟨N, hN⟩ := exists_nat_ge (u : ℝ)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hun : u ≤ (n : ℝ≥0) := hN.trans (Nat.cast_le.mpr hn)
        have hmin : min ((n : ℝ≥0) : WithTop ℝ≥0) (τa ω) = (u : WithTop ℝ≥0) := by
          rw [hτw, ← WithTop.coe_min, min_eq_right hun]
        dsimp only [T_n, X]; rw [hmin, WithTop.untopD_coe, heq_hit ω u hτw]
    have htend_T : Tendsto (fun n : ℕ ↦ ∫ ω, T_n n ω ∂P) atTop
        (𝓝 (∫ ω, discountedStop α τa ω * V a ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ B₀)
        (fun n ↦ (hT_meas n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ .of_forall fun ω ↦ hT_bd n ω) (.of_forall hT_pt)
    have hn_bound : ∀ n : ℕ, ∫ ω, (∫ s in Ioc (0 : ℝ) (n : ℝ),
        if (s.toNNReal : WithTop ℝ≥0) ≤ τa ω then
          Real.exp (-α * s) * g₂ (X s.toNNReal ω)
        else 0) ∂P ≤ ∫ ω, T_n n ω ∂P := fun n ↦ by
      have hdyn_le := expectation_stopped_Ioc_le_of_le_generator (F := V) hα hLip hlin hW hcW
        hV_cd hB₀_nn hB₀_bd hg₂_cont hMg₂_nn hg₂_bd hτ_st
        (fun ω t ht ↦ by
          dsimp only [g₂, cε, m]
          linarith [hCa_gen ε hε (X t ω) (hge ω t ht)]) n
      have hVx_nn : 0 ≤ V x := hV_nn x
      dsimp only [T_n, X]; linarith
    have hinf := le_of_tendsto_of_tendsto' htend_g2 htend_T hn_bound
    have haff := (expectation_stopped_affine_eq (σ := σ) (x := x) hLip hW hcW hadm hτ_st
      (-1) cε).2
    dsimp only [g₂] at hinf
    rw [haff] at hinf
    have hT_le : ∫ ω, discountedStop α τa ω * V a ∂P ≤ C * ε := by
      rw [integral_mul_const]
      have hds_int : ∫ ω, discountedStop α τa ω ∂P ≤ 1 := by
        have h1 : ∫ ω, discountedStop α τa ω ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
          integral_mono (integrable_discountedStop hα.le hτ_st) (integrable_const 1)
            (fun ω ↦ discountedStop_le_one hα.le τa ω)
        simpa [integral_const, probReal_univ] using h1
      calc (∫ ω, discountedStop α τa ω ∂P) * V a ≤ 1 * V a :=
            mul_le_mul_of_nonneg_right hds_int (hV_nn a)
        _ = V a := one_mul _
        _ ≤ C * ε := hC_a ε hε
    have heq : (-1) * ∫ ω, stoppedDiscountedReward α h X τa ω ∂P +
          (cε / α) * (1 - ∫ ω, discountedStop α τa ω ∂P) =
        (m a - Ca * ε / α) * (1 - ∫ ω, discountedStop α τa ω ∂P) -
          ∫ ω, stoppedDiscountedReward α h X τa ω ∂P := by
      dsimp only [cε]; field_simp [hα.ne']; ring
    dsimp only [X, τa] at heq hT_le ⊢
    linarith
  have hlimit :
      m a * (1 - ∫ ω, discountedStop α τa ω ∂P) -
        ∫ ω, stoppedDiscountedReward α h X τa ω ∂P ≤ 0 := by
    refine le_zero_of_forall_pos_le_mul (M := Ca * (1 - ∫ ω, discountedStop α τa ω ∂P) / α + C)
      (add_nonneg (div_nonneg (mul_nonneg hCa0 hτ_pos.le) hα.le) hC0) fun ε hε ↦ ?_
    have h1 := hε_ineq ε hε
    linarith [show (m a - Ca * ε / α) * (1 - ∫ ω, discountedStop α τa ω ∂P) =
        m a * (1 - ∫ ω, discountedStop α τa ω ∂P) -
          (Ca * (1 - ∫ ω, discountedStop α τa ω ∂P) / α) * ε by ring]
  have hratio : m a ≤ gittinsStoppingRatio P α h X τa := by
    rw [gittinsStoppingRatio_apply]
    exact (le_div_iff₀ hτ_pos).mpr (by linarith)
  rw [diffusionGittinsIndex_apply, gittinsIndex_def]
  exact hratio.trans (le_csSup
    (bddAbove_gittinsStoppingRatio hW hcW hσ hμ hK hadm hhom x) ⟨τa, hτ_mem, rfl⟩)

private lemma gittinsAnalyticFormula_le_diffusionGittinsIndex {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ h φ η : ℝ → ℝ} {σ α α₀ β k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    gittinsAnalyticFormula σ h φ η x ≤ diffusionGittinsIndex ℱ W P μ σ α h x := by
  have hcont : ContinuousAt (gittinsAnalyticFormula σ h φ η) x :=
    (hasDerivAt_gittinsAnalyticFormula hσ hadm hhom x).continuousAt
  have hseq : Tendsto (fun k : ℕ ↦ x - 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
        atTop (𝓝 0))
  refine le_of_tendsto (hcont.tendsto.comp hseq) (Eventually.of_forall fun k ↦ ?_)
  exact gittinsAnalyticFormula_le_diffusionGittinsIndex_of_lt hW hcW hσ hμ hK hadm hhom
    (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])

end LowerBound

/-! ### 4. Karatzas's theorem, Wronskian identities, and Brownian motion index -/

/-- Analytic homogeneous-ODE integral representation of the diffusion Gittins index under the
Karatzas drift-derivative condition and an admissible reward structure. -/
theorem karatzas_gittins_analytic {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h φ η : ℝ → ℝ} {σ α α₀ β k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    ∀ x, diffusionGittinsIndex ℱ W P μ σ α h x = gittinsAnalyticFormula σ h φ η x := fun x ↦
  le_antisymm
    (diffusionGittinsIndex_le_gittinsAnalyticFormula hW hcW hσ hμ hK hadm hhom x)
    (gittinsAnalyticFormula_le_diffusionGittinsIndex hW hcW hσ hμ hK hadm hhom x)

/-- Existence of homogeneous boundary ODE fundamental solutions representing the diffusion
Gittins index via the upper resolvent integral formula. -/
theorem karatzas_gittins_analytic_exists {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h : ℝ → ℝ}
    {σ α α₀ β k K : ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K) :
    ∃ φ η, SatisfiesHomogeneousBoundaryODE σ μ α φ η ∧
      ∀ x, diffusionGittinsIndex ℱ W P μ σ α h x = gittinsAnalyticFormula σ h φ η x := by
  obtain ⟨φ, η, hhom, -⟩ :=
    exists_satisfiesHomogeneousBoundaryODE_of_karatzas hσ hadm.1 hμ hK
  exact ⟨φ, η, hhom, karatzas_gittins_analytic hW hcW hσ hμ hK hadm hhom⟩

/-- Karatzas Wronskian representation of the diffusion Gittins index using any bounded
twice-continuously-differentiable resolvent solution and homogeneous boundary ODE solutions. -/
theorem karatzas_gittins_wronskian {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h φ η p : ℝ → ℝ} {σ α α₀ β k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η)
    (hp_cd : ContDiff ℝ 2 p) (hp_bdd : Bornology.IsBounded (range p))
    (hp_gen : ∀ x, discountedGenerator σ μ α p x = -h x) :
    ∀ x, diffusionGittinsIndex ℱ W P μ σ α h x = gittinsWronskianFormula p φ x := by
  have hp_eq : p = resolventSolution σ h φ η :=
    (resolventSolution_unique_of_bounded hσ hμ.continuous
      (hK.linear_growth (hμ.differentiable one_ne_zero)) hadm hhom).1 p hp_cd hp_bdd hp_gen
  intro x
  rw [karatzas_gittins_analytic hW hcW hσ hμ hK hadm hhom x, hp_eq,
    (gittinsWronskianFormula_resolventSolution_eq hσ hadm hhom x).2]

/-- Karatzas Wronskian representation of the diffusion Gittins index requiring only a nontrivial
decaying homogeneous solution and a bounded twice-continuously-differentiable resolvent
solution. -/
theorem karatzas_gittins_wronskian_of_phi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h φ p : ℝ → ℝ}
    {σ α α₀ β k K : ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_gen : ∀ x, discountedGenerator σ μ α φ x = 0)
    (hφ_top : Tendsto φ atTop (𝓝 0)) (hφ_ne : φ ≠ 0)
    (hp_cd : ContDiff ℝ 2 p) (hp_bdd : Bornology.IsBounded (range p))
    (hp_gen : ∀ x, discountedGenerator σ μ α p x = -h x) :
    ∀ x, diffusionGittinsIndex ℱ W P μ σ α h x = gittinsWronskianFormula p φ x := by
  obtain ⟨φ₀, η₀, hhom₀, -⟩ :=
    exists_satisfiesHomogeneousBoundaryODE_of_karatzas hσ hadm.1 hμ hK
  obtain ⟨c, hc_eq⟩ := hhom₀.eq_const_mul_phi_of_tendsto_atTop hσ hadm.1 hμ.continuous
    hφ_cd hφ_gen hφ_top
  have hc_ne : c ≠ 0 := fun hc0 ↦ hφ_ne <| by ext y; simp [hc_eq, hc0]
  intro x
  rw [karatzas_gittins_wronskian hW hcW hσ hμ hK hadm hhom₀ hp_cd hp_bdd hp_gen x,
    hc_eq, gittinsWronskianFormula_apply, gittinsWronskianFormula_apply,
    wronskian_one_left, wronskian_one_left, wronskian_apply, wronskian_apply,
    deriv_const_mul_field]
  have hnum : p x * (c * deriv φ₀ x) - deriv p x * (c * φ₀ x) =
      c * (p x * deriv φ₀ x - deriv p x * φ₀ x) := by ring
  rw [hnum, mul_div_mul_left _ _ hc_ne]

/-- Existential Wronskian representation of the diffusion Gittins index under the Karatzas
drift-derivative condition and an admissible reward structure. -/
theorem karatzas_gittins_wronskian_exists {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h : ℝ → ℝ}
    {σ α α₀ β k K : ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K) :
    ∃ φ p : ℝ → ℝ,
      ContDiff ℝ 2 φ ∧ (∀ x, discountedGenerator σ μ α φ x = 0) ∧
        Tendsto φ atTop (𝓝 0) ∧ (∀ x, deriv φ x ≠ 0) ∧
        ContDiff ℝ 2 p ∧ Bornology.IsBounded (range p) ∧
        (∀ x, discountedGenerator σ μ α p x = -h x) ∧
        ∀ x, diffusionGittinsIndex ℱ W P μ σ α h x = gittinsWronskianFormula p φ x := by
  obtain ⟨φ, η, hhom, -⟩ :=
    exists_satisfiesHomogeneousBoundaryODE_of_karatzas hσ hadm.1 hμ hK
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  obtain ⟨hp_cd, -, hp_gen, hp_bdd⟩ := resolventSolution_isBounded_and_solves hσ hadm hhom
  have hp_isbdd : Bornology.IsBounded (range (resolventSolution σ h φ η)) :=
    (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨max |k| |K|, by
        rintro _ ⟨y, rfl⟩
        simpa [Metric.mem_closedBall, Real.dist_eq] using hp_bdd y⟩
  exact ⟨φ, resolventSolution σ h φ η, hiff.1, hiff.2.2.1, hiff.2.2.2.2.2.1,
    fun x ↦ hhom.deriv_phi_ne_zero hσ hadm.1 x, hp_cd, hp_isbdd, hp_gen,
    karatzas_gittins_wronskian hW hcW hσ hμ hK hadm hhom hp_cd hp_isbdd hp_gen⟩

/-- Equivalence of the stochastic diffusion Gittins index, the Karatzas Wronskian formula,
and the homogeneous-ODE upper resolvent integral representation. -/
theorem karatzas_cor_alternative_gittins {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h φ η p : ℝ → ℝ}
    {σ α α₀ β k K : ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η)
    (hp_cd : ContDiff ℝ 2 p) (hp_bdd : Bornology.IsBounded (range p))
    (hp_gen : ∀ x, discountedGenerator σ μ α p x = -h x) :
    ∀ x, diffusionGittinsIndex ℱ W P μ σ α h x = gittinsWronskianFormula p φ x ∧
      gittinsWronskianFormula p φ x = gittinsAnalyticFormula σ h φ η x := by
  intro x
  have h1 := karatzas_gittins_wronskian hW hcW hσ hμ hK hadm hhom hp_cd hp_bdd hp_gen x
  have h2 := karatzas_gittins_analytic hW hcW hσ hμ hK hadm hhom x
  exact ⟨h1, h1.symm.trans h2⟩

/-- Closed-form stochastic Gittins index identity for driftless Brownian motion. -/
theorem bm_diffusionGittinsIndex_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ}
    {σ₁ α k K : ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (hσ₁ : 0 < σ₁)
    (hadm : IsAdmissibleRewardStructure h α k K) :
    ∀ x, diffusionGittinsIndex ℱ W P 0 σ₁ α h x = bmGittinsFormula σ₁ α h x := by
  have hμ : ContDiff ℝ 1 (0 : ℝ → ℝ) := contDiff_const
  have hK : SatisfiesKaratzasDriftCondition (0 : ℝ → ℝ) α α α := ⟨hadm.1, hadm.1, by simp⟩
  obtain ⟨hhom, -⟩ := bm_satisfiesHomogeneousBoundaryODE hσ₁ hadm.1
  intro x
  rw [karatzas_gittins_analytic hW hcW hσ₁ hμ hK hadm hhom x]
  exact (gittinsAnalyticFormula_bm_eq hσ₁ hadm x).2

end Papers.arxiv_2311_13461
