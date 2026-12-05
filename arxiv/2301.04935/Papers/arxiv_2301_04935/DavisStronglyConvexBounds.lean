module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v1),
   https://arxiv.org/abs/2301.04935v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.Model
public import Papers.arxiv_2301_04935.Stochastic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytical, Measure-Theoretic, and Pointwise Bounds for Strongly Convex `ProxSPS`

Supporting analytical, measure-theoretic, series, and pointwise proximal bounds for stochastic
proximal Polyak step-size methods on strongly convex composite objectives:

* Quadratic growth at minimizers, strong and ordinary convexity of `TauCeti.compositeObj f φ` on
  `{y | φ y ≠ ⊤}`, global continuity of expected convex losses under bounded Clarke subgradients,
  and measurability of `TauCeti.compositeObj f φ`.
* Distributional pullback and Fubini integrability / expectation identities for independent
  iterates and sample losses.
* Summation by parts, midpoint harmonic and reciprocal square-root estimates, and polynomial
  endpoint bounds.
* Pointwise one-step `ProxSPS` quadratic descent and integrability bounds together with `O(1 / k)`
  inductive distance decay.

## Main declarations

* `Papers.arxiv_2301_04935.half_mul_norm_sub_sq_le_of_isMinOn`,
  `Papers.arxiv_2301_04935.strongConvexOn_compositeReal`,
  `Papers.arxiv_2301_04935.convexOn_compositeReal`,
  `Papers.arxiv_2301_04935.continuous_expectedLoss_convex_of_boundedSubgrad`,
  `Papers.arxiv_2301_04935.measurable_compositeReal_of_continuous`
* `Papers.arxiv_2301_04935.integrable_and_integral_const_of_hasLaw`,
  `Papers.arxiv_2301_04935.integrable_and_integral_fLoss_of_indepFun`
* `Papers.arxiv_2301_04935.sum_Icc_succ_real`,
  `Papers.arxiv_2301_04935.sum_Icc_succ_smul_eq_range`,
  `Papers.arxiv_2301_04935.abel_weighted_sum_identity`,
  `Papers.arxiv_2301_04935.sum_inv_succ_midpoint_le`,
  `Papers.arxiv_2301_04935.sum_sqrt_eight_div_succ_le`,
  `Papers.arxiv_2301_04935.sum_sqrt_twentyfour_div_quad_le`,
  `Papers.arxiv_2301_04935.endpoint_ineq_ge_four`
* `Papers.arxiv_2301_04935.proxSPSNext_convex_pointwise_step`,
  `Papers.arxiv_2301_04935.proxSPSNext_convex_dist_integrability_bound`,
  `Papers.arxiv_2301_04935.proxSPSNext_convex_obj_integrability_bound`,
  `Papers.arxiv_2301_04935.strong_convex_poly_dist_decay`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v1`: supporting estimates for Section 4.3.1, `Corollary ((Strongly) convex case)`.
Composite objectives reuse `TauCeti.compositeObj`.

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Strong convexity on convex subdomains, continuity, and measurability -/

section SubdomainConvexityAndContinuity

/-- Quadratic growth `(τ / 2) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar` at any minimizer `xStar ∈ D` of a
`τ`-strongly convex function `h` on a convex domain `D`. -/
theorem half_mul_norm_sub_sq_le_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {τ : ℝ} {h : E → ℝ}
    (hh : StrongConvexOn D τ h) {xStar : E} (hxStar : xStar ∈ D)
    (hmin : IsMinOn h D xStar) {x : E} (hx : x ∈ D) :
    (τ / 2) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * ((τ / 2) * ‖x - xStar‖ ^ 2) ≤ h x - h xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • xStar + t • x ∈ D :=
      hh.1 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hconv := hh.2 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_y : h xStar ≤ h ((1 - t) • xStar + t • x) := hmin hmem
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hconv
    have hmul : t * ((1 - t) * ((τ / 2) * ‖x - xStar‖ ^ 2)) ≤ t * (h x - h xStar) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((τ / 2) * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * ((τ / 2) * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- The composite objective `TauCeti.compositeObj f φ` is `lam`-strongly convex on
`{y | φ y ≠ ⊤}` when `f` is convex on `Set.univ` and `IsPhiAssum lam φ` holds. -/
theorem strongConvexOn_compositeReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : ConvexOn ℝ univ f) (hφ : IsPhiAssum lam φ) :
    StrongConvexOn {y : E | φ y ≠ ⊤} lam (TauCeti.compositeObj f φ) := by
  have hφ_sc : StrongConvexOn {y : E | φ y ≠ ⊤} lam (fun y ↦ (φ y).toReal) :=
    (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hφ.isProper.ne_bot).1
      hφ.isStronglyConvex
  refine ⟨hφ_sc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hφ_sc.2 hx hy ha hb hab
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

/-- The composite objective `TauCeti.compositeObj f φ` is convex on `{y | φ y ≠ ⊤}` when `f` is
convex on `Set.univ` and `IsPhiAssum lam φ` holds. -/
theorem convexOn_compositeReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : ConvexOn ℝ univ f) (hφ : IsPhiAssum lam φ) :
    ConvexOn ℝ {y : E | φ y ≠ ⊤} (TauCeti.compositeObj f φ) := by
  have hsc := strongConvexOn_compositeReal hf hφ
  refine ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := hsc.2 hx hy ha hb hab
  have hnn : 0 ≤ (lam / 2) * (a * b) * ‖x - y‖ ^ 2 := by
    have hlam := hφ.nonneg
    positivity
  simp only [smul_eq_mul] at h2 ⊢
  linarith

/-- A globally convex real-valued function on a normed space that is bounded above on some
nonempty open ball is continuous everywhere. -/
private lemma continuous_of_convexOn_univ_of_bddAbove_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} (hh : ConvexOn ℝ univ h) {y₀ : E} {r M : ℝ} (hr : 0 < r)
    (hbd : ∀ z ∈ Metric.ball y₀ r, h z ≤ M) : Continuous h := by
  have hlocal : ∀ x₀ : E, ∃ δ M₀ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ, h x ≤ M₀ := by
    intro x₀
    let p : E := (2 : ℝ) • x₀ - y₀
    refine ⟨r / 2, (1 / 2 : ℝ) * h p + (1 / 2 : ℝ) * M, half_pos hr, fun x hx ↦ ?_⟩
    let z : E := y₀ + (2 : ℝ) • (x - x₀)
    have hz_ball : z ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      have hz_sub : z - y₀ = (2 : ℝ) • (x - x₀) := by dsimp only [z]; abel
      rw [hz_sub, norm_smul, Real.norm_ofNat]
      linarith
    have hcomb : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • z = x := by
      dsimp only [p, z]
      module
    have hconv := hh.2 (mem_univ p) (mem_univ z)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hcomb] at hconv
    linarith [hbd z hz_ball]
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨δ, M₀, hδ, hM₀⟩ := hlocal x₀
  have hx₀_le : h x₀ ≤ M₀ := hM₀ x₀ (Metric.mem_ball_self hδ)
  have hM_nn : 0 ≤ M₀ - h x₀ := sub_nonneg.2 hx₀_le
  rw [Metric.continuousAt_iff]
  intro η hη
  let ε : ℝ := min (1 / 2 : ℝ) (η / (2 * (M₀ - h x₀ + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_bound : ε * (M₀ - h x₀) < η := by
    have hle : ε ≤ η / (2 * (M₀ - h x₀ + 1)) := min_le_right _ _
    have h1 : ε * (M₀ - h x₀) ≤ (η / (2 * (M₀ - h x₀ + 1))) * (M₀ - h x₀) :=
      mul_le_mul_of_nonneg_right hle hM_nn
    have h2 : (η / (2 * (M₀ - h x₀ + 1))) * (M₀ - h x₀) ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine ⟨ε * δ, mul_pos hε_pos hδ, fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm] at hx
  rw [Real.dist_eq]
  let w₁ : E := x₀ + ε⁻¹ • (x - x₀)
  have hw₁_ball : w₁ ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, show w₁ - x₀ = ε⁻¹ • (x - x₀) by dsimp only [w₁]; abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε_pos.le)]
    calc ε⁻¹ * ‖x - x₀‖ < ε⁻¹ * (ε * δ) := mul_lt_mul_of_pos_left hx (inv_pos.2 hε_pos)
      _ = δ := by field_simp [hε_pos.ne']
  have hcomb₁ : (1 - ε) • x₀ + ε • w₁ = x := by
    dsimp only [w₁]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
    module
  have hc₁ := hh.2 (mem_univ x₀) (mem_univ w₁) (sub_nonneg.2 hε_lt_one.le) hε_pos.le
    (sub_add_cancel 1 ε)
  simp only [smul_eq_mul, hcomb₁] at hc₁
  have hw₁_mul : ε * h w₁ ≤ ε * M₀ := mul_le_mul_of_nonneg_left (hM₀ w₁ hw₁_ball) hε_pos.le
  have hub : h x - h x₀ ≤ ε * (M₀ - h x₀) := by linarith
  let w₂ : E := x₀ - ε⁻¹ • (x - x₀)
  have hw₂_ball : w₂ ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, show w₂ - x₀ = -(ε⁻¹ • (x - x₀)) by dsimp only [w₂]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε_pos.le)]
    calc ε⁻¹ * ‖x - x₀‖ < ε⁻¹ * (ε * δ) := mul_lt_mul_of_pos_left hx (inv_pos.2 hε_pos)
      _ = δ := by field_simp [hε_pos.ne']
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hcomb₂ : (1 / (1 + ε)) • x + (ε / (1 + ε)) • w₂ = x₀ := by
    dsimp only [w₂]
    rw [smul_sub, smul_smul, show (ε / (1 + ε)) * ε⁻¹ = (1 + ε)⁻¹ by field_simp [hε_pos.ne'],
      one_div]
    have hcoeff : (1 + ε)⁻¹ + ε / (1 + ε) = 1 := by
      rw [← one_div, ← add_div, div_self h1ε_pos.ne']
    calc (1 + ε)⁻¹ • x + ((ε / (1 + ε)) • x₀ - (1 + ε)⁻¹ • (x - x₀))
        = (1 + ε)⁻¹ • (x - (x - x₀)) + (ε / (1 + ε)) • x₀ := by module
      _ = ((1 + ε)⁻¹ + ε / (1 + ε)) • x₀ := by rw [sub_sub_cancel]; module
      _ = x₀ := by rw [hcoeff, one_smul]
  have hc₂ := hh.2 (mem_univ x) (mem_univ w₂) (div_nonneg zero_le_one h1ε_pos.le)
    (div_nonneg hε_pos.le h1ε_pos.le) (by rw [← add_div, div_self h1ε_pos.ne'])
  simp only [smul_eq_mul, hcomb₂] at hc₂
  have hmul₂ : (1 + ε) * h x₀ ≤ h x + ε * M₀ := by
    have := mul_le_mul_of_nonneg_left hc₂ h1ε_pos.le
    have hw₂M := hM₀ w₂ hw₂_ball
    calc (1 + ε) * h x₀ ≤ (1 + ε) * (1 / (1 + ε) * h x + ε / (1 + ε) * h w₂) := this
      _ = h x + ε * h w₂ := by field_simp
      _ ≤ h x + ε * M₀ := by gcongr
  have hlb : -(ε * (M₀ - h x₀)) ≤ h x - h x₀ := by linarith
  exact (abs_le.2 ⟨hlb, hub⟩).trans_lt hε_bound

private lemma aestronglyMeasurable_of_nonneg_sq_integrable {𝒮 : Type*} [MeasurableSpace 𝒮]
    {P : Measure 𝒮} {G : 𝒮 → ℝ} (hG_nn : ∀ s, 0 ≤ G s)
    (hG2 : Integrable (fun s ↦ G s ^ 2) P) : AEStronglyMeasurable G P := by
  have heq : G = fun s ↦ Real.sqrt (G s ^ 2) := funext fun s ↦ (Real.sqrt_sq (hG_nn s)).symm
  rw [heq]
  exact (Real.continuous_sqrt.measurable.comp_aemeasurable
    hG2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable

/-- The expected loss `f(x) = ∫ s, fLoss x s ∂P` is globally continuous when each sample loss is
continuous and globally convex, integrable at each point, and has Clarke subgradients bounded on a
nonempty open convex set `U` by a square-integrable envelope `G`. -/
theorem continuous_expectedLoss_convex_of_boundedSubgrad {E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace 𝒮]
    {P : Measure 𝒮} [IsProbabilityMeasure P] {fLoss : E → 𝒮 → ℝ} {U : Set E} {G : 𝒮 → ℝ}
    {f : E → ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {y₀ : E} (hy₀U : y₀ ∈ U)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_conv : ∀ s, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hG_bd : IsBoundedSubgradOn fLoss U G) (hG2_int : Integrable (fun s ↦ G s ^ 2) P)
    (hfLoss_int : ∀ x, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x, f x = ∫ s, fLoss x s ∂P) : Continuous f := by
  have hGm : AEStronglyMeasurable G P :=
    aestronglyMeasurable_of_nonneg_sq_integrable hG_bd.1 hG2_int
  have hG_int : Integrable G P := integrable_of_integrable_sq P hGm hG2_int
  have hG_mean : ∫ s, G s ∂P ≤ Real.sqrt (∫ s, G s ^ 2 ∂P) :=
    integral_le_sqrt_integral_sq P hGm hG2_int
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [show f = fun z ↦ ∫ s, fLoss z s ∂P from funext hf_eq]
    exact convexOn_integral_of_convexOn P convex_univ hfLoss_conv (fun z _ ↦ hfLoss_int z)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hU_open y₀ hy₀U
  let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
  have h_bdd : ∀ z ∈ Metric.ball y₀ r, f z ≤ f y₀ + G_const * r := by
    intro z hz
    have hzU : z ∈ U := hr_sub hz
    have hz_dist : ‖z - y₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hwc : ∀ s w, w ∈ U →
        VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ fLoss z s) w := fun s w _ ↦
      ((NonsmoothOptimization.isWeaklyConvex_iff (ρ := 0)).2
        (by simpa using hfLoss_conv s)).isLocallyLipschitzAt (hfLoss_cont s) w
    have hlip := abs_integral_fLoss_sub_le P hU_conv hG_bd hwc
      hzU hy₀U (hfLoss_int z) (hfLoss_int y₀) hG_int
    rw [← hf_eq z, ← hf_eq y₀] at hlip
    have hG_nn : 0 ≤ G_const := Real.sqrt_nonneg _
    have h1 : (∫ s, G s ∂P) * ‖z - y₀‖ ≤ G_const * r :=
      mul_le_mul hG_mean hz_dist.le (norm_nonneg _) hG_nn
    linarith [(abs_le.1 hlip).2]
  exact continuous_of_convexOn_univ_of_bddAbove_ball hf_conv hr h_bdd

/-- Measurability of `TauCeti.compositeObj f φ` when `f` is continuous and `IsPhiAssum lam φ`
holds. -/
theorem measurable_compositeReal_of_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {lam : ℝ} {f : E → ℝ}
    {φ : E → EReal} (hf_cont : Continuous f) (hφ : IsPhiAssum lam φ) :
    Measurable (TauCeti.compositeObj f φ) := by
  have heq : TauCeti.compositeObj f φ = fun z ↦ f z + (φ z).toReal :=
    funext (TauCeti.compositeObj_def f φ)
  rw [heq]
  exact hf_cont.measurable.add hφ.lsc.measurable.ereal_toReal

end SubdomainConvexityAndContinuity

/-! ### Measure-theoretic induction and quadratic-growth Fubini integrability -/

section MeasureHelpers

private lemma ae_comp_of_hasLaw {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {μ : Measure Ω} {P : Measure 𝒮} {Y : Ω → 𝒮} (hYm : Measurable Y)
    (hY : ProbabilityTheory.HasLaw Y P μ) {p : 𝒮 → Prop} (hp : ∀ᵐ s ∂P, p s) :
    ∀ᵐ ω ∂μ, p (Y ω) := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hpre : μ (Y ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hYm hN_meas, hY.map_eq, hN_null]
  exact ae_iff.2 (measure_mono_null (fun ω hω ↦ hN_sub hω) hpre)

/-- Integrability and integral invariance for composition with a random variable of law `P`. -/
theorem integrable_and_integral_const_of_hasLaw {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {μ : Measure Ω} {P : Measure 𝒮} {Y : Ω → 𝒮} (hYm : Measurable Y)
    (hY : ProbabilityTheory.HasLaw Y P μ) {ψ : 𝒮 → ℝ} (hψ : Integrable ψ P) :
    Integrable (fun ω ↦ ψ (Y ω)) μ ∧ ∫ ω, ψ (Y ω) ∂μ = ∫ s, ψ s ∂P := by
  let ψm : 𝒮 → ℝ := hψ.aestronglyMeasurable.mk ψ
  have hψ_ae : ψ =ᵐ[P] ψm := hψ.aestronglyMeasurable.ae_eq_mk
  have hψm_meas : Measurable ψm := hψ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψm_int : Integrable ψm P := hψ.congr hψ_ae
  have hψ_ae_ω : (fun ω ↦ ψ (Y ω)) =ᵐ[μ] (fun ω ↦ ψm (Y ω)) :=
    ae_comp_of_hasLaw hYm hY hψ_ae
  have hmap_int : Integrable ψm (μ.map Y) := hY.map_eq.symm ▸ hψm_int
  have hint_m : Integrable (fun ω ↦ ψm (Y ω)) μ :=
    (integrable_map_measure hψm_meas.aestronglyMeasurable hYm.aemeasurable).1 hmap_int
  have hint : Integrable (fun ω ↦ ψ (Y ω)) μ := hint_m.congr hψ_ae_ω.symm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hψ_ae_ω, ← integral_map hYm.aemeasurable hψm_meas.aestronglyMeasurable,
    hY.map_eq, integral_congr_ae hψ_ae.symm]

private lemma integrable_comp_of_indepFun_of_norm_le_add_mul_sq
    {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [BorelSpace E] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} (hhm : Measurable h) (hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P)
    {x₀ : E} {A B : ℝ}
    (hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤ A + B * ‖x - x₀‖ ^ 2)
    (hX2 : Integrable (fun ω ↦ ‖X ω - x₀‖ ^ 2) μ) :
    Integrable (fun ω ↦ h (X ω, Y ω)) μ := by
  have hφ : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod P := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY.map_eq]
  have h_aesm_norm : AEStronglyMeasurable (fun x : E ↦ ∫ s, ‖h (x, s)‖ ∂P) (μ.map X) :=
    hhm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have h_cont : Continuous (fun x : E ↦ A + B * ‖x - x₀‖ ^ 2) := by fun_prop
  have h_dom : Integrable (fun x : E ↦ A + B * ‖x - x₀‖ ^ 2) (μ.map X) :=
    (integrable_map_measure h_cont.measurable.aestronglyMeasurable hX.aemeasurable).2
      ((integrable_const A).add (hX2.const_mul B))
  have h_prod : Integrable h ((μ.map X).prod P) := by
    refine (integrable_prod_iff hhm.aestronglyMeasurable).2 ⟨Eventually.of_forall hh_int, ?_⟩
    exact h_dom.mono' h_aesm_norm (Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ ∫ s, ‖h (x, s)‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      exact hh_le x)
  rw [← hmap] at h_prod
  exact (integrable_map_measure hhm.aestronglyMeasurable hφ).1 h_prod

/-- Joint Fubini integrability and expectation formula `∫ ω, fLoss (X ω) (Y ω) ∂μ = ∫ ω, f (X ω) ∂μ`
when `X` is `U`-valued with finite second moment and independent of `Y ~ P`. -/
theorem integrable_and_integral_fLoss_of_indepFun
    {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E]
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {fLoss : E → 𝒮 → ℝ} {G : 𝒮 → ℝ} {f : E → ℝ}
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_conv : ∀ s, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hG_bd : IsBoundedSubgradOn fLoss U G) (hG2_int : Integrable (fun s ↦ G s ^ 2) P)
    (hfLoss_int : ∀ x, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x, f x = ∫ s, fLoss x s ∂P) (hfLoss_meas : Measurable (Function.uncurry fLoss))
    {y₀ : E} (hy₀U : y₀ ∈ U) {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    (hXU : ∀ ω, X ω ∈ U) (hX2 : Integrable (fun ω ↦ ‖X ω - y₀‖ ^ 2) μ) :
    Integrable (fun ω ↦ fLoss (X ω) (Y ω)) μ ∧
      ∫ ω, fLoss (X ω) (Y ω) ∂μ = ∫ ω, f (X ω) ∂μ := by
  classical
  have hGm : AEStronglyMeasurable G P :=
    aestronglyMeasurable_of_nonneg_sq_integrable hG_bd.1 hG2_int
  have hG_int : Integrable G P := integrable_of_integrable_sq P hGm hG2_int
  have hG_mean : ∫ s, G s ∂P ≤ Real.sqrt (∫ s, G s ^ 2 ∂P) :=
    integral_le_sqrt_integral_sq P hGm hG2_int
  let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
  have hG_nn : 0 ≤ G_const := Real.sqrt_nonneg _
  let h : E × 𝒮 → ℝ := fun p ↦ if p.1 ∈ U then fLoss p.1 p.2 else 0
  have hhm : Measurable h :=
    Measurable.ite (hU_open.measurableSet.preimage measurable_fst) hfLoss_meas measurable_const
  have hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P := fun x ↦ by
    by_cases hx : x ∈ U
    · simp [h, hx, hfLoss_int x]
    · simp [h, hx]
  have hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤
      ((∫ s, |fLoss y₀ s| ∂P) + G_const) + G_const * ‖x - y₀‖ ^ 2 := fun x ↦ by
    by_cases hx : x ∈ U
    · dsimp only [h]
      simp_rw [ite_eq_left_iff.mpr fun hnx ↦ absurd hx hnx, Real.norm_eq_abs]
      have hmono : ∫ s, |fLoss x s| ∂P ≤ ∫ s, (|fLoss y₀ s| + G s * ‖x - y₀‖) ∂P := by
        refine integral_mono (hfLoss_int x).abs ((hfLoss_int y₀).abs.add (hG_int.mul_const _))
          fun s ↦ ?_
        have hwc : NonsmoothOptimization.IsWeaklyConvex 0 (fun z ↦ fLoss z s) :=
          NonsmoothOptimization.isWeaklyConvex_iff.2 (by simpa using hfLoss_conv s)
        have hsub := abs_fLoss_sub_le_of_isWeaklyConvex hU_conv hG_bd (hfLoss_cont s)
          hwc hx hy₀U
        calc |fLoss x s| = |fLoss y₀ s + (fLoss x s - fLoss y₀ s)| := by ring_nf
          _ ≤ |fLoss y₀ s| + |fLoss x s - fLoss y₀ s| := abs_add_le _ _
          _ ≤ |fLoss y₀ s| + G s * ‖x - y₀‖ := by gcongr
      rw [integral_add (hfLoss_int y₀).abs (hG_int.mul_const _), integral_mul_const] at hmono
      have hnorm_sq : ‖x - y₀‖ ≤ 1 + ‖x - y₀‖ ^ 2 := by
        nlinarith [norm_nonneg (x - y₀), sq_nonneg (‖x - y₀‖ - 1)]
      have hG_prod : (∫ s, G s ∂P) * ‖x - y₀‖ ≤ G_const * (1 + ‖x - y₀‖ ^ 2) :=
        mul_le_mul hG_mean hnorm_sq (norm_nonneg _) hG_nn
      linarith
    · dsimp only [h]
      simp_rw [ite_eq_right_iff.mpr fun hx' ↦ absurd hx' hx, norm_zero, integral_zero]
      have hy₀_nn : 0 ≤ ∫ s, |fLoss y₀ s| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
      exact add_nonneg (add_nonneg hy₀_nn hG_nn) (mul_nonneg hG_nn (sq_nonneg _))
  have hint_h : Integrable (fun ω ↦ h (X ω, Y ω)) μ :=
    integrable_comp_of_indepFun_of_norm_le_add_mul_sq hX hY hXY hhm hh_int hh_le hX2
  have heq_h : (fun ω ↦ h (X ω, Y ω)) = fun ω ↦ fLoss (X ω) (Y ω) :=
    funext fun ω ↦ ite_eq_left_iff.mpr fun hnx ↦ absurd (hXU ω) hnx
  have hint : Integrable (fun ω ↦ fLoss (X ω) (Y ω)) μ := heq_h ▸ hint_h
  have hint_eq := integral_comp_indepFun_eq hX hY hXY hhm hint_h
  rw [heq_h] at hint_eq
  refine ⟨hint, hint_eq.trans (integral_congr_ae (ae_of_all μ fun ω ↦ ?_))⟩
  dsimp only [h]
  simp_rw [ite_eq_left_iff.mpr fun hnx ↦ absurd (hXU ω) hnx]
  exact (hf_eq (X ω)).symm

end MeasureHelpers

/-! ### Weight sums, Abel identity, midpoint bounds, and polynomial endpoint inequalities -/

section ArithmeticHelpers

/-- Closed-form sum `∑ k ∈ Icc 1 K, (k + 1) = K * (K + 3) / 2`. -/
theorem sum_Icc_succ_real (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1) = (K : ℝ) * ((K : ℝ) + 3) / 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    push_cast
    ring

/-- Reindexing `∑ k ∈ Icc 1 K, ((k : ℝ) + 1) • x k = ∑ j ∈ range K, ((j : ℝ) + 2) • x (j + 1)`.
-/
theorem sum_Icc_succ_smul_eq_range {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → E) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1) • x k =
      ∑ j ∈ Finset.range K, ((j : ℝ) + 2) • x (j + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have h1 := Finset.mem_Icc.1 hk₁
      have h2 := Finset.mem_Icc.1 hk₂
      omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨Nat.succ_pos j, Finset.mem_range.1 hj⟩,
      by simp⟩)
    (fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.1 hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring_nf)

/-- Exact Abel summation identity for weighted finite differences (`K ≥ 1`):
`∑ j ∈ range K, (j + 2) * (u (j + 1) - u j) = 2 * (u K - u 0) + ∑ j ∈ Ico 1 K, (u K - u j)`. -/
theorem abel_weighted_sum_identity (u : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * (u (j + 1) - u j) =
      2 * (u K - u 0) + ∑ j ∈ Finset.Ico 1 K, (u K - u j) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hm]
    have hcard : (Finset.Ico 1 m).card = m - 1 := by simp [Nat.card_Ico]
    have hsplit : ∑ j ∈ Finset.Ico 1 m, (u (m + 1) - u j) =
        ∑ j ∈ Finset.Ico 1 m, ((u (m + 1) - u m) + (u m - u j)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hm1]
    ring

/-- Midpoint harmonic lower bound on `log`: `1 / (j + 1) ≤ log ((2j + 3) / (2j + 1))`. -/
private lemma inv_succ_le_log_midpoint (j : ℕ) :
    ((j : ℝ) + 1)⁻¹ ≤ Real.log ((2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1)) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro t ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact (((continuous_const.add continuous_id).continuousAt.log h1).sub
        ((continuous_const.sub continuous_id).continuousAt.log h2)).sub
        (continuous_const.mul continuous_id).continuousAt |>.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact (((hasDerivAt_id t).const_add 1).log h1 |>.sub
        (((hasDerivAt_id t).const_sub 1).log h2)).sub
        ((hasDerivAt_id t).const_mul 2) |>.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).log h2
      have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hdg : HasDerivAt g (1 / (1 + t) - (-1 / (1 - t)) - 2) t := (hd1.sub hd2).sub hd3
      rw [hdg.deriv]
      have hprod : 0 < (1 + t) * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
      have hid : 1 / (1 + t) - (-1 / (1 - t)) - 2 = (2 * t ^ 2) / ((1 + t) * (1 - t)) := by
        field_simp
        ring
      rw [hid]
      positivity
  let t₀ : ℝ := (2 * (j : ℝ) + 2)⁻¹
  have ht₀_mem : t₀ ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [inv_lt_one_iff₀]
    right
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hg0 : 0 ≤ g t₀ := by
    have h0 := hmono (Set.left_mem_Ico.2 zero_lt_one) ht₀_mem (by positivity)
    simpa [g] using h0
  have h1p : 0 < 1 + t₀ := by linarith [ht₀_mem.1]
  have h1m : 0 < 1 - t₀ := by linarith [ht₀_mem.2]
  have hquot : (1 + t₀) / (1 - t₀) = (2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1) := by
    have hj2 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 1 + t₀ = (2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 2) := by
      dsimp only [t₀]; field_simp; ring
    have h2 : 1 - t₀ = (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2) := by
      dsimp only [t₀]; field_simp; ring
    rw [h1, h2, div_div_div_cancel_right₀ hj2]
  have hlog_eq : Real.log (1 + t₀) - Real.log (1 - t₀) =
      Real.log ((2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1)) := by
    rw [← Real.log_div h1p.ne' h1m.ne', hquot]
  have h2t : 2 * t₀ = ((j : ℝ) + 1)⁻¹ := by
    dsimp only [t₀]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  dsimp only [g] at hg0
  linarith

/-- Numerical logarithm bound `Real.log (16 / 5) ≤ 117 / 100`. -/
private lemma log_sixteen_fifths_le : Real.log (16 / 5 : ℝ) ≤ 117 / 100 := by
  have hexp : (16 / 5 : ℝ) ≤ Real.exp (117 / 100) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 117 / 100 by norm_num) 6
    have hnum : (16 / 5 : ℝ) ≤ ∑ i ∈ Finset.range 6, (117 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hsum
  exact (Real.log_le_iff_le_exp (by norm_num)).2 hexp

/-- Midpoint harmonic estimate for `3 ≤ K`:
`∑ j ∈ range K, (j + 1)⁻¹ ≤ 67 / 100 + (1 / 2) * √(2K + 1)`. -/
theorem sum_inv_succ_midpoint_le {K : ℕ} (hK : 3 ≤ K) :
    ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ ≤
      67 / 100 + (1 / 2 : ℝ) * Real.sqrt (2 * (K : ℝ) + 1) := by
  have hsplit : ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ =
      (3 / 2 : ℝ) + ∑ j ∈ Finset.Ico 2 K, ((j : ℝ) + 1)⁻¹ := by
    have hsub : (∑ j ∈ Finset.range 2, ((j : ℝ) + 1)⁻¹) +
        ∑ j ∈ Finset.Ico 2 K, ((j : ℝ) + 1)⁻¹ = ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact Finset.sum_Ico_consecutive (fun j ↦ ((j : ℝ) + 1)⁻¹) (Nat.zero_le 2)
        (by omega)
    have h2 : ∑ j ∈ Finset.range 2, ((j : ℝ) + 1)⁻¹ = (3 / 2 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith
  have htel : ∑ j ∈ Finset.Ico 2 K, ((j : ℝ) + 1)⁻¹ ≤
      Real.log ((2 * (K : ℝ) + 1) / 5) := by
    have hsum_le : ∑ j ∈ Finset.Ico 2 K, ((j : ℝ) + 1)⁻¹ ≤
        ∑ j ∈ Finset.Ico 2 K,
          (Real.log (2 * ((j + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (j : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : (0 : ℝ) < 2 * (j : ℝ) + 3 := by positivity
      have hj2 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
      have hcast : 2 * ((j + 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) + 3 := by push_cast; ring
      rw [hcast, ← Real.log_div hj1.ne' hj2.ne']
      exact inv_succ_le_log_midpoint j
    have hsum_tel : ∀ n : ℕ, 2 ≤ n →
        ∑ j ∈ Finset.Ico 2 n,
            (Real.log (2 * ((j + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (j : ℝ) + 1)) =
          Real.log (2 * (n : ℝ) + 1) - Real.log 5 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        ring
    have hK2 : 2 ≤ K := by omega
    rw [hsum_tel K hK2, ← Real.log_div (by positivity) (by norm_num)] at hsum_le
    exact hsum_le
  have hlog_bd : Real.log ((2 * (K : ℝ) + 1) / 5) ≤
      117 / 100 + ((1 / 2 : ℝ) * Real.sqrt (2 * (K : ℝ) + 1) - 2) := by
    have hpos1 : (0 : ℝ) < 16 / 5 := by norm_num
    have hpos2 : (0 : ℝ) < (2 * (K : ℝ) + 1) / 16 := by positivity
    have hprod : (2 * (K : ℝ) + 1) / 5 = (16 / 5 : ℝ) * ((2 * (K : ℝ) + 1) / 16) := by ring
    rw [hprod, Real.log_mul hpos1.ne' hpos2.ne']
    have hsq_pos : 0 < Real.sqrt ((2 * (K : ℝ) + 1) / 16) := Real.sqrt_pos.2 hpos2
    have hlog_sq : Real.log ((2 * (K : ℝ) + 1) / 16) =
        2 * Real.log (Real.sqrt ((2 * (K : ℝ) + 1) / 16)) := by
      rw [Real.log_sqrt hpos2.le]
      ring
    have hlog_lin := Real.log_le_sub_one_of_pos hsq_pos
    have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_div : Real.sqrt ((2 * (K : ℝ) + 1) / 16) = Real.sqrt (2 * (K : ℝ) + 1) / 4 := by
      rw [Real.sqrt_div (by positivity), hsqrt16]
    rw [hlog_sq, hsqrt_div]
    rw [hsqrt_div] at hlog_lin
    linarith [log_sixteen_fifths_le]
  linarith

/-- Midpoint reciprocal square-root estimate:
`(√(k + 1))⁻¹ ≤ 2 * (√(k + 3 / 2) - √(k + 1 / 2))`. -/
private lemma inv_sqrt_succ_le_two_sub (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
      2 * (Real.sqrt ((k : ℝ) + 3 / 2) - Real.sqrt ((k : ℝ) + 1 / 2)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ha : (0 : ℝ) < (k : ℝ) + 3 / 2 := by positivity
  have hb : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hsq1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1.le
  have hsqa : Real.sqrt ((k : ℝ) + 3 / 2) ^ 2 = (k : ℝ) + 3 / 2 := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt ((k : ℝ) + 1 / 2) ^ 2 = (k : ℝ) + 1 / 2 := Real.sq_sqrt hb.le
  have hpos1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 hk1
  have hposa : 0 < Real.sqrt ((k : ℝ) + 3 / 2) := Real.sqrt_pos.2 ha
  have hposb : 0 < Real.sqrt ((k : ℝ) + 1 / 2) := Real.sqrt_pos.2 hb
  have hprod : Real.sqrt ((k : ℝ) + 3 / 2) * Real.sqrt ((k : ℝ) + 1 / 2) ≤ (k : ℝ) + 1 := by
    rw [← Real.sqrt_mul ha.le]
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hk1.le)
  have hsum_le : Real.sqrt ((k : ℝ) + 3 / 2) + Real.sqrt ((k : ℝ) + 1 / 2) ≤
      2 * Real.sqrt ((k : ℝ) + 1) := by
    have hsq_le : (Real.sqrt ((k : ℝ) + 3 / 2) + Real.sqrt ((k : ℝ) + 1 / 2)) ^ 2 ≤
        (2 * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by nlinarith
    nlinarith [hpos1, hposa, hposb]
  have hdiff : (Real.sqrt ((k : ℝ) + 3 / 2) - Real.sqrt ((k : ℝ) + 1 / 2)) *
      (Real.sqrt ((k : ℝ) + 3 / 2) + Real.sqrt ((k : ℝ) + 1 / 2)) = 1 := by nlinarith
  have hle_diff : Real.sqrt ((k : ℝ) + 1 / 2) ≤ Real.sqrt ((k : ℝ) + 3 / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [inv_le_iff_one_le_mul₀ hpos1]
  nlinarith [sub_nonneg.2 hle_diff]

/-- Telescoping tail bound for reciprocal square roots (`3 ≤ K`):
`∑ k ∈ Ico 2 K, √(8 / (k + 1)) ≤ 4 * √(2K + 1) - 894 / 100`. -/
theorem sum_sqrt_eight_div_succ_le {K : ℕ} (hK : 3 ≤ K) :
    ∑ k ∈ Finset.Ico 2 K, Real.sqrt (8 / ((k : ℝ) + 1)) ≤
      4 * Real.sqrt (2 * (K : ℝ) + 1) - 894 / 100 := by
  have hrew : ∀ k : ℕ, Real.sqrt (8 / ((k : ℝ) + 1)) =
      Real.sqrt 8 * (Real.sqrt ((k : ℝ) + 1))⁻¹ := fun k ↦ by
    rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num), Real.sqrt_inv]
  simp_rw [hrew, ← Finset.mul_sum]
  have hsum_le : ∑ k ∈ Finset.Ico 2 K, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
      2 * (Real.sqrt ((K : ℝ) + 1 / 2) - Real.sqrt (5 / 2)) := by
    have hpt : ∑ k ∈ Finset.Ico 2 K, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
        ∑ k ∈ Finset.Ico 2 K,
          (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1 / 2) - 2 * Real.sqrt ((k : ℝ) + 1 / 2)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k : ℝ) + 3 / 2 := by push_cast; ring
      rw [hcast]
      linarith [inv_sqrt_succ_le_two_sub k]
    have htel : ∀ n : ℕ, 2 ≤ n →
        ∑ k ∈ Finset.Ico 2 n,
            (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1 / 2) - 2 * Real.sqrt ((k : ℝ) + 1 / 2)) =
          2 * (Real.sqrt ((n : ℝ) + 1 / 2) - Real.sqrt (5 / 2)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        ring
    exact hpt.trans_eq (htel K (by omega))
  have hsqrt8_nn : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsum_le hsqrt8_nn
  have hK_prod : Real.sqrt 8 * Real.sqrt ((K : ℝ) + 1 / 2) = 2 * Real.sqrt (2 * (K : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by norm_num),
      show (8 : ℝ) * ((K : ℝ) + 1 / 2) = 2 ^ 2 * (2 * (K : ℝ) + 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h5_prod : Real.sqrt 8 * Real.sqrt (5 / 2 : ℝ) = Real.sqrt 20 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h20_ge : (894 / 200 : ℝ) ≤ Real.sqrt 20 := by
    exact Real.le_sqrt_of_sq_le (by norm_num)
  linarith [show Real.sqrt 8 * (2 * (Real.sqrt ((K : ℝ) + 1 / 2) - Real.sqrt (5 / 2))) =
      2 * (Real.sqrt 8 * Real.sqrt ((K : ℝ) + 1 / 2)) - 2 * (Real.sqrt 8 * Real.sqrt (5 / 2)) by
    ring]

/-- Telescoping bound on `A_K = ∑ k ∈ Ico 1 K, √(24 / ((k+1)(k+2)(k+3)(k+4)))` for `3 ≤ K`. -/
theorem sum_sqrt_twentyfour_div_quad_le {K : ℕ} (hK : 3 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K,
        Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) ≤
      87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)) := by
  have hsplit :
      ∑ k ∈ Finset.Ico 1 K,
          Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) =
        Real.sqrt (1 / 5 : ℝ) + ∑ k ∈ Finset.Ico 2 K,
          Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) := by
    have hcons := Finset.sum_Ico_consecutive
      (fun k ↦ Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))))
      (show (1 : ℕ) ≤ 2 by omega) (by omega : 2 ≤ K)
    rw [← hcons, show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton]
    norm_num
  have hk1 : Real.sqrt (1 / 5 : ℝ) ≤ 9 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hpt : ∀ k : ℕ, 2 ≤ k →
      Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) ≤
        (49 / 10 : ℝ) * (((k : ℝ) + 9 / 5)⁻¹ - ((k : ℝ) + 14 / 5)⁻¹) := by
    intro k hk2
    have hquad : (((k : ℝ) + 9 / 5) * ((k : ℝ) + 14 / 5)) ^ 2 ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
      have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hdiff : ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) -
          (((k : ℝ) + 9 / 5) * ((k : ℝ) + 14 / 5)) ^ 2 =
          (4 / 5 : ℝ) * (k : ℝ) ^ 3 + (94 / 25 : ℝ) * (k : ℝ) ^ 2 +
            (454 / 125 : ℝ) * (k : ℝ) - 876 / 625 := by ring
      have h3 : (0 : ℝ) ≤ (4 / 5 : ℝ) * (k : ℝ) ^ 3 := by positivity
      have h2 : (0 : ℝ) ≤ (94 / 25 : ℝ) * (k : ℝ) ^ 2 := by positivity
      linarith
    have hden_pos : 0 < ((k : ℝ) + 9 / 5) * ((k : ℝ) + 14 / 5) := by positivity
    have hdiv_le : 24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) ≤
        ((49 / 10 : ℝ) / (((k : ℝ) + 9 / 5) * ((k : ℝ) + 14 / 5))) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsqrt_le : Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) *
        ((k : ℝ) + 4))) ≤ (49 / 10 : ℝ) / (((k : ℝ) + 9 / 5) * ((k : ℝ) + 14 / 5)) :=
      Real.sqrt_le_iff.2 ⟨by positivity, hdiv_le⟩
    have htel_eq : (49 / 10 : ℝ) / (((k : ℝ) + 9 / 5) * ((k : ℝ) + 14 / 5)) =
        (49 / 10 : ℝ) * (((k : ℝ) + 9 / 5)⁻¹ - ((k : ℝ) + 14 / 5)⁻¹) := by
      have h1 : (k : ℝ) + 9 / 5 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 14 / 5 ≠ 0 := by positivity
      field_simp
      ring
    exact hsqrt_le.trans_eq htel_eq
  have hsum_tail : ∑ k ∈ Finset.Ico 2 K,
      Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) ≤
      (49 / 10 : ℝ) * ((2 + 9 / 5 : ℝ)⁻¹ - ((K : ℝ) + 9 / 5)⁻¹) := by
    have hle := Finset.sum_le_sum (s := Finset.Ico 2 K) fun k hk ↦
      hpt k (Finset.mem_Ico.1 hk).1
    have htel : ∀ n : ℕ, 2 ≤ n →
        ∑ k ∈ Finset.Ico 2 n,
            (49 / 10 : ℝ) * (((k : ℝ) + 9 / 5)⁻¹ - ((k : ℝ) + 14 / 5)⁻¹) =
          (49 / 10 : ℝ) * ((2 + 9 / 5 : ℝ)⁻¹ - ((n : ℝ) + 9 / 5)⁻¹) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        push_cast
        ring
    exact hle.trans_eq (htel K (by omega))
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h5K : (K : ℝ) + 9 / 5 = (5 * (K : ℝ) + 9) / 5 := by ring
  have h5K_inv : (49 / 10 : ℝ) * ((K : ℝ) + 9 / 5)⁻¹ = 49 / (2 * (5 * (K : ℝ) + 9)) := by
    rw [h5K, inv_div]
    field_simp
    ring
  linarith [show (49 / 10 : ℝ) * ((2 + 9 / 5 : ℝ)⁻¹ - ((K : ℝ) + 9 / 5)⁻¹) =
      49 / 38 - 49 / (2 * (5 * (K : ℝ) + 9)) by
    rw [← h5K_inv]
    ring]

/-- Polynomial endpoint inequality for all `K ≥ 4` using `t = √(2K + 1) - 3 ≥ 0` and an exact
sum-of-squares decomposition over `ℤ[t]` with denominator `40000 (K+1)(K-1)(5K+9)²`. -/
theorem endpoint_ineq_ge_four {K : ℕ} (hK : 4 ≤ K) :
    (49 / 8 : ℝ) * ((K : ℝ) + (67 / 100 + (1 / 2 : ℝ) * Real.sqrt (2 * (K : ℝ) + 1))) /
        ((K : ℝ) * ((K : ℝ) + 3)) +
      ((1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 * ((K : ℝ) + 1) ^ 2 /
          ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1))) +
      ((1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3))) +
      ((1 / 2 : ℝ) * (4 * Real.sqrt (2 * (K : ℝ) + 1) - 714 / 100) /
          ((K : ℝ) * ((K : ℝ) + 3))) ≤
      8 / ((K : ℝ) + 1) := by
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hKp1_pos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hKp2_pos : (0 : ℝ) < (K : ℝ) + 2 := by linarith
  have hKp3_pos : (0 : ℝ) < (K : ℝ) + 3 := by linarith
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have h5Kp9_pos : (0 : ℝ) < 5 * (K : ℝ) + 9 := by linarith
  have hmul_pos : 0 < (K : ℝ) * ((K : ℝ) + 3) := by positivity
  have hqK_le : (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) + 2) ≤ 1 / 8 := by
    rw [div_le_iff₀ hKp2_pos]
    linarith
  have h2K1_ge : (9 : ℝ) ≤ 2 * (K : ℝ) + 1 := by linarith
  let u : ℝ := Real.sqrt (2 * (K : ℝ) + 1)
  let t : ℝ := u - 3
  have hu_ge : 3 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have ht_nn : 0 ≤ t := sub_nonneg.2 hu_ge
  have hu_sq : u ^ 2 = 2 * (K : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hKu : (K : ℝ) = ((t + 3) ^ 2 - 1) / 2 := by
    have hu_eq : u = t + 3 := by dsimp only [t]; ring
    linarith [hu_sq, show u ^ 2 = (t + 3) ^ 2 by rw [hu_eq]]
  have hP_pos :
      0 ≤ 44461750 + 264238200 * t +
        t ^ 2 * (47000000 * (t ^ 2 - 1) ^ 2 + 21000000 * (t - 3 / 2) ^ 2 +
          (102267385 + 2471712 * t + (1772109 / 4) * t ^ 2 + (105803829 / 4) * t ^ 3 +
            (2007441 / 8) * t ^ 4)) +
        21965610 * t ^ 7 + (82079615 / 16) * t ^ 8 + (9949125 / 16) * t ^ 9 +
        (1000775 / 32) * t ^ 10 := by positivity
  have hP_id :
      40000 * ((K : ℝ) + 1) * ((K : ℝ) - 1) * (5 * (K : ℝ) + 9) ^ 2 *
          (8 * (K : ℝ) * ((K : ℝ) + 3) / ((K : ℝ) + 1) -
            ((49 / 8 : ℝ) * (K : ℝ) + 527 / 800 + (81 / 16 : ℝ) * u +
              (1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 *
                ((K : ℝ) + 1) ^ 2 / ((K : ℝ) - 1))) =
        44461750 + 264238200 * t +
          t ^ 2 * (47000000 * (t ^ 2 - 1) ^ 2 + 21000000 * (t - 3 / 2) ^ 2 +
            (102267385 + 2471712 * t + (1772109 / 4) * t ^ 2 + (105803829 / 4) * t ^ 3 +
              (2007441 / 8) * t ^ 4)) +
          21965610 * t ^ 7 + (82079615 / 16) * t ^ 8 + (9949125 / 16) * t ^ 9 +
          (1000775 / 32) * t ^ 10 := by
    have hu_eq : u = t + 3 := by dsimp only [t]; ring
    field_simp
    rw [hKu, hu_eq]
    ring
  have hden_pos : 0 < 40000 * ((K : ℝ) + 1) * ((K : ℝ) - 1) * (5 * (K : ℝ) + 9) ^ 2 := by
    positivity
  have hdiff_nn :
      0 ≤ 8 * (K : ℝ) * ((K : ℝ) + 3) / ((K : ℝ) + 1) -
        ((49 / 8 : ℝ) * (K : ℝ) + 527 / 800 + (81 / 16 : ℝ) * u +
          (1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 *
            ((K : ℝ) + 1) ^ 2 / ((K : ℝ) - 1)) := by
    nlinarith [hP_pos, hP_id, hden_pos]
  have hscaled :
      (49 / 8 : ℝ) * ((K : ℝ) + (67 / 100 + (1 / 2 : ℝ) * u)) +
        (1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 *
          ((K : ℝ) + 1) ^ 2 / ((K : ℝ) - 1) +
        (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) + 2) +
        (1 / 2 : ℝ) * (4 * u - 714 / 100) ≤
      8 * (K : ℝ) * ((K : ℝ) + 3) / ((K : ℝ) + 1) := by
    linarith [hdiff_nn, hqK_le]
  have hdiv := mul_le_mul_of_nonneg_right hscaled (inv_nonneg.2 hmul_pos.le)
  have hlhs_eq :
      ((49 / 8 : ℝ) * ((K : ℝ) + (67 / 100 + (1 / 2 : ℝ) * u)) +
          (1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 *
            ((K : ℝ) + 1) ^ 2 / ((K : ℝ) - 1) +
          (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) + 2) +
          (1 / 2 : ℝ) * (4 * u - 714 / 100)) * ((K : ℝ) * ((K : ℝ) + 3))⁻¹ =
        (49 / 8 : ℝ) * ((K : ℝ) + (67 / 100 + (1 / 2 : ℝ) * u)) / ((K : ℝ) * ((K : ℝ) + 3)) +
          ((1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 *
            ((K : ℝ) + 1) ^ 2 / ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1))) +
          ((1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3))) +
          ((1 / 2 : ℝ) * (4 * u - 714 / 100) / ((K : ℝ) * ((K : ℝ) + 3))) := by
    field_simp
  have hrhs_eq :
      (8 * (K : ℝ) * ((K : ℝ) + 3) / ((K : ℝ) + 1)) * ((K : ℝ) * ((K : ℝ) + 3))⁻¹ =
        8 / ((K : ℝ) + 1) := by
    field_simp
  rw [hlhs_eq, hrhs_eq] at hdiv
  exact hdiv

end ArithmeticHelpers

/-! ### Pointwise `ProxSPS` convex step bounds and `O(1 / k)` distance decay -/

section PointwiseAndDistanceBounds

/-- Pointwise one-step quadratic descent and composite suboptimality bound for `proxSPSNext` on
convex sample losses with splitting parameter `0 ≤ th`. -/
theorem proxSPSNext_convex_pointwise_step {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam G_const α : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) {U : Set E} {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E}
    {C : 𝒮 → ℝ} (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_conv : ∀ s, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    {f : E → ℝ} (hf_lip : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ G_const * ‖x - y‖)
    {xStar : E} (hxStar_dom : φ xStar ≠ ⊤)
    (hα : 0 < α) {th : ℝ} (hth0 : 0 ≤ th)
    {x : E} (hxU : x ∈ U) (s : 𝒮)
    (hg : gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hxNextU : proxSPSNext fLoss gSel C φ α x s ∈ U) :
    let xNext := proxSPSNext fLoss gSel C φ α x s
    (1 + α * lam) * ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        2 * α * (TauCeti.compositeObj f φ xNext - TauCeti.compositeObj f φ xStar) +
        α ^ 2 * (G s + th * G_const) ^ 2 +
        2 * α * (fLoss xStar s - f xStar + f x - fLoss x s) +
        2 * (1 - th) * α * ((f xNext - f xStar) - (f x - f xStar)) := by
  intro xNext
  set g := gSel x s
  have hxNext_top : φ xNext ≠ ⊤ := apply_proxSPSNext_ne_top fLoss gSel C hφ hα x s
  have hbasic := proxSPSNext_basic_ineq fLoss gSel C hφ hα x s hxStar_dom
  change (1 + α * lam) * ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - ‖xNext - x‖ ^ 2 +
        2 * α * ((psiModel (fun z ↦ fLoss z s) g (C s) φ x xStar).toReal -
          (psiModel (fun z ↦ fLoss z s) g (C s) φ x xNext).toReal) at hbasic
  have h_star : (psiModel (fun z ↦ fLoss z s) g (C s) φ x xStar).toReal ≤
      fLoss xStar s + (φ xStar).toReal := by
    have h := toReal_psiModel_le_add_weak_convex hC_lb (ρ := fun _ ↦ 0) (s := s) le_rfl
      (hfLoss_cont s) ((hfLoss_conv s).isWeaklyConvexOn le_rfl) hg hxStar_dom
      (hφ.isProper.ne_bot xStar)
    rw [TauCeti.compositeObj_def] at h
    simpa using h
  have h_next := fModel_self_sub_fModel_le hC_lb hG_bd hxU hg xNext
  rw [fModel_self_of_hasLowerBound hC_lb g x s, norm_sub_rev x xNext] at h_next
  rw [toReal_psiModel_eq hxNext_top (hφ.isProper.ne_bot xNext)] at hbasic
  have hf_lip_step : f xNext - f x ≤ G_const * ‖xNext - x‖ :=
    (abs_le.1 (hf_lip xNext hxNextU x hxU)).2
  have hf_mul : th * (f xNext - f x) ≤ th * G_const * ‖xNext - x‖ := by
    nlinarith [hth0]
  have hsq : -‖xNext - x‖ ^ 2 + 2 * α * (G s + th * G_const) * ‖xNext - x‖ ≤
      α ^ 2 * (G s + th * G_const) ^ 2 := by
    have h0 : 0 ≤ (‖xNext - x‖ - α * (G s + th * G_const)) ^ 2 := sq_nonneg _
    linarith
  have hsplit : f xNext - f x = th * (f xNext - f x) + (1 - th) * ((f xNext - f xStar) -
      (f x - f xStar)) := by ring
  have hcomp_diff :
      (psiModel (fun z ↦ fLoss z s) g (C s) φ x xStar).toReal -
        (fModel (fun z ↦ fLoss z s) g (C s) x xNext + (φ xNext).toReal) ≤
      -(TauCeti.compositeObj f φ xNext - TauCeti.compositeObj f φ xStar) +
        (fLoss xStar s - f xStar + f x - fLoss x s) +
        (G s + th * G_const) * ‖xNext - x‖ +
        (1 - th) * ((f xNext - f xStar) - (f x - f xStar)) := by
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
    linarith [h_star, h_next, hf_mul, hsplit]
  have h2α := mul_le_mul_of_nonneg_left hcomp_diff (show 0 ≤ 2 * α by positivity)
  linarith [hbasic, h2α, hsq]

/-- Pointwise upper bound on `‖proxSPSNext fLoss gSel C φ α x s - xStar‖ ^ 2` at a minimizer
`xStar` of `TauCeti.compositeObj f φ` on `{y | φ y ≠ ⊤}`. -/
theorem proxSPSNext_convex_dist_integrability_bound {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam G_const α : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) {U : Set E} {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E}
    {C : 𝒮 → ℝ} (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_conv : ∀ s, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    {f : E → ℝ} (hf_lip : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ G_const * ‖x - y‖)
    {xStar : E} (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    (hα : 0 < α) {x : E} (hxU : x ∈ U) (s : 𝒮)
    (hg : gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hxNextU : proxSPSNext fLoss gSel C φ α x s ∈ U) :
    let xNext := proxSPSNext fLoss gSel C φ α x s
    ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 + 2 * α ^ 2 * (G s ^ 2 + G_const ^ 2) +
        2 * α * (fLoss xStar s - f xStar + f x - fLoss x s) := by
  intro xNext
  have hxNext_top : φ xNext ≠ ⊤ := apply_proxSPSNext_ne_top fLoss gSel C hφ hα x s
  have hmin : 0 ≤ TauCeti.compositeObj f φ xNext - TauCeti.compositeObj f φ xStar :=
    sub_nonneg.2 (hxStar_min hxNext_top)
  have hstep := proxSPSNext_convex_pointwise_step hφ hC_lb hfLoss_cont hfLoss_conv hG_bd hf_lip
    hxStar_dom hα zero_le_one hxU s hg hxNextU
  have hlam_ge : ‖xNext - xStar‖ ^ 2 ≤ (1 + α * lam) * ‖xNext - xStar‖ ^ 2 := by
    have hnn : 0 ≤ α * lam * ‖xNext - xStar‖ ^ 2 :=
      mul_nonneg (mul_nonneg hα.le hφ.nonneg) (sq_nonneg _)
    linarith
  have h2ab : (G s + 1 * G_const) ^ 2 ≤ 2 * (G s ^ 2 + G_const ^ 2) := by
    nlinarith [sq_nonneg (G s - G_const)]
  have hα_nn : 0 ≤ 2 * α := by positivity
  have hα2_nn : 0 ≤ α ^ 2 := sq_nonneg _
  nlinarith

/-- Pointwise upper bound on `2 * α * (TauCeti.compositeObj f φ xNext -
TauCeti.compositeObj f φ xStar)` for `xNext = proxSPSNext fLoss gSel C φ α x s`. -/
theorem proxSPSNext_convex_obj_integrability_bound {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam G_const α : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) {U : Set E} {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E}
    {C : 𝒮 → ℝ} (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_conv : ∀ s, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    {f : E → ℝ} (hf_lip : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ G_const * ‖x - y‖)
    {xStar : E} (hxStar_dom : φ xStar ≠ ⊤)
    (hα : 0 < α) {x : E} (hxU : x ∈ U) (s : 𝒮)
    (hg : gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hxNextU : proxSPSNext fLoss gSel C φ α x s ∈ U) :
    let xNext := proxSPSNext fLoss gSel C φ α x s
    2 * α * (TauCeti.compositeObj f φ xNext - TauCeti.compositeObj f φ xStar) ≤
      ‖x - xStar‖ ^ 2 + 2 * α ^ 2 * (G s ^ 2 + G_const ^ 2) +
        2 * α * (fLoss xStar s - f xStar + f x - fLoss x s) := by
  intro xNext
  have hstep := proxSPSNext_convex_pointwise_step hφ hC_lb hfLoss_cont hfLoss_conv hG_bd hf_lip
    hxStar_dom hα zero_le_one hxU s hg hxNextU
  have hnn : 0 ≤ (1 + α * lam) * ‖xNext - xStar‖ ^ 2 :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hα.le hφ.nonneg)) (sq_nonneg _)
  have h2ab : (G s + 1 * G_const) ^ 2 ≤ 2 * (G s ^ 2 + G_const ^ 2) := by
    nlinarith [sq_nonneg (G s - G_const)]
  have hα2_nn : 0 ≤ α ^ 2 := sq_nonneg _
  nlinarith

/-- Inductive quartic-weight decay bound
`((k + 1) * (k + 2) * (k + 3) * (k + 4)) * Δ k ≤ 24 * Δ 0 + 8 * c * ((k + 2) * (k + 3) * (k + 4))`
for `2 ≤ k` together with `Δ 1 ≤ (1 / 5) * Δ 0 + (16 / 5) * c`. -/
theorem strong_convex_poly_dist_decay (Δ : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hΔ1 : 120 * Δ 1 ≤ 24 * Δ 0 + 384 * c)
    (hstep : ∀ j : ℕ, ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) * ((j : ℝ) + 5) * Δ (j + 1) ≤
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) * Δ j +
        16 * c * (((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) / ((j : ℝ) + 1))) :
    Δ 1 ≤ (1 / 5 : ℝ) * Δ 0 + (16 / 5 : ℝ) * c ∧
      ∀ k : ℕ, 2 ≤ k →
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) * Δ k ≤
          24 * Δ 0 + 8 * c * (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
  refine ⟨by linarith, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    have hs1 := hstep 1
    norm_num at hs1 ⊢
    linarith
  | succ m hm ih =>
    have hs := hstep m
    have hm1 : 1 ≤ m := by omega
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hgrow : 16 * c * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) / ((m : ℝ) + 1)) ≤
        8 * c * (((m : ℝ) + 3) * ((m : ℝ) + 4) * ((m : ℝ) + 5) -
          ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
      have hid : ((m : ℝ) + 3) * ((m : ℝ) + 4) * ((m : ℝ) + 5) -
          ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) =
          3 * ((m : ℝ) + 3) * ((m : ℝ) + 4) := by ring
      rw [hid]
      have hnum : 2 * ((m : ℝ) + 2) ≤ 3 * ((m : ℝ) + 1) := by linarith
      have hdiv_le : 16 * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) / ((m : ℝ) + 1)) ≤
          24 * ((m : ℝ) + 3) * ((m : ℝ) + 4) := by
        rw [mul_div_assoc', div_le_iff₀ hm_pos]
        have h34_nn : 0 ≤ ((m : ℝ) + 3) * ((m : ℝ) + 4) := by positivity
        nlinarith
      calc 16 * c * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) / ((m : ℝ) + 1))
          = c * (16 * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) / ((m : ℝ) + 1))) := by ring
        _ ≤ c * (24 * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := mul_le_mul_of_nonneg_left hdiv_le hc
        _ = 8 * c * (3 * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by ring
    push_cast
    linarith

end PointwiseAndDistanceBounds

end

end Papers.arxiv_2301_04935

end
