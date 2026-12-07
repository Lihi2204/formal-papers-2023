module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v2),
   https://arxiv.org/abs/2301.04935v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.Model
public import Papers.arxiv_2301_04935.Stochastic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Weakly Convex Moreau-Envelope Stationarity Rate for `ProxSPS`

Non-asymptotic Moreau-envelope stationarity rate for the stochastic proximal Polyak step-size
method (`proxSPSIter`) applied to nonsmooth weakly convex composite objectives on real Hilbert
spaces:

* Continuity of globally convex functions bounded above on an open ball without
  finite-dimensionality assumptions, and continuity of the expected loss under weak convexity and
  uniformly bounded Clarke subgradients.
* Lipschitz continuity of the proximal operator and continuity of the Moreau envelope and its
  gradient for weakly convex composite objectives `TauCeti.erealCompositeObj f φ`.
* Measurability, quadratic-growth integrability, and independence identities for stochastic
  iterates, culminating in `weaklyConvex_proxSPS_moreau_rate`: for independent identically
  distributed samples, samplewise `ρ s`-weakly convex losses with `0 < ρ s` and bounded Clarke
  subgradients on `U`, regularizer `φ` satisfying `IsPhiAssum lam φ`, initial gap bound `Δ > 0`,
  horizon `K ≥ 1`, and constant step parameter
  `α₀ = (2 * ρ_bar + √(4 * ρ_bar * G_const ^ 2 * K / Δ))⁻¹` (where `ρ_bar = ∫ s, ρ s ∂P` and
  `G_const = √(∫ s, G s ^ 2 ∂P)`), the uniformly sampled iterate satisfies
  `∫ p, ‖gradient env (xSeq p.2.1 p.1)‖ ^ 2 ∂(uniformIterateMeasure μ K) ≤
    8 * ρ_bar * Δ / K + 16 * G_const * √(ρ_bar * Δ / K)`.

## Main declarations

* `Papers.arxiv_2301_04935.one_sided_model_reg`
* `Papers.arxiv_2301_04935.weaklyConvex_proxSPS_moreau_rate`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v2`: Section 4.3.1, `prop:one-sided-model-reg` (bundled model properties
`(B1)`–`(B4)` with Appendix B `prop:one-sided-model-reg-appendix`) and `cor:davis-weakly-convex`,
adapting the model-based weakly convex Moreau-envelope analysis of Davis and Drusvyatskiy (2019) to
`ProxSPS`. Composite objectives reuse `TauCeti.erealCompositeObj` and `TauCeti.compositeObj`.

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

/-! ### Convex continuity without finite-dimensionality and measurability helpers -/

section ContinuityAndMeasurability

/-- A globally convex real-valued function on a real normed space that is bounded above on an open
ball of positive radius is continuous everywhere. -/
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

/-- Square-integrability plus point-wise nonnegativity yields `AEStronglyMeasurable`. -/
private lemma aestronglyMeasurable_of_nonneg_sq_integrable {𝒮 : Type*} [MeasurableSpace 𝒮]
    {P : Measure 𝒮} {G : 𝒮 → ℝ} (hG_nn : ∀ s, 0 ≤ G s)
    (hG2 : Integrable (fun s ↦ G s ^ 2) P) : AEStronglyMeasurable G P := by
  have heq : G = fun s ↦ Real.sqrt (G s ^ 2) := funext fun s ↦ (Real.sqrt_sq (hG_nn s)).symm
  rw [heq]
  exact (Real.continuous_sqrt.measurable.comp_aemeasurable
    hG2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable

/-- Expected loss `f(x) = ∫ s, fLoss x s ∂P` is globally continuous under weak convexity,
integrability, and subgradient boundedness on a nonempty open convex set `U`. -/
private lemma continuous_expectedLoss_of_boundedSubgrad {E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace 𝒮]
    {P : Measure 𝒮} [IsProbabilityMeasure P] {fLoss : E → 𝒮 → ℝ} {U : Set E} {G ρ : 𝒮 → ℝ}
    {f : E → ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hy₀ : ∃ y₀, y₀ ∈ U)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_int : Integrable ρ P) (hG_bd : IsBoundedSubgradOn fLoss U G)
    (hG2_int : Integrable (fun s ↦ G s ^ 2) P)
    (hfLoss_int : ∀ x, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x, f x = ∫ s, fLoss x s ∂P) : Continuous f := by
  have hGm : AEStronglyMeasurable G P :=
    aestronglyMeasurable_of_nonneg_sq_integrable hG_bd.1 hG2_int
  have hG_int : Integrable G P := integrable_of_integrable_sq P hGm hG2_int
  have hG_mean : ∫ s, G s ∂P ≤ Real.sqrt (∫ s, G s ^ 2 ∂P) :=
    integral_le_sqrt_integral_sq P hGm hG2_int
  have hf_wc : NonsmoothOptimization.IsWeaklyConvex (∫ s, ρ s ∂P) f := by
    rw [show f = fun z ↦ ∫ s, fLoss z s ∂P from funext hf_eq]
    exact isWeaklyConvex_integral_of_isWeaklyConvex P hfLoss_wc hfLoss_int hρ_int
  obtain ⟨y₀, hy₀U⟩ := hy₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hU_open y₀ hy₀U
  let ρ_bar : ℝ := ∫ s, ρ s ∂P
  let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
  let h : E → ℝ := fun z ↦ f z + (ρ_bar / 2) * ‖z‖ ^ 2
  have hh_conv : ConvexOn ℝ univ h := NonsmoothOptimization.isWeaklyConvex_iff.1 hf_wc
  have h_bdd : ∀ z ∈ Metric.ball y₀ r,
      h z ≤ (f y₀ + G_const * r) + (|ρ_bar| / 2) * (‖y₀‖ + r) ^ 2 := by
    intro z hz
    have hzU : z ∈ U := hr_sub hz
    have hz_dist : ‖z - y₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hlip := abs_integral_fLoss_sub_le P hU_conv hG_bd
      (fun s w _ ↦ (hfLoss_wc s).isLocallyLipschitzAt (hfLoss_cont s) w) hzU hy₀U
      (hfLoss_int z) (hfLoss_int y₀) hG_int
    rw [← hf_eq z, ← hf_eq y₀] at hlip
    have hf_ub : f z ≤ f y₀ + G_const * r := by
      have hG_nn : 0 ≤ G_const := Real.sqrt_nonneg _
      have h1 : (∫ s, G s ∂P) * ‖z - y₀‖ ≤ G_const * r :=
        mul_le_mul hG_mean hz_dist.le (norm_nonneg _) hG_nn
      linarith [(abs_le.1 hlip).2]
    have hnorm_z : ‖z‖ ≤ ‖y₀‖ + r := by
      calc ‖z‖ = ‖y₀ + (z - y₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖y₀‖ + ‖z - y₀‖ := norm_add_le _ _
        _ ≤ ‖y₀‖ + r := by linarith
    have hq_ub : (ρ_bar / 2) * ‖z‖ ^ 2 ≤ (|ρ_bar| / 2) * (‖y₀‖ + r) ^ 2 := by
      calc (ρ_bar / 2) * ‖z‖ ^ 2 ≤ (|ρ_bar| / 2) * ‖z‖ ^ 2 := by
            gcongr; exact le_abs_self ρ_bar
        _ ≤ (|ρ_bar| / 2) * (‖y₀‖ + r) ^ 2 := by gcongr
    dsimp only [h]
    linarith
  have hh_cont : Continuous h := continuous_of_convexOn_univ_of_bddAbove_ball hh_conv hr h_bdd
  rw [show f = fun z ↦ h z - (ρ_bar / 2) * ‖z‖ ^ 2 from funext fun z ↦ by dsimp only [h]; ring]
  exact hh_cont.sub (continuous_const.mul (continuous_norm.pow 2))

end ContinuityAndMeasurability

/-! ### Weakly convex Moreau envelope & proximal regularity -/

section WeakMoreauRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_affine_minorant_of_isPhiAssum {lam : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y : E, ((ℓ y + c₀ : ℝ) : EReal) ≤ φ y := by
  let t : ℝ := if φ 0 = ⊤ then 0 else (φ 0).toReal - 1
  have ht : (t : EReal) < φ 0 := by
    by_cases h0 : φ 0 = ⊤
    · simp [t, h0]
    · simp only [t, h0, ↓reduceIte]
      exact (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq
        (EReal.coe_toReal h0 (hφ.isProper.ne_bot 0))
  obtain ⟨ℓ, c₀, hle, _⟩ :=
    TauCeti.exists_affine_le_of_lt hφ.convex_epigraph hφ.lsc hφ.isProper.ne_bot ht
  exact ⟨ℓ, c₀, hle⟩

omit [InnerProductSpace ℝ E] in
private lemma shiftedComposite_isProper' (κ : ℝ) (f : E → ℝ) {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ) :
    VariationalAnalysis.IsProperPotential (shiftedComposite κ f φ) :=
  ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hφ.ne_bot z⟩,
   let ⟨z₀, hz₀⟩ := hφ.exists_ne_top
   ⟨z₀, EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩⟩

private lemma shiftedComposite_lsc' {κ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf_cont : Continuous f) (hφ : IsPhiAssum lam φ) :
    LowerSemicontinuous (shiftedComposite κ f φ) :=
  lowerSemicontinuous_coe_add (hf_cont.add (continuous_const.mul (continuous_norm.pow 2)))
    hφ.lsc hφ.isProper.ne_bot

private lemma shiftedComposite_convex' {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hφ : IsPhiAssum lam φ) :
    Convex ℝ {q : E × ℝ | shiftedComposite (shiftMod ρ lam) f φ q.1 ≤ q.2} := by
  have hstr := (isStronglyConvexWith_compositeEReal hf hφ.isStronglyConvex
    hφ.isProper.ne_bot).mono (ε₁ := -shiftMod ρ lam)
    (by rw [shiftMod_def]; linarith [le_max_right (0 : ℝ) (ρ - lam)])
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hstr
  have heq :
      {q : E × ℝ | shiftedComposite (shiftMod ρ lam) f φ q.1 ≤ q.2} =
        {p : E × ℝ |
          TauCeti.erealCompositeObj f φ p.1 -
            (((-shiftMod ρ lam) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    ext ⟨z, r⟩
    have hbot : ∀ w, φ w ≠ ⊥ := hφ.isProper.ne_bot
    simp only [Set.mem_ofPred_eq]
    rw [shiftedComposite_def, TauCeti.erealCompositeObj_def]
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.coe_add_top, EReal.coe_add_top, EReal.top_sub_coe]
    · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  rwa [heq]

private lemma shiftMod_pos_cond' {ρ lam η : ℝ} (hcond : η * (ρ - lam) < 1) :
    0 < 1 - shiftMod ρ lam * η := by
  rw [shiftMod_def]
  rcases le_total 0 (ρ - lam) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

variable [CompleteSpace E]

private lemma norm_proximalOp_compositeEReal_sub_le {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1)
    (x y : E) :
    ‖VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x -
        VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η y‖ ≤
      (1 - shiftMod ρ lam * (η : ℝ))⁻¹ * ‖x - y‖ := by
  have hκη : 0 < 1 - shiftMod ρ lam * (η : ℝ) := shiftMod_pos_cond' hcond
  have hσ : 0 < Real.toNNReal ((η : ℝ) / (1 - shiftMod ρ lam * (η : ℝ))) :=
    Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hη) hκη)
  have hlip := VariationalAnalysis.lipschitzWith_one_proximalOp
    (shiftedComposite_isProper' (shiftMod ρ lam) f hφ.isProper)
    (shiftedComposite_convex' hf hφ)
    (shiftedComposite_lsc' hf_cont hφ) hσ
  rw [proximalOp_compositeEReal_eq_shifted hf hf_cont hφ hη hcond x,
    proximalOp_compositeEReal_eq_shifted hf hf_cont hφ hη hcond y]
  have hdist := hlip.dist_le_mul ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • x)
    ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hκη.le)] at hdist
  exact hdist

private lemma continuous_proximalOp_compositeEReal {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) :
    Continuous (VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := (1 - shiftMod ρ lam * (η : ℝ))⁻¹
  have hC : 0 < C := inv_pos.2 (shiftMod_pos_cond' hcond)
  refine ⟨ε / C, div_pos hε hC, fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  calc ‖VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x -
        VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x₀‖
      ≤ C * ‖x - x₀‖ :=
        norm_proximalOp_compositeEReal_sub_le hf hf_cont hφ hη hcond x x₀
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

private lemma continuous_toReal_moreauYosida_compositeEReal {ρ lam : ℝ} {f : E → ℝ}
    {φ : E → EReal} (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) :
    Continuous
      (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) :=
  continuous_iff_continuousAt.2 fun x ↦
    (hasGradientAt_toReal_moreauYosida_compositeEReal hf hf_cont hφ hη hcond x).continuousAt

private lemma continuous_gradient_toReal_moreauYosida_compositeEReal {ρ lam : ℝ} {f : E → ℝ}
    {φ : E → EReal} (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) :
    Continuous
        (gradient
          (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal)) := by
  have heq :
      gradient (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) =
        fun x ↦
          (η : ℝ)⁻¹ •
            (x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x) :=
    funext (gradient_toReal_moreauYosida_compositeEReal hf hf_cont hφ hη hcond)
  rw [heq]
  exact continuous_const.smul
    (continuous_id.sub (continuous_proximalOp_compositeEReal hf hf_cont hφ hη hcond))

end WeakMoreauRegularity

/-! ### Stochastic quadratic-growth Fubini and almost-everywhere helpers -/

section StochasticHelpers

private lemma ae_comp_of_hasLaw {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {μ : Measure Ω} {P : Measure 𝒮} {Y : Ω → 𝒮} (hYm : Measurable Y)
    (hY : ProbabilityTheory.HasLaw Y P μ) {p : 𝒮 → Prop} (hp : ∀ᵐ s ∂P, p s) :
    ∀ᵐ ω ∂μ, p (Y ω) := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hpre : μ (Y ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hYm hN_meas, hY.map_eq, hN_null]
  exact ae_iff.2 (measure_mono_null (fun ω hω ↦ hN_sub hω) hpre)

private lemma integrable_comp_of_indepFun_of_norm_le_add_mul_sq
    {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [BorelSpace E] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} (hhm : Measurable h) (hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P)
    {x₀ : E} {A B : ℝ} (hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤ A + B * ‖x - x₀‖ ^ 2)
    (hX2 : Integrable (fun ω ↦ ‖X ω - x₀‖ ^ 2) μ) :
    Integrable (fun ω ↦ h (X ω, Y ω)) μ := by
  have hφ : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod P := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY.map_eq]
  have h_aesm_norm : AEStronglyMeasurable (fun x : E ↦ ∫ s, ‖h (x, s)‖ ∂P) (μ.map X) :=
    hhm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  let g : E → ℝ := fun x ↦ A + B * ‖x - x₀‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  have h_dom : Integrable g (μ.map X) :=
    (integrable_map_measure hg_cont.measurable.aestronglyMeasurable hX.aemeasurable).2
      ((integrable_const A).add (hX2.const_mul B))
  have h_prod : Integrable h ((μ.map X).prod P) := by
    refine (integrable_prod_iff hhm.aestronglyMeasurable).2 ⟨Eventually.of_forall hh_int, ?_⟩
    exact h_dom.mono' h_aesm_norm (Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ ∫ s, ‖h (x, s)‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      exact hh_le x)
  rw [← hmap] at h_prod
  exact (integrable_map_measure hhm.aestronglyMeasurable hφ).1 h_prod

private lemma integrable_and_integral_mul_of_indepFun
    {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [BorelSpace E] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hYm : Measurable Y) (hY : ProbabilityTheory.HasLaw Y P μ)
    (hXY : ProbabilityTheory.IndepFun X Y μ) {ψ : 𝒮 → ℝ} (hψ : Integrable ψ P)
    {φ : E → ℝ} (hφm : Measurable φ) {y₀ : E} {A B : ℝ}
    (hφ_bd : ∀ x : E, ‖φ x‖ ≤ A + B * ‖x - y₀‖ ^ 2)
    (hX2 : Integrable (fun ω ↦ ‖X ω - y₀‖ ^ 2) μ) :
    Integrable (fun ω ↦ ψ (Y ω) * φ (X ω)) μ ∧
      ∫ ω, ψ (Y ω) * φ (X ω) ∂μ = (∫ s, ψ s ∂P) * ∫ ω, φ (X ω) ∂μ := by
  let ψm : 𝒮 → ℝ := hψ.aestronglyMeasurable.mk ψ
  have hψ_ae : ψ =ᵐ[P] ψm := hψ.aestronglyMeasurable.ae_eq_mk
  have hψm_meas : Measurable ψm := hψ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψm_int : Integrable ψm P := hψ.congr hψ_ae
  have hψ_ae_ω : (fun ω ↦ ψ (Y ω)) =ᵐ[μ] (fun ω ↦ ψm (Y ω)) :=
    ae_comp_of_hasLaw hYm hY hψ_ae
  have hprod_ae : (fun ω ↦ ψ (Y ω) * φ (X ω)) =ᵐ[μ] (fun ω ↦ ψm (Y ω) * φ (X ω)) :=
    hψ_ae_ω.mono fun ω hω ↦ by simp [hω]
  let h : E × 𝒮 → ℝ := fun p ↦ ψm p.2 * φ p.1
  have hhm : Measurable h := (hψm_meas.comp measurable_snd).mul (hφm.comp measurable_fst)
  have hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P := fun x ↦ hψm_int.mul_const (φ x)
  have hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤
      (∫ s, ‖ψ s‖ ∂P) * A + ((∫ s, ‖ψ s‖ ∂P) * B) * ‖x - y₀‖ ^ 2 := fun x ↦ by
    have h1 : (∫ s, ‖ψm s * φ x‖ ∂P) = (∫ s, ‖ψm s‖ ∂P) * ‖φ x‖ := by
      simp_rw [norm_mul, integral_mul_const]
    have hψ_norm_eq : ∫ s, ‖ψm s‖ ∂P = ∫ s, ‖ψ s‖ ∂P :=
      integral_congr_ae (hψ_ae.symm.mono fun s hs ↦ by simp [hs])
    have hψ_nn : 0 ≤ ∫ s, ‖ψ s‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    dsimp only [h]
    rw [h1, hψ_norm_eq]
    calc (∫ s, ‖ψ s‖ ∂P) * ‖φ x‖
        ≤ (∫ s, ‖ψ s‖ ∂P) * (A + B * ‖x - y₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hφ_bd x) hψ_nn
      _ = (∫ s, ‖ψ s‖ ∂P) * A + ((∫ s, ‖ψ s‖ ∂P) * B) * ‖x - y₀‖ ^ 2 := by ring
  have hint_m : Integrable (fun ω ↦ ψm (Y ω) * φ (X ω)) μ :=
    integrable_comp_of_indepFun_of_norm_le_add_mul_sq hX hY hXY hhm hh_int hh_le hX2
  have heq_m : ∫ ω, ψm (Y ω) * φ (X ω) ∂μ = (∫ s, ψm s ∂P) * ∫ ω, φ (X ω) ∂μ := by
    rw [integral_comp_indepFun_eq hX hY hXY hhm hint_m]
    have heq_s : ∀ x : E, ∫ s, h (x, s) ∂P = (∫ s, ψm s ∂P) * φ x := fun x ↦ by
      dsimp only [h]
      exact integral_mul_const (φ x) ψm
    simp_rw [heq_s, integral_const_mul]
  refine ⟨hint_m.congr hprod_ae.symm, ?_⟩
  rw [integral_congr_ae hprod_ae, heq_m, integral_congr_ae hψ_ae.symm]

private lemma integrable_and_integral_fLoss_of_indepFun
    {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E]
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {fLoss : E → 𝒮 → ℝ} {ρ G : 𝒮 → ℝ} {f : E → ℝ}
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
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
        have hsub := abs_fLoss_sub_le_of_isWeaklyConvex hU_conv hG_bd (hfLoss_cont s)
          (hfLoss_wc s) hx hy₀U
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

end StochasticHelpers

/-! ### Pointwise step bounds and Moreau-envelope convergence rate -/

section DavisWeaklyConvexTheorem

private lemma proxSPSNext_norm_sub_sq_bound {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam α₀ c₀ : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) {U : Set E} (hU_conv : Convex ℝ U)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ} (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    {ρ : 𝒮 → ℝ} (hfLoss_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_pos : ∀ s, 0 < ρ s) {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    (hα₀ : 0 < α₀) {ℓ : E →L[ℝ] ℝ} (hℓ_minor : ∀ y : E, ((ℓ y + c₀ : ℝ) : EReal) ≤ φ y)
    {y₀ x : E} (hy₀ : φ y₀ ≠ ⊤) (hy₀U : y₀ ∈ U) (hxU : x ∈ U) {s : 𝒮}
    (hg : gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x) :
    ‖proxSPSNext fLoss gSel C φ α₀ x s - y₀‖ ^ 2 ≤
      (2 * α₀ ^ 2 * ‖ℓ‖ ^ 2 +
        2 * α₀ * ((φ y₀).toReal + |ℓ y₀| + |c₀| + (1 / 2 : ℝ) * ‖ℓ‖ ^ 2)) +
        (1 + α₀ * 2) * ‖x - y₀‖ ^ 2 + (α₀ + 2 * α₀ ^ 2) * G s ^ 2 +
        α₀ * (ρ s * ‖x - y₀‖ ^ 2) := by
  set xNext := proxSPSNext fLoss gSel C φ α₀ x s
  set g := gSel x s
  have hxNext_top : φ xNext ≠ ⊤ := apply_proxSPSNext_ne_top fLoss gSel C hφ hα₀ x s
  have hbasic := proxSPSNext_basic_ineq fLoss gSel C hφ hα₀ x s hy₀
  change (1 + α₀ * lam) * ‖xNext - y₀‖ ^ 2 ≤
      ‖x - y₀‖ ^ 2 - ‖xNext - x‖ ^ 2 +
        2 * α₀ * ((psiModel (fun z ↦ fLoss z s) g (C s) φ x y₀).toReal -
          (psiModel (fun z ↦ fLoss z s) g (C s) φ x xNext).toReal) at hbasic
  have hlam_ge : ‖xNext - y₀‖ ^ 2 ≤ (1 + α₀ * lam) * ‖xNext - y₀‖ ^ 2 := by
    have hnn : 0 ≤ α₀ * lam * ‖xNext - y₀‖ ^ 2 :=
      mul_nonneg (mul_nonneg hα₀.le hφ.nonneg) (sq_nonneg _)
    linarith only [hnn]
  rw [toReal_psiModel_eq hy₀ (hφ.isProper.ne_bot y₀),
    toReal_psiModel_eq hxNext_top (hφ.isProper.ne_bot xNext)] at hbasic
  have hfM_y₀ := fModel_le_add_weak_convex hC_lb (hρ_pos s).le (hfLoss_cont s)
    (hfLoss_wc s) hg y₀
  have hfM_xNext := fModel_self_sub_fModel_le hC_lb hG_bd hxU hg xNext
  rw [fModel_self_of_hasLowerBound hC_lb g x s] at hfM_xNext
  have hdiff_f := abs_fLoss_sub_le_of_isWeaklyConvex hU_conv hG_bd (hfLoss_cont s)
    (hfLoss_wc s) hxU hy₀U
  have hf_y₀ : fLoss y₀ s - fLoss x s ≤ G s * ‖x - y₀‖ := by
    linarith only [(abs_le.1 hdiff_f).1]
  have hℓ_xNext : ℓ xNext + c₀ ≤ (φ xNext).toReal := by
    have hmin := hℓ_minor xNext
    rwa [← EReal.coe_toReal hxNext_top (hφ.isProper.ne_bot xNext), EReal.coe_le_coe_iff] at hmin
  have hℓ_sub : -(φ xNext).toReal ≤ ‖ℓ‖ * ‖x - xNext‖ + ‖ℓ‖ * ‖x - y₀‖ + |ℓ y₀| + |c₀| := by
    have hℓ_id : ℓ xNext = ℓ (xNext - x) + ℓ (x - y₀) + ℓ y₀ := by
      rw [← map_add, ← map_add]; congr 1; abel
    have h1 : |ℓ (xNext - x)| ≤ ‖ℓ‖ * ‖x - xNext‖ := by
      have hle := ℓ.le_opNorm (xNext - x)
      rw [Real.norm_eq_abs, norm_sub_rev] at hle
      exact hle
    have h2 : |ℓ (x - y₀)| ≤ ‖ℓ‖ * ‖x - y₀‖ := by
      simpa [Real.norm_eq_abs] using ℓ.le_opNorm (x - y₀)
    linarith only [hℓ_xNext, hℓ_id, h1, h2, neg_abs_le (ℓ (xNext - x)),
      neg_abs_le (ℓ (x - y₀)), neg_abs_le (ℓ y₀), neg_abs_le c₀]
  have hmod_diff :
      fModel (fun z ↦ fLoss z s) g (C s) x y₀ + (φ y₀).toReal -
        (fModel (fun z ↦ fLoss z s) g (C s) x xNext + (φ xNext).toReal) ≤
      G s * ‖x - y₀‖ + (ρ s / 2) * ‖x - y₀‖ ^ 2 + G s * ‖x - xNext‖ +
        (φ y₀).toReal + ‖ℓ‖ * ‖x - xNext‖ + ‖ℓ‖ * ‖x - y₀‖ + |ℓ y₀| + |c₀| := by
    rw [norm_sub_rev y₀ x] at hfM_y₀
    linarith only [hfM_y₀, hfM_xNext, hf_y₀, hℓ_sub]
  have hmod_mul := mul_le_mul_of_nonneg_left hmod_diff (show 0 ≤ 2 * α₀ by positivity)
  have hsq_u : -‖xNext - x‖ ^ 2 + 2 * α₀ * (G s + ‖ℓ‖) * ‖x - xNext‖ ≤
      2 * α₀ ^ 2 * (G s ^ 2 + ‖ℓ‖ ^ 2) := by
    rw [norm_sub_rev xNext x]
    have hcs : 0 ≤ (‖x - xNext‖ - α₀ * (G s + ‖ℓ‖)) ^ 2 := sq_nonneg _
    have h2ab : (G s + ‖ℓ‖) ^ 2 ≤ 2 * (G s ^ 2 + ‖ℓ‖ ^ 2) := by
      nlinarith [sq_nonneg (G s - ‖ℓ‖)]
    nlinarith [sq_nonneg α₀]
  have hG_prod : 2 * α₀ * (G s * ‖x - y₀‖) ≤ α₀ * G s ^ 2 + α₀ * ‖x - y₀‖ ^ 2 := by
    nlinarith [sq_nonneg (G s - ‖x - y₀‖), hα₀]
  have hℓ_prod : 2 * α₀ * (‖ℓ‖ * ‖x - y₀‖) ≤ α₀ * ‖ℓ‖ ^ 2 + α₀ * ‖x - y₀‖ ^ 2 := by
    nlinarith [sq_nonneg (‖ℓ‖ - ‖x - y₀‖), hα₀]
  have hlin_alg :
      2 * α₀ * (G s * ‖x - y₀‖ + ρ s / 2 * ‖x - y₀‖ ^ 2 + G s * ‖x - xNext‖ +
        (φ y₀).toReal + ‖ℓ‖ * ‖x - xNext‖ + ‖ℓ‖ * ‖x - y₀‖ + |ℓ y₀| + |c₀|) =
      2 * α₀ * (G s * ‖x - y₀‖) + α₀ * (ρ s * ‖x - y₀‖ ^ 2) +
        2 * α₀ * (G s + ‖ℓ‖) * ‖x - xNext‖ + 2 * α₀ * (‖ℓ‖ * ‖x - y₀‖) +
        2 * α₀ * ((φ y₀).toReal + |ℓ y₀| + |c₀|) := by
    ring
  linarith only [hlam_ge, hbasic, hmod_mul, hlin_alg, hsq_u, hG_prod, hℓ_prod]

private lemma one_step_moreau_pointwise_bound {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam ρ_bar G_const α₀ : ℝ}
    {φ : E → EReal} (hφ : IsPhiAssum lam φ) {U : Set E}
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ} (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    {ρ : 𝒮 → ℝ} (hfLoss_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_pos : ∀ s, 0 < ρ s) {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    {f : E → ℝ} (hf_wc : NonsmoothOptimization.IsWeaklyConvex ρ_bar f) (hf_cont : Continuous f)
    (hρ_bar_pos : 0 < ρ_bar) (hα₀ : 0 < α₀)
    (hf_lip : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ G_const * ‖x - y‖)
    {η : ℝ≥0} (hη_pos : 0 < η) (hη_coe : (η : ℝ) = (2 * ρ_bar)⁻¹)
    (hη_cond : (η : ℝ) * (ρ_bar - lam) < 1)
    {x : E} (hxU : x ∈ U) (s : 𝒮)
    (hg : gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hxNextU : proxSPSNext fLoss gSel C φ α₀ x s ∈ U) :
    let xNext := proxSPSNext fLoss gSel C φ α₀ x s
    let xHat := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x
    let env : E → ℝ :=
      fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    env xNext - env x ≤
      ρ_bar * (-(1 - 2 * α₀ * ρ_bar) * ‖xNext - x‖ ^ 2 +
        2 * α₀ * (G s + G_const) * ‖xNext - x‖ +
        α₀ * (ρ s - 2 * ρ_bar) * ‖x - xHat‖ ^ 2 +
        2 * α₀ * ((fLoss xHat s - f xHat) + (f x - fLoss x s))) := by
  intro xNext xHat env
  set g := gSel x s
  have hxNext_top : φ xNext ≠ ⊤ := apply_proxSPSNext_ne_top fLoss gSel C hφ hα₀ x s
  have hxHat_top : φ xHat ≠ ⊤ :=
    apply_phi_proximalOp_compositeEReal_ne_top hf_wc hf_cont hφ hη_pos hη_cond x
  have henv_xNext := toReal_moreauYosida_compositeEReal_le hf_wc hf_cont hφ hη_pos hη_cond
    xNext xHat hxHat_top
  have henv_x := toReal_moreauYosida_compositeEReal_eq hf_wc hf_cont hφ hη_pos hη_cond x
  have h2η_xNext : ‖xNext - xHat‖ ^ 2 / (2 * (η : ℝ)) = ρ_bar * ‖xNext - xHat‖ ^ 2 := by
    rw [hη_coe]; field_simp [hρ_bar_pos.ne']
  have h2η_x : ‖x - xHat‖ ^ 2 / (2 * (η : ℝ)) = ρ_bar * ‖x - xHat‖ ^ 2 := by
    rw [hη_coe]; field_simp [hρ_bar_pos.ne']
  change env xNext ≤ TauCeti.compositeObj f φ xHat + ‖xNext - xHat‖ ^ 2 / (2 * (η : ℝ))
    at henv_xNext
  change env x = TauCeti.compositeObj f φ xHat + ‖x - xHat‖ ^ 2 / (2 * (η : ℝ)) at henv_x
  have henv_diff : env xNext - env x ≤ ρ_bar * (‖xNext - xHat‖ ^ 2 - ‖x - xHat‖ ^ 2) := by
    linarith only [henv_xNext, henv_x, h2η_xNext, h2η_x]
  have hbasic := proxSPSNext_basic_ineq fLoss gSel C hφ hα₀ x s hxHat_top
  change (1 + α₀ * lam) * ‖xNext - xHat‖ ^ 2 ≤
      ‖x - xHat‖ ^ 2 - ‖xNext - x‖ ^ 2 +
        2 * α₀ * ((psiModel (fun z ↦ fLoss z s) g (C s) φ x xHat).toReal -
          (psiModel (fun z ↦ fLoss z s) g (C s) φ x xNext).toReal) at hbasic
  have hlam_ge : ‖xNext - xHat‖ ^ 2 ≤ (1 + α₀ * lam) * ‖xNext - xHat‖ ^ 2 := by
    have hnn : 0 ≤ α₀ * lam * ‖xNext - xHat‖ ^ 2 :=
      mul_nonneg (mul_nonneg hα₀.le hφ.nonneg) (sq_nonneg _)
    linarith only [hnn]
  rw [toReal_psiModel_eq hxHat_top (hφ.isProper.ne_bot xHat),
    toReal_psiModel_eq hxNext_top (hφ.isProper.ne_bot xNext)] at hbasic
  have hfM_xHat := fModel_le_add_weak_convex hC_lb (hρ_pos s).le (hfLoss_cont s)
    (hfLoss_wc s) hg xHat
  have hfM_xNext := fModel_self_sub_fModel_le hC_lb hG_bd hxU hg xNext
  rw [fModel_self_of_hasLowerBound hC_lb g x s] at hfM_xNext
  have hmin_xHat := compositeReal_proximalOp_add_le hf_wc hf_cont hφ hη_pos hη_cond
    x xNext hxNext_top
  change TauCeti.compositeObj f φ xHat + ‖x - xHat‖ ^ 2 / (2 * (η : ℝ)) ≤
      TauCeti.compositeObj f φ xNext + ‖x - xNext‖ ^ 2 / (2 * (η : ℝ)) at hmin_xHat
  have h2η_xp : ‖x - xNext‖ ^ 2 / (2 * (η : ℝ)) = ρ_bar * ‖x - xNext‖ ^ 2 := by
    rw [hη_coe]; field_simp [hρ_bar_pos.ne']
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, h2η_x, h2η_xp] at hmin_xHat
  have hφ_diff : (φ xHat).toReal - (φ xNext).toReal ≤
      f xNext - f xHat + ρ_bar * ‖xNext - x‖ ^ 2 - ρ_bar * ‖x - xHat‖ ^ 2 := by
    rw [norm_sub_rev xNext x]; linarith only [hmin_xHat]
  have hf_diff : f xNext - f x ≤ G_const * ‖xNext - x‖ :=
    (abs_le.1 (hf_lip xNext hxNextU x hxU)).2
  rw [norm_sub_rev x xNext] at hfM_xNext
  rw [norm_sub_rev xHat x] at hfM_xHat
  have hcomb :
      fModel (fun z ↦ fLoss z s) g (C s) x xHat + (φ xHat).toReal -
        (fModel (fun z ↦ fLoss z s) g (C s) x xNext + (φ xNext).toReal) ≤
      (fLoss xHat s - f xHat) + (f x - fLoss x s) + (ρ s / 2 - ρ_bar) * ‖x - xHat‖ ^ 2 +
        (G s + G_const) * ‖xNext - x‖ + ρ_bar * ‖xNext - x‖ ^ 2 := by
    linarith only [hfM_xHat, hfM_xNext, hφ_diff, hf_diff]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 * α₀ by positivity)
  have halg₁ :
      2 * α₀ * ((fLoss xHat s - f xHat) + (f x - fLoss x s) +
        (ρ s / 2 - ρ_bar) * ‖x - xHat‖ ^ 2 + (G s + G_const) * ‖xNext - x‖ +
        ρ_bar * ‖xNext - x‖ ^ 2) =
      2 * α₀ * ρ_bar * ‖xNext - x‖ ^ 2 + 2 * α₀ * (G s + G_const) * ‖xNext - x‖ +
        α₀ * (ρ s - 2 * ρ_bar) * ‖x - xHat‖ ^ 2 +
        2 * α₀ * ((fLoss xHat s - f xHat) + (f x - fLoss x s)) := by
    ring
  have hsub_sq : ‖xNext - xHat‖ ^ 2 - ‖x - xHat‖ ^ 2 ≤
      -(1 - 2 * α₀ * ρ_bar) * ‖xNext - x‖ ^ 2 +
        2 * α₀ * (G s + G_const) * ‖xNext - x‖ +
        α₀ * (ρ s - 2 * ρ_bar) * ‖x - xHat‖ ^ 2 +
        2 * α₀ * ((fLoss xHat s - f xHat) + (f x - fLoss x s)) := by
    linarith only [hlam_ge, hbasic, hmul, halg₁]
  exact henv_diff.trans (mul_le_mul_of_nonneg_left hsub_sq hρ_bar_pos.le)

private lemma quad_complete_square_le {β α₀ g₀ g₁ u : ℝ} (hβ : 0 < β) :
    -β * u ^ 2 + 2 * α₀ * (g₀ + g₁) * u ≤
      (2 * α₀ ^ 2 / β) * (g₀ ^ 2 + g₁ ^ 2) := by
  let b : ℝ := α₀ * (g₀ + g₁)
  have hsq : 0 ≤ β * (u - b / β) ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  have hcomp : -β * u ^ 2 + 2 * b * u ≤ b ^ 2 / β := by
    have heq : b ^ 2 / β - (-β * u ^ 2 + 2 * b * u) = β * (u - b / β) ^ 2 := by
      field_simp [hβ.ne']; ring
    linarith only [hsq, heq]
  have h2ab : (g₀ + g₁) ^ 2 ≤ 2 * (g₀ ^ 2 + g₁ ^ 2) := by
    nlinarith [sq_nonneg (g₀ - g₁)]
  have hb2 : b ^ 2 / β ≤ (2 * α₀ ^ 2 / β) * (g₀ ^ 2 + g₁ ^ 2) := by
    dsimp only [b]
    rw [mul_pow, div_le_iff₀ hβ]
    calc α₀ ^ 2 * (g₀ + g₁) ^ 2
        ≤ α₀ ^ 2 * (2 * (g₀ ^ 2 + g₁ ^ 2)) := mul_le_mul_of_nonneg_left h2ab (sq_nonneg _)
      _ = (2 * α₀ ^ 2 / β * (g₀ ^ 2 + g₁ ^ 2)) * β := by field_simp [hβ.ne']
  linarith only [hcomp, hb2, show 2 * α₀ * (g₀ + g₁) * u = 2 * b * u by dsimp only [b]; ring]

/-- Full verification of Davis–Drusvyatskiy Assumption B `(B1)`–`(B4)` for the truncated
composite model `psiModel`:
- `(B1)` independent sampling: every `ProxSPS` iterate `x^k` generated under `iIndepFun S μ`
  (with measurable positive step sizes `α k > 0`, measurable `fLoss`, `gSel`, `C`, and `HasLaw
  (S k) P μ`) is independent of the fresh sample `S k` (`ProbabilityTheory.IndepFun`), has product
  joint law `μ.map (fun ω ↦ (x^k ω, S k ω)) = (μ.map (x^k)).prod P`, and stays in `U`;
- `(B2)`–`(B4)` expected exactness, quadratic upper bound, convexity on `{y | φ y ≠ ⊤}`, and the
  one-sided Lipschitz bound `fModel ... x x - fModel ... x y ≤ G s * ‖x - y‖` for all `x ∈ U` and
  `y : E` (generalizing `y ∈ U`), together with `0 ≤ √(∫ s, G s ^ 2 ∂P)` and `Integrable G P`. -/
theorem one_sided_model_reg {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {U : Set E} (hdom_sub : {y : E | φ y ≠ ⊤} ⊆ U)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ}
    (hC : HasLowerBound fLoss C)
    {ρ : 𝒮 → ℝ} (hρ_nn : ∀ s, 0 ≤ ρ s)
    (hf_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hf_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_int : Integrable ρ P)
    (hgSel : ∀ s, ∀ x ∈ U, gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    {G : 𝒮 → ℝ} (hG : IsBoundedSubgradOn fLoss U G)
    (hG2 : Integrable (fun s ↦ G s ^ 2) P)
    {f : E → ℝ} (hf_int : ∀ z : E, Integrable (fun s ↦ fLoss z s) P)
    (hf_eq : ∀ z : E, f z = ∫ s, fLoss z s ∂P)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgSel_meas : Measurable (Function.uncurry gSel))
    (hC_meas : Measurable C)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 0 < α k)
    {S : ℕ → Ω → 𝒮} (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    let ρ_bar : ℝ := ∫ s, ρ s ∂P
    let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
    let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k
    (∀ k : ℕ,
      ProbabilityTheory.HasLaw (S k) P μ ∧
      ProbabilityTheory.IndepFun (xSeq k) (S k) μ ∧
      μ.map (fun ω ↦ (xSeq k ω, S k ω)) = (μ.map (xSeq k)).prod P ∧
      ∀ ω : Ω, xSeq k ω ∈ U) ∧
      (0 ≤ G_const ∧ AEStronglyMeasurable G P ∧ Integrable G P ∧ ∫ s, G s ∂P ≤ G_const) ∧
      (∀ x ∈ U, ∀ y : E,
        ∫ s, fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x x ∂P = f x ∧
        Integrable (fun s ↦ fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x y) P ∧
        ∫ s, fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x y ∂P ≤
          f y + (ρ_bar / 2) * ‖y - x‖ ^ 2) ∧
      (∀ x ∈ U, ∀ s : 𝒮,
        ConvexOn ℝ {y : E | φ y ≠ ⊤}
          (fun y ↦ (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y).toReal)) ∧
      (∀ x ∈ U, ∀ y : E, ∀ s : 𝒮,
        fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x x -
          fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x y ≤ G s * ‖x - y‖) := by
  intro ρ_bar G_const xSeq
  have hg_meas : ∀ x ∈ U, AEStronglyMeasurable (fun s ↦ gSel x s) P := fun x _ ↦
    (hgSel_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hB234 := one_sided_model_reg_properties P hφ hC hρ_nn hf_cont
    hf_wc hρ_int hf_int hf_eq (g := gSel) (fun x hx s ↦ hgSel s x hx) hg_meas
    hC_meas.aestronglyMeasurable hG hG2
  refine ⟨fun k ↦ ?_, hB234⟩
  have hindep := indepFun_proxSPSIter_sample hφ hα hfLoss_meas hgSel_meas hC_meas x₀
    hS_meas hS_indep k
  have hx_meas : Measurable (xSeq k) :=
    measurable_proxSPSIter hφ hα hfLoss_meas hgSel_meas hC_meas x₀ hS_meas k
  have hprod : μ.map (fun ω ↦ (xSeq k ω, S k ω)) = (μ.map (xSeq k)).prod P := by
    rw [hindep.map_prod_eq_prod_map_map hx_meas.aemeasurable (hS_law k).aemeasurable,
      (hS_law k).map_eq]
  refine ⟨hS_law k, hindep, hprod, fun ω ↦ ?_⟩
  cases k with
  | zero => simpa [xSeq, proxSPSIter_zero] using hx₀
  | succ k =>
    apply hdom_sub
    exact apply_proxSPSNext_ne_top fLoss gSel C hφ (hα k) (xSeq k ω) (S k ω)

/-- Non-asymptotic Moreau-envelope stationarity rate for `proxSPSIter` on weakly convex composite
objectives: let `φ : E → EReal` satisfy `IsPhiAssum lam φ` with effective domain `{y | φ y ≠ ⊤}`
contained in an open convex set `U`, let `fLoss : E → 𝒮 → ℝ` satisfy `HasLowerBound fLoss C` with
each `fLoss · s` continuous and `ρ s`-weakly convex (`0 < ρ s`, `Integrable ρ P`), let `gSel` be a
measurable Clarke subgradient selector on `U` satisfying `IsBoundedSubgradOn fLoss U G` with
`Integrable (fun s ↦ G s ^ 2) P`, let `f x = ∫ s, fLoss x s ∂P`, and let `S : ℕ → Ω → 𝒮` be an
independent sequence of `P`-distributed samples. If `TauCeti.compositeObj f φ` is bounded below on
`{y | φ y ≠ ⊤}`, `x₀ ∈ U`, `1 ≤ K`, `0 < Δ`, and `env x₀ - sInf (TauCeti.compositeObj f φ ''
{y | φ y ≠ ⊤}) ≤ Δ` for the Moreau envelope `env` of `TauCeti.erealCompositeObj f φ` with
parameter `(2 * ρ_bar)⁻¹` (`ρ_bar = ∫ s, ρ s ∂P`), then with `G_const = √(∫ s, G s ^ 2 ∂P)` and
constant step parameter `α₀ = (2 * ρ_bar + √(4 * ρ_bar * G_const ^ 2 * K / Δ))⁻¹`, the squared
envelope gradient norm along `xSeq k ω = proxSPSIter fLoss gSel C φ (fun _ ↦ α₀) x₀ (fun i ↦ S i ω)
k` is integrable under `uniformIterateMeasure μ K` and satisfies
`∫ p, ‖gradient env (xSeq p.2.1 p.1)‖ ^ 2 ∂(uniformIterateMeasure μ K) ≤
  8 * ρ_bar * Δ / K + 16 * G_const * √(ρ_bar * Δ / K)`. -/
theorem weaklyConvex_proxSPS_moreau_rate {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hdom_sub : {y : E | φ y ≠ ⊤} ⊆ U)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ}
    (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    {ρ : 𝒮 → ℝ} (hfLoss_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_pos : ∀ s, 0 < ρ s) (hρ_int : Integrable ρ P)
    (hgSel : ∀ s, ∀ x ∈ U, gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    (hG2_int : Integrable (fun s ↦ G s ^ 2) P)
    {f : E → ℝ} (hfLoss_int : ∀ x, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x, f x = ∫ s, fLoss x s ∂P)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgSel_meas : Measurable (Function.uncurry gSel))
    (hC_meas : Measurable C)
    {S : ℕ → Ω → 𝒮} (hS_meas : ∀ k, Measurable (S k))
    (hS_law : ∀ k, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hBdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (x₀ : E) (hx₀ : x₀ ∈ U) (K : ℕ) (hK : 1 ≤ K) {Δ : ℝ} (hΔ_pos : 0 < Δ)
    (hΔ_ge : (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ)
        (Real.toNNReal (2 * ∫ s, ρ s ∂P)⁻¹) x₀).toReal -
        sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}) ≤ Δ) :
    let ρ_bar : ℝ := ∫ s, ρ s ∂P
    let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
    let α₀ : ℝ := (2 * ρ_bar + Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ))⁻¹
    let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gSel C φ (fun _ ↦ α₀) x₀ (fun i ↦ S i ω) k
    let env : E → ℝ := fun z ↦
      (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ)
        (Real.toNNReal (2 * ρ_bar)⁻¹) z).toReal
    Integrable (fun p : Ω × Fin K ↦ ‖gradient env (xSeq p.2.1 p.1)‖ ^ 2)
        (uniformIterateMeasure μ K) ∧
      ∫ p : Ω × Fin K, ‖gradient env (xSeq p.2.1 p.1)‖ ^ 2 ∂(uniformIterateMeasure μ K) ≤
        8 * ρ_bar * Δ / (K : ℝ) + 16 * G_const * Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by
  intro ρ_bar G_const α₀ xSeq env
  have hρ_bar_pos : 0 < ρ_bar := by
    have hsupp : Function.support ρ = Set.univ := Set.eq_univ_of_forall fun s ↦ (hρ_pos s).ne'
    have hpos := (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all P fun s ↦ (hρ_pos s).le) hρ_int).2
    rw [hsupp, IsProbabilityMeasure.measure_univ] at hpos
    exact hpos one_pos
  have hG_nn : 0 ≤ G_const := Real.sqrt_nonneg _
  have hG2_int_nonneg : 0 ≤ ∫ s, G s ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hG_const_sq : G_const ^ 2 = ∫ s, G s ^ 2 ∂P := Real.sq_sqrt hG2_int_nonneg
  have hGm : AEStronglyMeasurable G P :=
    aestronglyMeasurable_of_nonneg_sq_integrable hG_bd.1 hG2_int
  have hG_int : Integrable G P := integrable_of_integrable_sq P hGm hG2_int
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.succ_le_iff.1 hK)
  have hα₀_den_pos : 0 < 2 * ρ_bar + Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ) := by
    positivity
  have hα₀_pos : 0 < α₀ := inv_pos.2 hα₀_den_pos
  have hα₀_inv : α₀⁻¹ = 2 * ρ_bar + Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ) :=
    inv_inv _
  have h1_sub_eq : 1 - 2 * α₀ * ρ_bar =
      α₀ * Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ) := by
    calc 1 - 2 * α₀ * ρ_bar = α₀ * (α₀⁻¹ - 2 * ρ_bar) := by
          rw [mul_sub, mul_inv_cancel₀ hα₀_pos.ne']; ring
      _ = α₀ * Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ) := by rw [hα₀_inv]; ring
  have h1_sub_nn : 0 ≤ 1 - 2 * α₀ * ρ_bar := by rw [h1_sub_eq]; positivity
  set η : ℝ≥0 := Real.toNNReal (2 * ρ_bar)⁻¹
  have hη_pos : 0 < η := Real.toNNReal_pos.2 (by positivity)
  have hη_coe : (η : ℝ) = (2 * ρ_bar)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hη_cond : (η : ℝ) * (ρ_bar - lam) < 1 := by
    rw [hη_coe]
    have hle : (2 * ρ_bar)⁻¹ * (ρ_bar - lam) ≤ (2 * ρ_bar)⁻¹ * ρ_bar :=
      mul_le_mul_of_nonneg_left (by linarith only [hφ.nonneg]) (by positivity)
    have hhalf : (2 * ρ_bar)⁻¹ * ρ_bar = 1 / 2 := by field_simp [hρ_bar_pos.ne']
    linarith only [hle, hhalf]
  obtain ⟨y₀, hy₀⟩ := hφ.isProper.exists_ne_top
  have hy₀U : y₀ ∈ U := hdom_sub hy₀
  have hf_wc : NonsmoothOptimization.IsWeaklyConvex ρ_bar f := by
    rw [show f = fun z ↦ ∫ s, fLoss z s ∂P from funext hf_eq]
    exact isWeaklyConvex_integral_of_isWeaklyConvex P hfLoss_wc hfLoss_int hρ_int
  have hf_cont : Continuous f :=
    continuous_expectedLoss_of_boundedSubgrad hU_open hU_conv ⟨y₀, hy₀U⟩ hfLoss_cont hfLoss_wc
      hρ_int hG_bd hG2_int hfLoss_int hf_eq
  have hf_lip : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ G_const * ‖x - y‖ := by
    intro x hx y hy
    have hlip := abs_integral_fLoss_sub_le P hU_conv hG_bd
      (fun s w _ ↦ (hfLoss_wc s).isLocallyLipschitzAt (hfLoss_cont s) w) hx hy
      (hfLoss_int x) (hfLoss_int y) hG_int
    rw [← hf_eq x, ← hf_eq y] at hlip
    have hGm_le := integral_le_sqrt_integral_sq P hGm hG2_int
    exact hlip.trans (mul_le_mul_of_nonneg_right hGm_le (norm_nonneg _))
  let prox : E → E := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η
  have hprox_cont : Continuous prox :=
    continuous_proximalOp_compositeEReal hf_wc hf_cont hφ hη_pos hη_cond
  have henv_cont : Continuous env :=
    continuous_toReal_moreauYosida_compositeEReal hf_wc hf_cont hφ hη_pos hη_cond
  have hgrad_cont : Continuous (gradient env) :=
    continuous_gradient_toReal_moreauYosida_compositeEReal hf_wc hf_cont hφ hη_pos hη_cond
  let C_p : ℝ := (1 - shiftMod ρ_bar lam * (η : ℝ))⁻¹
  have hprox_lip : ∀ x y : E, ‖prox x - prox y‖ ≤ C_p * ‖x - y‖ :=
    norm_proximalOp_compositeEReal_sub_le hf_wc hf_cont hφ hη_pos hη_cond
  have hxSeq_mem_U : ∀ k ω, xSeq k ω ∈ U := fun k ω ↦ by
    cases k with
    | zero => simpa [xSeq, proxSPSIter_zero] using hx₀
    | succ k =>
      apply hdom_sub
      exact apply_proxSPSNext_ne_top fLoss gSel C hφ hα₀_pos (xSeq k ω) (S k ω)
  have hxSeq_meas : ∀ k, Measurable (xSeq k) := fun k ↦
    measurable_proxSPSIter hφ (fun _ ↦ hα₀_pos) hfLoss_meas hgSel_meas hC_meas x₀ hS_meas k
  have hxSeq_indep : ∀ k, ProbabilityTheory.IndepFun (xSeq k) (S k) μ := fun k ↦
    indepFun_proxSPSIter_sample hφ (fun _ ↦ hα₀_pos) hfLoss_meas hgSel_meas hC_meas x₀
      hS_meas hS_indep k
  let psiInf : ℝ := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
  have hpsiInf_le : ∀ z : E, φ z ≠ ⊤ → psiInf ≤ TauCeti.compositeObj f φ z :=
    fun z hz ↦ csInf_le hBdd ⟨z, hz, rfl⟩
  have henv_lb : ∀ x : E, psiInf ≤ env x := fun x ↦
    le_toReal_moreauYosida_compositeEReal hf_wc hf_cont hφ hη_pos hη_cond hpsiInf_le x
  have henv_ub : ∀ x : E,
      env x ≤ TauCeti.compositeObj f φ y₀ + ρ_bar * ‖x - y₀‖ ^ 2 := fun x ↦ by
    have hle := toReal_moreauYosida_compositeEReal_le hf_wc hf_cont hφ hη_pos hη_cond x y₀ hy₀
    change env x ≤ TauCeti.compositeObj f φ y₀ + ‖x - y₀‖ ^ 2 / (2 * (η : ℝ)) at hle
    have h2η : ‖x - y₀‖ ^ 2 / (2 * (η : ℝ)) = ρ_bar * ‖x - y₀‖ ^ 2 := by
      rw [hη_coe]; field_simp [hρ_bar_pos.ne']
    linarith only [hle, h2η]
  have henv_abs_bd : ∀ x : E,
      |env x| ≤ max |psiInf| |TauCeti.compositeObj f φ y₀| + ρ_bar * ‖x - y₀‖ ^ 2 := fun x ↦ by
    have h1 := henv_lb x
    have h2 := henv_ub x
    have hnn : 0 ≤ ρ_bar * ‖x - y₀‖ ^ 2 := by positivity
    exact abs_le.2
      ⟨by linarith only [h1, hnn, neg_abs_le psiInf,
        le_max_left |psiInf| |TauCeti.compositeObj f φ y₀|],
       by linarith only [h2, le_abs_self (TauCeti.compositeObj f φ y₀),
        le_max_right |psiInf| |TauCeti.compositeObj f φ y₀|]⟩
  obtain ⟨ℓ, c₀, hℓ_minor⟩ := exists_affine_minorant_of_isPhiAssum hφ
  have hxSeq_sq_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖xSeq k ω - y₀‖ ^ 2) μ := by
    intro k
    induction k with
    | zero =>
      simp [xSeq, proxSPSIter_zero]
    | succ k ih =>
      have hG2_ind := integrable_and_integral_mul_of_indepFun (hxSeq_meas k) (hS_meas k)
        (hS_law k) (hxSeq_indep k) hG2_int (φ := fun _ : E ↦ (1 : ℝ)) measurable_const
        (y₀ := y₀) (A := 1) (B := 0) (fun _ ↦ by norm_num) ih
      have hG2_ω : Integrable (fun ω ↦ G (S k ω) ^ 2) μ := by
        simpa using hG2_ind.1
      have hρ_ind := integrable_and_integral_mul_of_indepFun (hxSeq_meas k) (hS_meas k)
        (hS_law k) (hxSeq_indep k) hρ_int (φ := fun x : E ↦ ‖x - y₀‖ ^ 2)
        ((measurable_id.sub measurable_const).norm.pow_const 2) (y₀ := y₀) (A := 0) (B := 1)
        (fun x ↦ by simp [Real.norm_of_nonneg (sq_nonneg _)]) ih
      have hρ_ω : Integrable (fun ω ↦ ρ (S k ω) * ‖xSeq k ω - y₀‖ ^ 2) μ := hρ_ind.1
      let A₀ : ℝ := 2 * α₀ ^ 2 * ‖ℓ‖ ^ 2 +
        2 * α₀ * ((φ y₀).toReal + |ℓ y₀| + |c₀| + (1 / 2 : ℝ) * ‖ℓ‖ ^ 2)
      let A₁ : ℝ := 1 + α₀ * (2 : ℝ)
      let A₂ : ℝ := α₀ + 2 * α₀ ^ 2
      have hpt : ∀ ω : Ω, ‖xSeq (k + 1) ω - y₀‖ ^ 2 ≤
          A₀ + A₁ * ‖xSeq k ω - y₀‖ ^ 2 + A₂ * G (S k ω) ^ 2 +
            α₀ * (ρ (S k ω) * ‖xSeq k ω - y₀‖ ^ 2) := fun ω ↦ by
        dsimp only [A₀, A₁, A₂, xSeq]
        rw [proxSPSIter_succ]
        exact proxSPSNext_norm_sub_sq_bound hφ hU_conv hC_lb hfLoss_cont hfLoss_wc hρ_pos
          hG_bd hα₀_pos hℓ_minor hy₀ hy₀U (hxSeq_mem_U k ω) (hgSel (S k ω) _ (hxSeq_mem_U k ω))
      have hmeas_succ : Measurable (fun ω ↦ ‖xSeq (k + 1) ω - y₀‖ ^ 2) :=
        ((hxSeq_meas (k + 1)).sub measurable_const).norm.pow_const 2
      have hrhs_int : Integrable (fun ω ↦ A₀ + A₁ * ‖xSeq k ω - y₀‖ ^ 2 + A₂ * G (S k ω) ^ 2 +
          α₀ * (ρ (S k ω) * ‖xSeq k ω - y₀‖ ^ 2)) μ :=
        (((integrable_const A₀).add (ih.const_mul A₁)).add (hG2_ω.const_mul A₂)).add
          (hρ_ω.const_mul α₀)
      refine hrhs_int.mono' hmeas_succ.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ω
  have hprox_sq_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖prox (xSeq k ω) - y₀‖ ^ 2) μ := fun k ↦ by
    have hmeas : Measurable (fun ω ↦ ‖prox (xSeq k ω) - y₀‖ ^ 2) :=
      (((hprox_cont.measurable.comp (hxSeq_meas k)).sub measurable_const).norm).pow_const 2
    have hbd : ∀ ω : Ω, ‖prox (xSeq k ω) - y₀‖ ^ 2 ≤
        2 * ‖prox y₀ - y₀‖ ^ 2 + 2 * C_p ^ 2 * ‖xSeq k ω - y₀‖ ^ 2 := fun ω ↦ by
      have htri : ‖prox (xSeq k ω) - y₀‖ ≤ ‖prox y₀ - y₀‖ + C_p * ‖xSeq k ω - y₀‖ := by
        calc ‖prox (xSeq k ω) - y₀‖
            = ‖(prox (xSeq k ω) - prox y₀) + (prox y₀ - y₀)‖ := by congr 1; abel
          _ ≤ ‖prox (xSeq k ω) - prox y₀‖ + ‖prox y₀ - y₀‖ := norm_add_le _ _
          _ ≤ C_p * ‖xSeq k ω - y₀‖ + ‖prox y₀ - y₀‖ := by gcongr; exact hprox_lip _ _
          _ = _ := add_comm _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖prox y₀ - y₀‖ - C_p * ‖xSeq k ω - y₀‖)]
    refine ((integrable_const (2 * ‖prox y₀ - y₀‖ ^ 2)).add
      ((hxSeq_sq_int k).const_mul (2 * C_p ^ 2))).mono' hmeas.aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbd ω
  have henv_int : ∀ k : ℕ, Integrable (fun ω ↦ env (xSeq k ω)) μ := fun k ↦ by
    have hmeas : Measurable (fun ω ↦ env (xSeq k ω)) :=
      henv_cont.measurable.comp (hxSeq_meas k)
    refine ((integrable_const (max |psiInf| |TauCeti.compositeObj f φ y₀|)).add
      ((hxSeq_sq_int k).const_mul ρ_bar)).mono' hmeas.aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact henv_abs_bd (xSeq k ω)
  have hgrad_sq_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖gradient env (xSeq k ω)‖ ^ 2) μ := fun k ↦ by
    have hmeas : Measurable (fun ω ↦ ‖gradient env (xSeq k ω)‖ ^ 2) :=
      ((hgrad_cont.measurable.comp (hxSeq_meas k)).norm).pow_const 2
    have hbd : ∀ ω : Ω, ‖gradient env (xSeq k ω)‖ ^ 2 ≤
        (η : ℝ)⁻¹ ^ 2 * (2 * ‖xSeq k ω - y₀‖ ^ 2 + 2 * ‖prox (xSeq k ω) - y₀‖ ^ 2) := fun ω ↦ by
      have hnorm := norm_sub_proximalOp_compositeEReal_eq hf_wc hf_cont hφ hη_pos hη_cond (xSeq k ω)
      have hinv : ‖gradient env (xSeq k ω)‖ = (η : ℝ)⁻¹ * ‖xSeq k ω - prox (xSeq k ω)‖ := by
        have hηr : (0 : ℝ) < η := NNReal.coe_pos.2 hη_pos
        dsimp only [env, prox]
        rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hηr.ne', one_mul]
      have htri : ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 ≤
          2 * ‖xSeq k ω - y₀‖ ^ 2 + 2 * ‖prox (xSeq k ω) - y₀‖ ^ 2 := by
        have h1 : ‖xSeq k ω - prox (xSeq k ω)‖ ≤ ‖xSeq k ω - y₀‖ + ‖prox (xSeq k ω) - y₀‖ := by
          calc ‖xSeq k ω - prox (xSeq k ω)‖
              = ‖(xSeq k ω - y₀) - (prox (xSeq k ω) - y₀)‖ := by congr 1; abel
            _ ≤ ‖xSeq k ω - y₀‖ + ‖prox (xSeq k ω) - y₀‖ := norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖xSeq k ω - y₀‖ - ‖prox (xSeq k ω) - y₀‖)]
      rw [hinv, mul_pow]
      exact mul_le_mul_of_nonneg_left htri (sq_nonneg _)
    refine ((((hxSeq_sq_int k).const_mul 2).add ((hprox_sq_int k).const_mul 2)).const_mul
      ((η : ℝ)⁻¹ ^ 2)).mono' hmeas.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbd ω
  have hf_int_of_mem : ∀ (X : Ω → E), Measurable X → (∀ ω, X ω ∈ U) →
      Integrable (fun ω ↦ ‖X ω - y₀‖ ^ 2) μ → Integrable (fun ω ↦ f (X ω)) μ := by
    intro X hX hXU hX2
    have hbd : ∀ ω : Ω, ‖f (X ω)‖ ≤ (|f y₀| + G_const) + G_const * ‖X ω - y₀‖ ^ 2 := fun ω ↦ by
      have hlip := hf_lip (X ω) (hXU ω) y₀ hy₀U
      have hnorm : ‖X ω - y₀‖ ≤ 1 + ‖X ω - y₀‖ ^ 2 := by
        nlinarith [norm_nonneg (X ω - y₀), sq_nonneg (‖X ω - y₀‖ - 1)]
      rw [Real.norm_eq_abs]
      calc |f (X ω)| = |f y₀ + (f (X ω) - f y₀)| := by ring_nf
        _ ≤ |f y₀| + |f (X ω) - f y₀| := abs_add_le _ _
        _ ≤ |f y₀| + G_const * ‖X ω - y₀‖ := by gcongr
        _ ≤ |f y₀| + G_const * (1 + ‖X ω - y₀‖ ^ 2) := by gcongr
        _ = (|f y₀| + G_const) + G_const * ‖X ω - y₀‖ ^ 2 := by ring
    refine ((integrable_const (|f y₀| + G_const)).add
      (hX2.const_mul G_const)).mono' (hf_cont.measurable.comp hX).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ hbd ω)
  have hstep : ∀ k : ℕ,
      ∫ ω, env (xSeq (k + 1) ω) ∂μ - ∫ ω, env (xSeq k ω) ∂μ ≤
        -(α₀ / 4) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ +
          (if G_const = 0 then 0 else
            4 * ρ_bar * α₀ ^ 2 * G_const ^ 2 / (1 - 2 * α₀ * ρ_bar)) := by
    intro k
    have hprox_meas : Measurable (fun ω ↦ prox (xSeq k ω)) :=
      hprox_cont.measurable.comp (hxSeq_meas k)
    have hprox_mem_U : ∀ ω : Ω, prox (xSeq k ω) ∈ U := fun ω ↦
      hdom_sub (apply_phi_proximalOp_compositeEReal_ne_top hf_wc hf_cont hφ hη_pos hη_cond _)
    have hprox_indep : ProbabilityTheory.IndepFun (fun ω ↦ prox (xSeq k ω)) (S k) μ :=
      (hxSeq_indep k).comp hprox_cont.measurable measurable_id
    have hf_x_int : Integrable (fun ω ↦ f (xSeq k ω)) μ :=
      hf_int_of_mem (xSeq k) (hxSeq_meas k) (hxSeq_mem_U k) (hxSeq_sq_int k)
    have hf_prox_int : Integrable (fun ω ↦ f (prox (xSeq k ω))) μ :=
      hf_int_of_mem (fun ω ↦ prox (xSeq k ω)) hprox_meas hprox_mem_U (hprox_sq_int k)
    obtain ⟨hfLoss_x_int, hfLoss_x_eq⟩ := integrable_and_integral_fLoss_of_indepFun hU_open hU_conv
      hfLoss_cont hfLoss_wc hG_bd hG2_int hfLoss_int hf_eq hfLoss_meas hy₀U (hxSeq_meas k)
      (hS_law k) (hxSeq_indep k) (hxSeq_mem_U k) (hxSeq_sq_int k)
    obtain ⟨hfLoss_p_int, hfLoss_p_eq⟩ := integrable_and_integral_fLoss_of_indepFun hU_open hU_conv
      hfLoss_cont hfLoss_wc hG_bd hG2_int hfLoss_int hf_eq hfLoss_meas hy₀U hprox_meas
      (hS_law k) hprox_indep hprox_mem_U (hprox_sq_int k)
    let ψρ : 𝒮 → ℝ := fun s ↦ ρ s - 2 * ρ_bar
    have hψρ_int : Integrable ψρ P := hρ_int.sub (integrable_const (2 * ρ_bar))
    let φx : E → ℝ := fun x ↦ ‖x - prox x‖ ^ 2
    have hφx_meas : Measurable φx :=
      ((measurable_id.sub hprox_cont.measurable).norm).pow_const 2
    have hφx_bd : ∀ x : E, ‖φx x‖ ≤ 4 * ‖prox y₀ - y₀‖ ^ 2 + (4 + 4 * C_p ^ 2) * ‖x - y₀‖ ^ 2 :=
        fun x ↦ by
      have htri_p : ‖prox x - y₀‖ ≤ ‖prox y₀ - y₀‖ + C_p * ‖x - y₀‖ := by
        calc ‖prox x - y₀‖ = ‖(prox x - prox y₀) + (prox y₀ - y₀)‖ := by congr 1; abel
          _ ≤ ‖prox x - prox y₀‖ + ‖prox y₀ - y₀‖ := norm_add_le _ _
          _ ≤ C_p * ‖x - y₀‖ + ‖prox y₀ - y₀‖ := by gcongr; exact hprox_lip x y₀
          _ = _ := add_comm _ _
      have htri : ‖x - prox x‖ ≤ ‖x - y₀‖ + ‖prox x - y₀‖ := by
        calc ‖x - prox x‖ = ‖(x - y₀) - (prox x - y₀)‖ := by congr 1; abel
          _ ≤ ‖x - y₀‖ + ‖prox x - y₀‖ := norm_sub_le _ _
      have hsq : ‖x - prox x‖ ^ 2 ≤ 2 * ‖x - y₀‖ ^ 2 + 2 * ‖prox x - y₀‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖x - y₀‖ - ‖prox x - y₀‖)]
      have hsq_p : ‖prox x - y₀‖ ^ 2 ≤ 2 * ‖prox y₀ - y₀‖ ^ 2 + 2 * C_p ^ 2 * ‖x - y₀‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) htri_p 2
        nlinarith [sq_nonneg (‖prox y₀ - y₀‖ - C_p * ‖x - y₀‖)]
      dsimp only [φx]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      linarith only [hsq, hsq_p, sq_nonneg ‖x - y₀‖]
    obtain ⟨hρφ_int, hρφ_eq⟩ := integrable_and_integral_mul_of_indepFun (hxSeq_meas k)
      (hS_meas k) (hS_law k) (hxSeq_indep k) hψρ_int hφx_meas hφx_bd (hxSeq_sq_int k)
    have hψρ_integral : ∫ s, ψρ s ∂P = -ρ_bar := by
      have heq := integral_sub hρ_int (integrable_const (2 * ρ_bar))
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul] at heq
      change ∫ s, (ρ s - 2 * ρ_bar) ∂P = ρ_bar - 2 * ρ_bar at heq
      linarith only [heq]
    have h_diff_base : ∀ ω : Ω,
        env (xSeq (k + 1) ω) - env (xSeq k ω) ≤
          ρ_bar * (-(1 - 2 * α₀ * ρ_bar) * ‖xSeq (k + 1) ω - xSeq k ω‖ ^ 2 +
            2 * α₀ * (G (S k ω) + G_const) * ‖xSeq (k + 1) ω - xSeq k ω‖ +
            α₀ * (ρ (S k ω) - 2 * ρ_bar) * ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 +
            2 * α₀ * ((fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) +
              (f (xSeq k ω) - fLoss (xSeq k ω) (S k ω)))) := fun ω ↦ by
      have hxNextU : proxSPSNext fLoss gSel C φ α₀ (xSeq k ω) (S k ω) ∈ U := by
        have hmem := hxSeq_mem_U (k + 1) ω
        dsimp only [xSeq] at hmem
        rwa [proxSPSIter_succ] at hmem
      dsimp only [xSeq]
      rw [proxSPSIter_succ]
      exact one_step_moreau_pointwise_bound hφ hC_lb hfLoss_cont hfLoss_wc hρ_pos hG_bd
        hf_wc hf_cont hρ_bar_pos hα₀_pos hf_lip hη_pos hη_coe hη_cond (hxSeq_mem_U k ω)
        (S k ω) (hgSel (S k ω) _ (hxSeq_mem_U k ω)) hxNextU
    have h_diff_int : Integrable (fun ω ↦ env (xSeq (k + 1) ω) - env (xSeq k ω)) μ :=
      (henv_int (k + 1)).sub (henv_int k)
    have h_floss_p_diff_int :
        Integrable (fun ω ↦ fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) μ :=
      hfLoss_p_int.sub hf_prox_int
    have h_floss_x_diff_int :
        Integrable (fun ω ↦ f (xSeq k ω) - fLoss (xSeq k ω) (S k ω)) μ :=
      hf_x_int.sub hfLoss_x_int
    have h_floss_diff_int : Integrable (fun ω ↦ 2 * α₀ *
        ((fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) +
          (f (xSeq k ω) - fLoss (xSeq k ω) (S k ω)))) μ :=
      (h_floss_p_diff_int.add h_floss_x_diff_int).const_mul (2 * α₀)
    have h_floss_diff_eq : ∫ ω, 2 * α₀ *
        ((fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) +
          (f (xSeq k ω) - fLoss (xSeq k ω) (S k ω))) ∂μ = 0 := by
      rw [integral_const_mul, integral_add h_floss_p_diff_int h_floss_x_diff_int,
        integral_sub hfLoss_p_int hf_prox_int, integral_sub hf_x_int hfLoss_x_int,
        hfLoss_p_eq, hfLoss_x_eq]
      ring
    have h_wc_int : Integrable (fun ω ↦ α₀ * (ρ (S k ω) - 2 * ρ_bar) *
        ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2) μ := by
      simpa only [mul_assoc, ψρ, φx] using hρφ_int.const_mul α₀
    have h_wc_eq : ∫ ω, α₀ * (ρ (S k ω) - 2 * ρ_bar) *
        ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 ∂μ =
        -(α₀ * ρ_bar) * ∫ ω, ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 ∂μ := by
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      change α₀ * ∫ ω, ψρ (S k ω) * φx (xSeq k ω) ∂μ = _
      rw [hρφ_eq, hψρ_integral]
      ring
    have hgrad_x_eq : ρ_bar * (-(α₀ * ρ_bar) * ∫ ω, ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 ∂μ) =
        -(α₀ / 4) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ := by
      have hnorm_sq : (fun ω ↦ ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2) =
          fun ω ↦ (4 * ρ_bar ^ 2)⁻¹ * ‖gradient env (xSeq k ω)‖ ^ 2 := by
        ext ω
        have h := norm_sub_proximalOp_compositeEReal_eq hf_wc hf_cont hφ hη_pos hη_cond (xSeq k ω)
        change ‖xSeq k ω - prox (xSeq k ω)‖ = (η : ℝ) * ‖gradient env (xSeq k ω)‖ at h
        rw [h, hη_coe, mul_pow]
        congr 1
        rw [inv_pow, mul_pow]
        norm_num
      rw [hnorm_sq, integral_const_mul]
      field_simp [hρ_bar_pos.ne']
    by_cases hG0 : G_const = 0
    · simp only [hG0, ↓reduceIte, add_zero]
      have hG2_zero : ∫ s, G s ^ 2 ∂P = 0 := by rw [← hG_const_sq, hG0]; norm_num
      have hG2_ae : (fun s ↦ G s ^ 2) =ᵐ[P] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hG2_int).1 hG2_zero
      have hG_ae : ∀ᵐ s ∂P, G s = 0 := hG2_ae.mono fun s hs ↦ sq_eq_zero_iff.1 hs
      have hGS_ae : ∀ᵐ ω ∂μ, G (S k ω) = 0 := ae_comp_of_hasLaw (hS_meas k) (hS_law k) hG_ae
      have h1_sub_zero : 1 - 2 * α₀ * ρ_bar = 0 := by rw [h1_sub_eq, hG0]; simp
      have h_ae_ineq : ∀ᵐ ω ∂μ, env (xSeq (k + 1) ω) - env (xSeq k ω) ≤
          ρ_bar * (α₀ * (ρ (S k ω) - 2 * ρ_bar) * ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 +
            2 * α₀ * ((fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) +
              (f (xSeq k ω) - fLoss (xSeq k ω) (S k ω)))) :=
        hGS_ae.mono fun ω hω ↦ by
          have hb := h_diff_base ω
          rw [hω, hG0, h1_sub_zero] at hb
          simpa using hb
      have hint_rhs : Integrable (fun ω ↦
          ρ_bar * (α₀ * (ρ (S k ω) - 2 * ρ_bar) * ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 +
            2 * α₀ * ((fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) +
              (f (xSeq k ω) - fLoss (xSeq k ω) (S k ω))))) μ :=
        (h_wc_int.add h_floss_diff_int).const_mul ρ_bar
      have hint_mono := integral_mono_ae h_diff_int hint_rhs h_ae_ineq
      rw [integral_sub (henv_int (k + 1)) (henv_int k), integral_const_mul,
        integral_add h_wc_int h_floss_diff_int, h_wc_eq, h_floss_diff_eq, add_zero] at hint_mono
      exact hint_mono.trans_eq hgrad_x_eq
    · have h1_sub_pos : 0 < 1 - 2 * α₀ * ρ_bar := by rw [h1_sub_eq]; positivity
      simp only [hG0, ↓reduceIte]
      have hG2_ind := integrable_and_integral_mul_of_indepFun (hxSeq_meas k) (hS_meas k)
        (hS_law k) (hxSeq_indep k) hG2_int (φ := fun _ : E ↦ (1 : ℝ)) measurable_const
        (y₀ := y₀) (A := 1) (B := 0) (fun _ ↦ by norm_num) (hxSeq_sq_int k)
      have hG2_ω_int : Integrable (fun ω ↦ G (S k ω) ^ 2) μ := by simpa using hG2_ind.1
      have hG2_ω_eq : ∫ ω, G (S k ω) ^ 2 ∂μ = G_const ^ 2 := by
        simpa [hG_const_sq] using hG2_ind.2
      let c_G : ℝ := 2 * α₀ ^ 2 / (1 - 2 * α₀ * ρ_bar)
      have h_cs_pt : ∀ ω : Ω,
          -(1 - 2 * α₀ * ρ_bar) * ‖xSeq (k + 1) ω - xSeq k ω‖ ^ 2 +
            2 * α₀ * (G (S k ω) + G_const) * ‖xSeq (k + 1) ω - xSeq k ω‖ ≤
          c_G * (G (S k ω) ^ 2 + G_const ^ 2) := fun ω ↦
        quad_complete_square_le h1_sub_pos
      have h_pt_ineq : ∀ ω : Ω, env (xSeq (k + 1) ω) - env (xSeq k ω) ≤
          ρ_bar * (c_G * (G (S k ω) ^ 2 + G_const ^ 2) +
            α₀ * (ρ (S k ω) - 2 * ρ_bar) * ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 +
            2 * α₀ * ((fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) +
              (f (xSeq k ω) - fLoss (xSeq k ω) (S k ω)))) := fun ω ↦
        (h_diff_base ω).trans (mul_le_mul_of_nonneg_left
          (by linarith only [h_cs_pt ω]) hρ_bar_pos.le)
      have h_G_term_int : Integrable (fun ω ↦ c_G * (G (S k ω) ^ 2 + G_const ^ 2)) μ :=
        (hG2_ω_int.add (integrable_const (G_const ^ 2))).const_mul c_G
      have hGw_int : Integrable (fun ω ↦ c_G * (G (S k ω) ^ 2 + G_const ^ 2) +
          α₀ * (ρ (S k ω) - 2 * ρ_bar) * ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2) μ :=
        h_G_term_int.add h_wc_int
      have hint_rhs : Integrable (fun ω ↦
          ρ_bar * (c_G * (G (S k ω) ^ 2 + G_const ^ 2) +
            α₀ * (ρ (S k ω) - 2 * ρ_bar) * ‖xSeq k ω - prox (xSeq k ω)‖ ^ 2 +
            2 * α₀ * ((fLoss (prox (xSeq k ω)) (S k ω) - f (prox (xSeq k ω))) +
              (f (xSeq k ω) - fLoss (xSeq k ω) (S k ω))))) μ :=
        (hGw_int.add h_floss_diff_int).const_mul ρ_bar
      have hint_mono := integral_mono h_diff_int hint_rhs h_pt_ineq
      rw [integral_sub (henv_int (k + 1)) (henv_int k), integral_const_mul,
        integral_add hGw_int h_floss_diff_int,
        integral_add h_G_term_int h_wc_int, integral_const_mul,
        integral_add hG2_ω_int (integrable_const (G_const ^ 2)), hG2_ω_eq,
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
        h_wc_eq, h_floss_diff_eq, add_zero] at hint_mono
      refine hint_mono.trans_eq ?_
      rw [mul_add, hgrad_x_eq]
      dsimp only [c_G]
      ring
  have hsum_step : (α₀ / 4) * ∑ k ∈ Finset.range K, ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ ≤
      Δ + (K : ℝ) * (if G_const = 0 then 0 else
        4 * ρ_bar * α₀ ^ 2 * G_const ^ 2 / (1 - 2 * α₀ * ρ_bar)) := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep k
    rw [Finset.sum_range_sub (fun k ↦ ∫ ω, env (xSeq k ω) ∂μ) K, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hx₀_eq : ∫ ω, env (xSeq 0 ω) ∂μ = env x₀ := by
      simp [xSeq, proxSPSIter_zero]
    have hxK_ge : psiInf ≤ ∫ ω, env (xSeq K ω) ∂μ := by
      calc psiInf = ∫ _ : Ω, psiInf ∂μ := by simp
        _ ≤ ∫ ω, env (xSeq K ω) ∂μ :=
          integral_mono (integrable_const psiInf) (henv_int K) fun ω ↦ henv_lb (xSeq K ω)
    have hΔ_bd : ∫ ω, env (xSeq 0 ω) ∂μ - ∫ ω, env (xSeq K ω) ∂μ ≤ Δ := by
      have hΔ' : env x₀ - psiInf ≤ Δ := hΔ_ge
      linarith only [hx₀_eq, hxK_ge, hΔ']
    linarith only [hsum, hΔ_bd]
  have havg_bound : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ ≤
      8 * ρ_bar * Δ / (K : ℝ) + 16 * G_const * Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by
    have hcoef : (4 : ℝ) / ((K : ℝ) * α₀) > 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_step hcoef.le
    have hmul_lhs : 4 / ((K : ℝ) * α₀) *
        ((α₀ / 4) * ∑ k ∈ Finset.range K, ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ := by
      have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hα_ne : α₀ ≠ 0 := hα₀_pos.ne'
      field_simp
    rw [hmul_lhs] at hmul
    by_cases hG0 : G_const = 0
    · simp only [hG0, ↓reduceIte, mul_zero, add_zero, zero_mul] at hmul ⊢
      have hα₀_0 : α₀ = (2 * ρ_bar)⁻¹ := by rw [← inv_inv α₀, hα₀_inv, hG0]; simp
      refine hmul.trans_eq ?_
      rw [hα₀_0]
      field_simp [hK_pos.ne', hρ_bar_pos.ne']
      ring
    · have hG_pos : 0 < G_const := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      have hS_pos : 0 < Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ) :=
        Real.sqrt_pos.2 (by positivity)
      have hS_eq : Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ) =
          2 * G_const * Real.sqrt (ρ_bar * (K : ℝ) / Δ) := by
        rw [show 4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ =
            (2 * G_const) ^ 2 * (ρ_bar * (K : ℝ) / Δ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      simp only [hG0, ↓reduceIte] at hmul
      refine hmul.trans_eq ?_
      have ht1 : 4 / ((K : ℝ) * α₀) * Δ =
          8 * ρ_bar * Δ / (K : ℝ) + 8 * G_const * Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by
        calc 4 / ((K : ℝ) * α₀) * Δ = (4 * Δ / (K : ℝ)) * α₀⁻¹ := by
              field_simp [hK_pos.ne', hα₀_pos.ne']
          _ = (4 * Δ / (K : ℝ)) *
              (2 * ρ_bar + Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ)) := by
              rw [hα₀_inv]
          _ = 8 * ρ_bar * Δ / (K : ℝ) +
              8 * G_const * (Δ / (K : ℝ)) * Real.sqrt (ρ_bar * (K : ℝ) / Δ) := by
              rw [hS_eq]; ring
          _ = 8 * ρ_bar * Δ / (K : ℝ) + 8 * G_const * Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by
              congr 1
              have hsq : (Δ / (K : ℝ)) * Real.sqrt (ρ_bar * (K : ℝ) / Δ) =
                  Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by
                rw [← Real.sqrt_sq (div_pos hΔ_pos hK_pos).le, ← Real.sqrt_mul (sq_nonneg _)]
                congr 1
                field_simp [hΔ_pos.ne', hK_pos.ne']
              rw [mul_assoc, hsq]
      have ht2 : 4 / ((K : ℝ) * α₀) *
          ((K : ℝ) * (4 * ρ_bar * α₀ ^ 2 * G_const ^ 2 / (1 - 2 * α₀ * ρ_bar))) =
          8 * G_const * Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by
        rw [h1_sub_eq]
        have hcalc : 4 / ((K : ℝ) * α₀) *
            ((K : ℝ) * (4 * ρ_bar * α₀ ^ 2 * G_const ^ 2 /
              (α₀ * Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ)))) =
            16 * ρ_bar * G_const ^ 2 / Real.sqrt (4 * ρ_bar * G_const ^ 2 * (K : ℝ) / Δ) := by
          field_simp [hK_pos.ne', hα₀_pos.ne', hS_pos.ne']
          ring
        rw [hcalc, hS_eq]
        have hinv_s : ρ_bar / Real.sqrt (ρ_bar * (K : ℝ) / Δ) =
            Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by
          have hr_pos : 0 < Real.sqrt (ρ_bar * (K : ℝ) / Δ) := Real.sqrt_pos.2 (by positivity)
          rw [div_eq_iff hr_pos.ne', ← Real.sqrt_mul (by positivity)]
          have hprod : ρ_bar * Δ / (K : ℝ) * (ρ_bar * (K : ℝ) / Δ) = ρ_bar ^ 2 := by
            field_simp [hK_pos.ne', hΔ_pos.ne']
          rw [hprod, Real.sqrt_sq hρ_bar_pos.le]
        have hr_ne : Real.sqrt (ρ_bar * (K : ℝ) / Δ) ≠ 0 :=
          (Real.sqrt_pos.2 (by positivity)).ne'
        calc 16 * ρ_bar * G_const ^ 2 / (2 * G_const * Real.sqrt (ρ_bar * (K : ℝ) / Δ))
            = 8 * G_const * (ρ_bar / Real.sqrt (ρ_bar * (K : ℝ) / Δ)) := by
              field_simp [hG_pos.ne', hr_ne]
              ring
          _ = 8 * G_const * Real.sqrt (ρ_bar * Δ / (K : ℝ)) := by rw [hinv_s]
      rw [mul_add, ht1, ht2]
      ring
  obtain ⟨hU_int, hU_eq⟩ := integral_uniformIterate K xSeq (fun z ↦ ‖gradient env z‖ ^ 2)
    fun k _ ↦ hgrad_sq_int k
  exact ⟨hU_int, hU_eq.symm ▸ havg_bound⟩

end DavisWeaklyConvexTheorem

end

end Papers.arxiv_2301_04935

end
