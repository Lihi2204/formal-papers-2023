module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Liu, Zhihai Zhang, "Solving
   Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect", arXiv:2304.13924
   (v1), https://arxiv.org/abs/2304.13924. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2304_13924.WassersteinSensitivity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonconvex Convergence Analysis of Approximate Gradient Descent

This module formalizes the nonconvex convergence analysis of Approximate Gradient Descent (AGD)
for decision-dependent stochastic optimization on real Hilbert spaces:

1. **First-order necessary condition for optimality** (`theo::nece-cond`): at any local maximizer
   or local minimizer `xStar` of `x ↦ ∫ v, l x v ∂(D x)` under `ε`-sensitivity and `L₁`-Lipschitz
   continuity in `v`, the expected gradient satisfies `‖∫ v, gradL xStar v ∂(D xStar)‖ ≤ L₁ * ε`.
2. **Armijo backtracking line search** (`prop::converge-stationary-armijo`, `algo::armijo`):
   formalizes backtracking step selection `IsArmijoBacktrackingStep` with a bridge to canonical
   `Optimization.SatisfiesArmijo`, proves finite termination whenever
   `‖g x‖ > ε * L₁ / (1 - σ)`, and establishes the limit-point bound
   `‖g xBar‖ ≤ ε * L₁ / (1 - σ)` for `σ ∈ (0, 1)`.
3. **Diminishing step-size convergence** (`prop::converge-stationary`): establishes global
   `L`-smoothness (`TauCeti.HasLipschitzGrad`) of the expected objective with both the
   Wasserstein-sensitivity constant `(ε + 1) * L₂ + S_Ω * (L₁ * L₅ + L₄ * L₃)` and the
   non-`v`-Lipschitz constant `L₂ + S_Ω * (2 * L₁ * L₅ + L₄ * L₃)`, proves the repaired
   asymptotic `liminf` bound under bounded gradient perturbation `‖c x‖ ≤ M` (specialized to
   `M = L₄ * L₅ * S_Ω`), proves exact stationarity `g xBar = 0` for convergent full sequences,
   and proves full-sequence gradient vanishing `‖g (x r)‖ → 0` and subsequential stationarity in
   the decision-independent (`c = 0`) regime.

## Main declarations

- `necessary_condition_optimality_max`, `necessary_condition_optimality_min`,
  `necessary_condition_optimality_max_of_dominated_grad`,
  `necessary_condition_optimality_min_of_dominated_grad`: necessary optimality conditions.
- `IsArmijoBacktrackingStep`, `satisfiesArmijo_descentLine_iff_of_hasFDerivAt`,
  `IsArmijoBacktrackingStep.satisfiesArmijo`, `exists_armijoBacktrackingStep`,
  `continuousAt_expected_obj`, `norm_expected_grad_sub_le`, `converge_stationary_armijo`,
  `converge_stationary_armijo_of_lipschitzGrad`: Armijo backtracking theory.
- `hasLipschitzGrad_expected_objective`, `hasLipschitzGrad_expected_objective_without_vLip`,
  `diminishing_step_liminf_le`, `diminishing_step_liminf_le_pdf_bound`,
  `diminishing_step_stationary_of_tendsto`, `diminishing_step_tendsto_norm_grad_zero`,
  `diminishing_step_stationary_of_zero_perturbation`: diminishing step-size theory.

## Source correspondence

Formalizes Section 3.2 (`analysis.tex:39-105`, Assumptions `assum::same-limit-range`,
`assum::lip`, `assum::bound`, Propositions `prop::converge-stationary` and
`prop::converge-stationary-armijo`, Theorem `theo::nece-cond`) and Appendix
(`appendix.tex:13-39, 131-352`, Algorithm `algo::armijo`) of `arXiv:2304.13924v1`.

## Formalization notes

See `Papers/arxiv_2304_13924/README.md` (`## Formalization Notes`) for statement discrepancies in
`prop::converge-stationary-armijo` (requires `σ ∈ (0, 1)`, `L₁`-Lipschitz continuity in `v`, and
gradient equicontinuity/continuity) and `prop::converge-stationary` (Step 1 requires
`v`-Lipschitzness of `∇_x l` or bounded gradient plus Lipschitz density; Step 2 holds asymptotically
with the perturbation floor `L₄ * L₅ * S_Ω`, or exact stationarity when the full sequence
converges or the distribution-gradient perturbation vanishes).
-/

public section

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2304_13924

/-! ### 1. Necessary Condition of Optimality (`theo::nece-cond`) -/

section NecessaryCondition

private lemma eventually_integrable_of_dominated_grad
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace V]
    {μ : Measure V} {l : E → V → ℝ} {gradL : E → V → E} {bound : V → ℝ} {x₀ : E} {δ : ℝ}
    (hδ : 0 < δ)
    (hl_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (l x) μ)
    (hl_int : Integrable (l x₀) μ)
    (hbound : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball x₀ δ, ‖gradL x v‖ ≤ bound v)
    (hdiff : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball x₀ δ,
      HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL x v)) x)
    (hbound_int : Integrable bound μ) :
    ∀ᶠ x in 𝓝 x₀, Integrable (l x) μ := by
  filter_upwards [hl_meas, Metric.ball_mem_nhds x₀ hδ] with x hx_meas hx_ball
  refine (hl_int.norm.add (hbound_int.mul_const δ)).mono' hx_meas ?_
  filter_upwards [hbound, hdiff] with v hv_bnd hv_diff
  have hsub : ‖l x v - l x₀ v‖ ≤ bound v * ‖x - x₀‖ :=
    (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hv_diff y hy).hasFDerivWithinAt)
      (fun y hy ↦ by simpa [LinearIsometryEquiv.norm_map] using hv_bnd y hy)
      (Metric.mem_ball_self hδ) hx_ball
  have hb_nonneg : 0 ≤ bound v := (norm_nonneg _).trans (hv_bnd x₀ (Metric.mem_ball_self hδ))
  have hdist : ‖x - x₀‖ ≤ δ := (mem_ball_iff_norm.mp hx_ball).le
  have htri : ‖l x v‖ ≤ ‖l x₀ v‖ + ‖l x v - l x₀ v‖ := by
    simpa [sub_add_cancel] using norm_add_le (l x₀ v) (l x v - l x₀ v)
  have hmul : bound v * ‖x - x₀‖ ≤ bound v * δ := mul_le_mul_of_nonneg_left hdist hb_nonneg
  dsimp only [Pi.add_apply]
  linarith

/-- **Theorem `theo::nece-cond`** (local maximization): at a local maximizer `xStar` of
`x ↦ ∫ v, l x v ∂(D x)` under `ε`-sensitivity, `L₁`-Lipschitz continuity in `v`, and
differentiation under the integral sign at `xStar`, the expected gradient satisfies
`‖∫ v, gradL xStar v ∂(D xStar)‖ ≤ L₁ * ε`. -/
theorem necessary_condition_optimality_max
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {ε L₁ : ℝ} {xStar : E}
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁)
    (hl_lip : ∀ x v₁ v₂, |l x v₁ - l x v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ᶠ x in 𝓝 xStar, Integrable (l x) (D x))
    (hl_int_star : ∀ᶠ x in 𝓝 xStar, Integrable (l x) (D xStar))
    (hdiff : HasFDerivAt (fun x ↦ ∫ v, l x v ∂(D xStar))
      (innerSL ℝ (∫ v, gradL xStar v ∂(D xStar))) xStar)
    (hmax : IsLocalMax (fun x ↦ ∫ v, l x v ∂(D x)) xStar) :
    ‖∫ v, gradL xStar v ∂(D xStar)‖ ≤ L₁ * ε := by
  set g : E := ∫ v, gradL xStar v ∂(D xStar)
  by_contra hlt
  push Not at hlt
  have hg_pos : 0 < ‖g‖ := (mul_nonneg hL₁ hD.nonneg).trans_lt hlt
  set u : E := ‖g‖⁻¹ • g
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg_pos.ne']
  have hgu : ⟪g, u⟫_ℝ = ‖g‖ := by
    simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hg_pos.ne']
  have hray : HasDerivAt (fun t : ℝ ↦ xStar + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add xStar
  have hd : HasDerivAt (fun t : ℝ ↦ ∫ v, l (xStar + t • u) v ∂(D xStar)) ‖g‖ 0 := by
    have hcomp := (by simpa using hdiff : HasFDerivAt (fun x ↦ ∫ v, l x v ∂(D xStar))
      (innerSL ℝ g) (xStar + (0 : ℝ) • u)).comp_hasDerivAt 0 hray
    simpa [Function.comp_def, hgu] using hcomp
  have htend_ray : Tendsto (fun t : ℝ ↦ xStar + t • u) (𝓝[>] 0) (𝓝 xStar) := by
    have hcont : Continuous (fun t : ℝ ↦ xStar + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcw := hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    simpa [ContinuousWithinAt] using hcw
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      L₁ * ε < t⁻¹ * ((∫ v, l (xStar + t • u) v ∂(D xStar)) -
        (∫ v, l xStar v ∂(D xStar))) := by
    have h := hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hlt)
    simpa [slope_def_field, div_eq_inv_mul] using h
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧
      (∫ v, l (xStar + t • u) v ∂(D (xStar + t • u))) ≤ (∫ v, l xStar v ∂(D xStar)) ∧
      Integrable (l (xStar + t • u)) (D (xStar + t • u)) ∧
      Integrable (l (xStar + t • u)) (D xStar) ∧
      L₁ * ε < t⁻¹ * ((∫ v, l (xStar + t • u) v ∂(D xStar)) -
        (∫ v, l xStar v ∂(D xStar))) := by
    filter_upwards [self_mem_nhdsWithin, htend_ray.eventually hmax,
      htend_ray.eventually hl_int, htend_ray.eventually hl_int_star, hslope]
      with t ht hmx hint hintS hsl
    exact ⟨ht, hmx, hint, hintS, hsl⟩
  obtain ⟨t, ht_pos, hmx, hint, hintS, hsl⟩ := hev.exists
  have hkr := abs_integral_sub_integral_le_of_isEpsSensitive hD hL₁
    (hl_lip (xStar + t • u)) hint hintS
  have hdist : dist (xStar + t • u) xStar = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm,
      mul_one]
  rw [hdist] at hkr
  have hdiff_gt : t * (L₁ * ε) <
      (∫ v, l (xStar + t • u) v ∂(D xStar)) - (∫ v, l xStar v ∂(D xStar)) := by
    have hmul := mul_lt_mul_of_pos_left hsl ht_pos
    rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    exact hmul
  have hkr_low : -(L₁ * ε * t) ≤
      (∫ v, l (xStar + t • u) v ∂(D (xStar + t • u))) -
        (∫ v, l (xStar + t • u) v ∂(D xStar)) := (abs_le.mp hkr).1
  linarith

/-- **Theorem `theo::nece-cond`** (local minimization analogue): at a local minimizer `xStar` of
`x ↦ ∫ v, l x v ∂(D x)`, the expected gradient satisfies
`‖∫ v, gradL xStar v ∂(D xStar)‖ ≤ L₁ * ε`. -/
theorem necessary_condition_optimality_min
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {ε L₁ : ℝ} {xStar : E}
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁)
    (hl_lip : ∀ x v₁ v₂, |l x v₁ - l x v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ᶠ x in 𝓝 xStar, Integrable (l x) (D x))
    (hl_int_star : ∀ᶠ x in 𝓝 xStar, Integrable (l x) (D xStar))
    (hdiff : HasFDerivAt (fun x ↦ ∫ v, l x v ∂(D xStar))
      (innerSL ℝ (∫ v, gradL xStar v ∂(D xStar))) xStar)
    (hmin : IsLocalMin (fun x ↦ ∫ v, l x v ∂(D x)) xStar) :
    ‖∫ v, gradL xStar v ∂(D xStar)‖ ≤ L₁ * ε := by
  have hmax : IsLocalMax (fun x ↦ ∫ v, (-l x v) ∂(D x)) xStar := by
    have hneg : IsLocalMax (fun x ↦ -(∫ v, l x v ∂(D x))) xStar := hmin.neg
    simpa [integral_neg] using hneg
  have hlip' : ∀ x v₁ v₂, |-l x v₁ - -l x v₂| ≤ L₁ * dist v₁ v₂ := by
    intro x v₁ v₂
    have heq : |-l x v₁ - -l x v₂| = |l x v₁ - l x v₂| := by
      rw [neg_sub_neg, abs_sub_comm]
    rw [heq]
    exact hl_lip x v₁ v₂
  have hint' : ∀ᶠ x in 𝓝 xStar, Integrable (fun v ↦ -l x v) (D x) :=
    hl_int.mono fun _ h ↦ h.neg
  have hintS' : ∀ᶠ x in 𝓝 xStar, Integrable (fun v ↦ -l x v) (D xStar) :=
    hl_int_star.mono fun _ h ↦ h.neg
  have hdiff' : HasFDerivAt (fun x ↦ ∫ v, (-l x v) ∂(D xStar))
      (innerSL ℝ (∫ v, (-gradL xStar v) ∂(D xStar))) xStar := by
    have hfun : (fun x ↦ ∫ v, (-l x v) ∂(D xStar)) = -(fun x ↦ ∫ v, l x v ∂(D xStar)) := by
      ext x; simp [integral_neg]
    rw [hfun, integral_neg, map_neg]
    exact hdiff.neg
  have hres := necessary_condition_optimality_max
    (l := fun x v ↦ -l x v) (gradL := fun x v ↦ -gradL x v)
    hD hL₁ hlip' hint' hintS' hdiff' hmax
  simpa [integral_neg, norm_neg] using hres

/-- **Theorem `theo::nece-cond`** (local maximization under dominated-gradient hypotheses of
`assum::switch-int`): derives differentiation under the integral sign and local integrability
directly from `hasFDerivAt_integral_of_dominated_grad`. -/
theorem necessary_condition_optimality_max_of_dominated_grad
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {bound : V → ℝ}
    {ε L₁ δ : ℝ} {xStar : E}
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁) (hδ : 0 < δ)
    (hl_lip : ∀ x v₁ v₂, |l x v₁ - l x v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ᶠ x in 𝓝 xStar, Integrable (l x) (D x))
    (hl_meas : ∀ᶠ x in 𝓝 xStar, AEStronglyMeasurable (l x) (D xStar))
    (hl_int_star : Integrable (l xStar) (D xStar))
    (hgrad_meas : AEStronglyMeasurable (fun v ↦ gradL xStar v) (D xStar))
    (hbound : ∀ᵐ v ∂(D xStar), ∀ x ∈ Metric.ball xStar δ, ‖gradL x v‖ ≤ bound v)
    (hbound_int : Integrable bound (D xStar))
    (hdiff : ∀ᵐ v ∂(D xStar), ∀ x ∈ Metric.ball xStar δ,
      HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL x v)) x)
    (hmax : IsLocalMax (fun x ↦ ∫ v, l x v ∂(D x)) xStar) :
    ‖∫ v, gradL xStar v ∂(D xStar)‖ ≤ L₁ * ε :=
  necessary_condition_optimality_max hD hL₁ hl_lip hl_int
    (eventually_integrable_of_dominated_grad hδ hl_meas hl_int_star hbound hdiff hbound_int)
    (hasFDerivAt_integral_of_dominated_grad hδ hl_meas hl_int_star hgrad_meas
      hbound hbound_int hdiff)
    hmax

/-- **Theorem `theo::nece-cond`** (local minimization under dominated-gradient hypotheses of
`assum::switch-int`). -/
theorem necessary_condition_optimality_min_of_dominated_grad
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {bound : V → ℝ}
    {ε L₁ δ : ℝ} {xStar : E}
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁) (hδ : 0 < δ)
    (hl_lip : ∀ x v₁ v₂, |l x v₁ - l x v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ᶠ x in 𝓝 xStar, Integrable (l x) (D x))
    (hl_meas : ∀ᶠ x in 𝓝 xStar, AEStronglyMeasurable (l x) (D xStar))
    (hl_int_star : Integrable (l xStar) (D xStar))
    (hgrad_meas : AEStronglyMeasurable (fun v ↦ gradL xStar v) (D xStar))
    (hbound : ∀ᵐ v ∂(D xStar), ∀ x ∈ Metric.ball xStar δ, ‖gradL x v‖ ≤ bound v)
    (hbound_int : Integrable bound (D xStar))
    (hdiff : ∀ᵐ v ∂(D xStar), ∀ x ∈ Metric.ball xStar δ,
      HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL x v)) x)
    (hmin : IsLocalMin (fun x ↦ ∫ v, l x v ∂(D x)) xStar) :
    ‖∫ v, gradL xStar v ∂(D xStar)‖ ≤ L₁ * ε :=
  necessary_condition_optimality_min hD hL₁ hl_lip hl_int
    (eventually_integrable_of_dominated_grad hδ hl_meas hl_int_star hbound hdiff hbound_int)
    (hasFDerivAt_integral_of_dominated_grad hδ hl_meas hl_int_star hgrad_meas
      hbound hbound_int hdiff)
    hmin

end NecessaryCondition

/-! ### 2. Armijo Backtracking Line Search (`prop::converge-stationary-armijo`) -/

section ArmijoBacktracking

/-- Armijo backtracking step selection (`algo::armijo`, minimization form): `η = α₀ * β ^ m` is the
largest geometric step size satisfying `f x - f (x - η • g x) ≥ σ * η * ‖g x‖ ^ 2`. -/
def IsArmijoBacktrackingStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (g : E → E) (α₀ β σ : ℝ) (x : E) (η : ℝ) : Prop :=
  ∃ m : ℕ, η = α₀ * β ^ m ∧
    σ * η * ‖g x‖ ^ 2 ≤ f x - f (x - η • g x) ∧
    ∀ k < m, f x - f (x - (α₀ * β ^ k) • g x) < σ * (α₀ * β ^ k) * ‖g x‖ ^ 2

/-- Definitional unfolding of `IsArmijoBacktrackingStep`. -/
lemma isArmijoBacktrackingStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (g : E → E) (α₀ β σ : ℝ) (x : E) (η : ℝ) :
    IsArmijoBacktrackingStep f g α₀ β σ x η =
      (∃ m : ℕ, η = α₀ * β ^ m ∧
        σ * η * ‖g x‖ ^ 2 ≤ f x - f (x - η • g x) ∧
        ∀ k < m, f x - f (x - (α₀ * β ^ k) • g x) < σ * (α₀ * β ^ k) * ‖g x‖ ^ 2) := by
  rfl

@[simp]
lemma isArmijoBacktrackingStep_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : E → E} {α₀ β σ : ℝ} {x : E} {η : ℝ} :
    IsArmijoBacktrackingStep f g α₀ β σ x η ↔
      ∃ m : ℕ, η = α₀ * β ^ m ∧
        σ * η * ‖g x‖ ^ 2 ≤ f x - f (x - η • g x) ∧
        ∀ k < m, f x - f (x - (α₀ * β ^ k) • g x) < σ * (α₀ * β ^ k) * ‖g x‖ ^ 2 := by
  exact Iff.rfl

/-- Bridge to canonical `Optimization.SatisfiesArmijo`: when `f` has gradient `g x` at `x`
(the decision-independent `ε = 0` case), the Armijo condition on the descent ray
`t ↦ f (x - t • g x)` is equivalent to `0 < η ∧ σ * η * ‖g x‖ ^ 2 ≤ f x - f (x - η • g x)`. -/
theorem satisfiesArmijo_descentLine_iff_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {σ η : ℝ} {x : E}
    (hdiff : HasFDerivAt f (innerSL ℝ (g x)) x) :
    Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (x - t • g x)) σ η ↔
      0 < η ∧ σ * η * ‖g x‖ ^ 2 ≤ f x - f (x - η • g x) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x - t • g x) (-g x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g x)).const_sub x
  have hd : HasDerivAt (fun t : ℝ ↦ f (x - t • g x)) (-(‖g x‖ ^ 2)) 0 := by
    have hcomp := (by simpa using hdiff : HasFDerivAt f (innerSL ℝ (g x))
      (x - (0 : ℝ) • g x)).comp_hasDerivAt 0 hline
    simpa [Function.comp_def, inner_neg_right, real_inner_self_eq_norm_sq] using hcomp
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hd]
  simp only [zero_smul, sub_zero]
  constructor <;> rintro ⟨hpos, hineq⟩ <;> exact ⟨hpos, by linarith⟩

/-- Any Armijo backtracking step for a differentiable objective with gradient `g x` satisfies
canonical `Optimization.SatisfiesArmijo` along the steepest-descent ray `t ↦ f (x - t • g x)`. -/
theorem IsArmijoBacktrackingStep.satisfiesArmijo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {α₀ β σ η : ℝ} {x : E}
    (hα₀ : 0 < α₀) (hβ : 0 < β)
    (hdiff : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hstep : IsArmijoBacktrackingStep f g α₀ β σ x η) :
    Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (x - t • g x)) σ η := by
  rw [satisfiesArmijo_descentLine_iff_of_hasFDerivAt hdiff]
  obtain ⟨m, rfl, hdec, _⟩ := hstep
  exact ⟨mul_pos hα₀ (pow_pos hβ m), hdec⟩

/-- Finite termination of Armijo backtracking (`algo::armijo`): whenever `0 < α₀`, `0 < β < 1`,
`σ < 1` (in particular any `σ ∈ [0, 1)`), `D` is `ε`-sensitive, `l` is `L₁`-Lipschitz in `v`, and
`ε * L₁ / (1 - σ) < ‖g x‖`, there exists a positive backtracking step size `η`. -/
theorem exists_armijoBacktrackingStep
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {g : E → E} {α₀ β σ ε L₁ : ℝ} {x : E}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hσ₁ : σ < 1)
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁)
    (hl_lip : ∀ y v₁ v₂, |l y v₁ - l y v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ᶠ y in 𝓝 x, Integrable (l y) (D y))
    (hl_int_x : ∀ᶠ y in 𝓝 x, Integrable (l y) (D x))
    (hdiff : HasFDerivAt (fun y ↦ ∫ v, l y v ∂(D x)) (innerSL ℝ (g x)) x)
    (hg : ε * L₁ / (1 - σ) < ‖g x‖) :
    ∃ η > 0, IsArmijoBacktrackingStep (fun y ↦ ∫ v, l y v ∂(D y)) g α₀ β σ x η := by
  classical
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hg_pos : 0 < ‖g x‖ := (div_nonneg (mul_nonneg hD.nonneg hL₁) h1σ.le).trans_lt hg
  have hgap : σ * ‖g x‖ ^ 2 + ε * L₁ * ‖g x‖ < ‖g x‖ ^ 2 := by
    have h1 := (div_lt_iff₀ h1σ).mp hg
    nlinarith
  have hline : HasDerivAt (fun t : ℝ ↦ x - t • g x) (-g x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g x)).const_sub x
  have hd : HasDerivAt (fun t : ℝ ↦ ∫ v, l (x - t • g x) v ∂(D x)) (-(‖g x‖ ^ 2)) 0 := by
    have hcomp := (by simpa using hdiff : HasFDerivAt (fun y ↦ ∫ v, l y v ∂(D x))
      (innerSL ℝ (g x)) (x - (0 : ℝ) • g x)).comp_hasDerivAt 0 hline
    simpa [Function.comp_def, inner_neg_right, real_inner_self_eq_norm_sq] using hcomp
  have hslope : Tendsto
      (fun t : ℝ ↦ t⁻¹ * ((∫ v, l x v ∂(D x)) - (∫ v, l (x - t • g x) v ∂(D x))))
      (𝓝[>] 0) (𝓝 (‖g x‖ ^ 2)) := by
    have h := hd.tendsto_slope_zero_right.neg
    rw [neg_neg] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [zero_add, zero_smul, sub_zero, smul_eq_mul]
    ring
  have htend_ray : Tendsto (fun t : ℝ ↦ x - t • g x) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ ↦ x - t • g x) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hcw := hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    simpa [ContinuousWithinAt] using hcw
  have hstep_seq : Tendsto (fun m : ℕ ↦ α₀ * β ^ m) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ mul_pos hα₀ (pow_pos hβ₀ m)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁).const_mul α₀
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      σ * t * ‖g x‖ ^ 2 ≤ (∫ v, l x v ∂(D x)) - (∫ v, l (x - t • g x) v ∂(D (x - t • g x))) := by
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (Ioi_mem_nhds hgap),
      htend_ray.eventually hl_int, htend_ray.eventually hl_int_x] with t ht hsl hint hintx
    have hdec0 : t * (σ * ‖g x‖ ^ 2 + ε * L₁ * ‖g x‖) <
        (∫ v, l x v ∂(D x)) - (∫ v, l (x - t • g x) v ∂(D x)) := by
      have hmul := mul_lt_mul_of_pos_left hsl ht
      rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul] at hmul
      exact hmul
    have hkr := abs_integral_sub_integral_le_of_isEpsSensitive hD hL₁
      (hl_lip (x - t • g x)) hintx hint
    have hdist : dist x (x - t • g x) = t * ‖g x‖ := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le]
    rw [hdist] at hkr
    have hkr_low : -(L₁ * ε * (t * ‖g x‖)) ≤
        (∫ v, l (x - t • g x) v ∂(D x)) - (∫ v, l (x - t • g x) v ∂(D (x - t • g x))) :=
      (abs_le.mp hkr).1
    linarith
  have hex : ∃ m : ℕ, σ * (α₀ * β ^ m) * ‖g x‖ ^ 2 ≤
      (∫ v, l x v ∂(D x)) -
        (∫ v, l (x - (α₀ * β ^ m) • g x) v ∂(D (x - (α₀ * β ^ m) • g x))) :=
    (hstep_seq.eventually hev_t).exists
  refine ⟨α₀ * β ^ Nat.find hex, mul_pos hα₀ (pow_pos hβ₀ _),
    Nat.find hex, rfl, Nat.find_spec hex, fun k hk ↦ ?_⟩
  exact lt_of_not_ge (Nat.find_min hex hk)

/-- Continuity of the decision-dependent objective `y ↦ ∫ v, l y v ∂(D y)` at `x₀`, deduced
automatically from `ε`-sensitivity, `L₁`-Lipschitz continuity in `v`, and continuity of the
frozen-measure objective `y ↦ ∫ v, l y v ∂(D x₀)`. -/
theorem continuousAt_expected_obj
    {E V : Type*} [PseudoMetricSpace E] [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {ε L₁ : ℝ} {x₀ : E}
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁)
    (hl_lip : ∀ y v₁ v₂, |l y v₁ - l y v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ᶠ y in 𝓝 x₀, Integrable (l y) (D y))
    (hl_int_x₀ : ∀ᶠ y in 𝓝 x₀, Integrable (l y) (D x₀))
    (hcont₀ : ContinuousAt (fun y ↦ ∫ v, l y v ∂(D x₀)) x₀) :
    ContinuousAt (fun y ↦ ∫ v, l y v ∂(D y)) x₀ := by
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun y ↦ L₁ * ε * dist y x₀ +
      dist (∫ v, l y v ∂(D x₀)) (∫ v, l x₀ v ∂(D x₀))) (𝓝 x₀) (𝓝 0) := by
    have ha : Tendsto (fun y ↦ L₁ * ε * dist y x₀) (𝓝 x₀) (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp tendsto_id).const_mul (L₁ * ε)
    have hb : Tendsto (fun y ↦ dist (∫ v, l y v ∂(D x₀)) (∫ v, l x₀ v ∂(D x₀))) (𝓝 x₀) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hcont₀
    simpa using ha.add hb
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h1
  filter_upwards [hl_int, hl_int_x₀] with y hy hy0
  have hkr := abs_integral_sub_integral_le_of_isEpsSensitive hD hL₁ (hl_lip y) hy hy0
  rw [Real.dist_eq, Real.dist_eq]
  have htri : |(∫ v, l y v ∂(D y)) - (∫ v, l x₀ v ∂(D x₀))| ≤
      |(∫ v, l y v ∂(D y)) - (∫ v, l y v ∂(D x₀))| +
        |(∫ v, l y v ∂(D x₀)) - (∫ v, l x₀ v ∂(D x₀))| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((∫ v, l y v ∂(D y)) - (∫ v, l y v ∂(D x₀)))
      ((∫ v, l y v ∂(D x₀)) - (∫ v, l x₀ v ∂(D x₀)))
  linarith

/-- Global `(ε + 1) * L₂`-Lipschitz bound on the expected gradient
`x ↦ ∫ v, gradL x v ∂(D x)` when `D` is `ε`-sensitive probability-valued and `gradL` is
`L₂`-Lipschitz in both `x` and `v`. -/
theorem norm_expected_grad_sub_le
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {gradL : E → V → E} {ε L₂ : ℝ}
    (hD : IsEpsSensitive D ε) (hL₂ : 0 ≤ L₂)
    (hprob : ∀ y, IsProbabilityMeasure (D y))
    (hgrad_int : ∀ y z, Integrable (gradL y) (D z))
    (hgrad_lip_x : ∀ y z v, ‖gradL y v - gradL z v‖ ≤ L₂ * ‖y - z‖)
    (hgrad_lip_v : ∀ y v₁ v₂, ‖gradL y v₁ - gradL y v₂‖ ≤ L₂ * dist v₁ v₂)
    (x y : E) :
    ‖(∫ v, gradL x v ∂(D x)) - (∫ v, gradL y v ∂(D y))‖ ≤ (ε + 1) * L₂ * ‖x - y‖ := by
  have htri : ‖(∫ v, gradL x v ∂(D x)) - (∫ v, gradL y v ∂(D y))‖ ≤
      ‖(∫ v, gradL x v ∂(D x)) - (∫ v, gradL x v ∂(D y))‖ +
        ‖(∫ v, gradL x v ∂(D y)) - (∫ v, gradL y v ∂(D y))‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      ((∫ v, gradL x v ∂(D x)) - (∫ v, gradL x v ∂(D y)))
      ((∫ v, gradL x v ∂(D y)) - (∫ v, gradL y v ∂(D y)))
  have h1 : ‖(∫ v, gradL x v ∂(D x)) - (∫ v, gradL x v ∂(D y))‖ ≤ L₂ * ε * ‖x - y‖ := by
    simpa [dist_eq_norm] using norm_integral_sub_integral_le_of_isEpsSensitive hD hL₂
      (hgrad_lip_v x) (hgrad_int x x) (hgrad_int x y)
  have h2 : ‖(∫ v, gradL x v ∂(D y)) - (∫ v, gradL y v ∂(D y))‖ ≤ L₂ * ‖x - y‖ := by
    rw [← integral_sub (hgrad_int x y) (hgrad_int y y)]
    calc ‖∫ v, (gradL x v - gradL y v) ∂(D y)‖
        ≤ ∫ v, ‖gradL x v - gradL y v‖ ∂(D y) := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, L₂ * ‖x - y‖ ∂(D y) :=
          integral_mono ((hgrad_int x y).sub (hgrad_int y y)).norm (integrable_const _)
            (fun v ↦ hgrad_lip_x x y v)
      _ = L₂ * ‖x - y‖ := by simp
  linarith

private lemma armijo_failed_step_bound
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {σ ε L₁ δ rad s : ℝ} {xn xBar : E}
    (hs_pos : 0 < s) (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁)
    (hprob : IsProbabilityMeasure (D xn))
    (hl_lip : ∀ y v₁ v₂, |l y v₁ - l y v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ y z, Integrable (l y) (D z))
    (hgrad_int : ∀ y, Integrable (gradL y) (D xn))
    (hdiff : ∀ z, HasFDerivAt (fun w ↦ ∫ v, l w v ∂(D xn))
      (innerSL ℝ (∫ v, gradL z v ∂(D xn))) z)
    (hrad : ∀ y z v, ‖y - xBar‖ < rad → ‖z - xBar‖ < rad → ‖gradL y v - gradL z v‖ ≤ δ)
    (hxn_lt : ‖xn - xBar‖ < rad / 2)
    (hs_lt : s * ‖∫ v, gradL xn v ∂(D xn)‖ < rad / 2)
    (hgn_pos : 0 < ‖∫ v, gradL xn v ∂(D xn)‖)
    (hfail : (∫ v, l xn v ∂(D xn)) -
        (∫ v, l (xn - s • ∫ v, gradL xn v ∂(D xn)) v ∂(D (xn - s • ∫ v, gradL xn v ∂(D xn)))) <
      σ * s * ‖∫ v, gradL xn v ∂(D xn)‖ ^ 2) :
    (1 - σ) * ‖∫ v, gradL xn v ∂(D xn)‖ - ε * L₁ ≤ δ := by
  set gn : E := ∫ v, gradL xn v ∂(D xn)
  set yn : E := xn - s • gn
  have hψ_diff : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ ∫ v, l (xn - u • gn) v ∂(D xn))
      (-⟪∫ v, gradL (xn - t • gn) v ∂(D xn), gn⟫_ℝ) t := fun t ↦ by
    have hseg : HasDerivAt (fun u : ℝ ↦ xn - u • gn) (-gn) t := by
      simpa using ((hasDerivAt_id t).smul_const gn).const_sub xn
    have hcomp := (hdiff (xn - t • gn)).comp_hasDerivAt t hseg
    simpa [Function.comp_def, inner_neg_right] using hcomp
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun u : ℝ ↦ ∫ v, l (xn - u • gn) v ∂(D xn))
    (fun u : ℝ ↦ -⟪∫ v, gradL (xn - u • gn) v ∂(D xn), gn⟫_ℝ) hs_pos
    (fun u _ ↦ (hψ_diff u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hψ_diff u)
  set zn : E := xn - θ • gn
  have hmvt : (∫ v, l xn v ∂(D xn)) - (∫ v, l yn v ∂(D xn)) =
      s * ⟪∫ v, gradL zn v ∂(D xn), gn⟫_ℝ := by
    simp only [zero_smul, sub_zero] at hθ_eq
    have hmul := congrArg (· * s) hθ_eq
    field_simp [hs_pos.ne'] at hmul
    linarith
  have hkr := abs_integral_sub_integral_le_of_isEpsSensitive hD hL₁
    (hl_lip yn) (hl_int yn xn) (hl_int yn yn)
  have hdist_xy : dist xn yn = s * ‖gn‖ := by
    rw [dist_eq_norm, show xn - yn = s • gn by simp [yn], norm_smul,
      Real.norm_of_nonneg hs_pos.le]
  rw [hdist_xy] at hkr
  have hzn_near : ‖zn - xBar‖ < rad := by
    have h1 : ‖zn - xn‖ ≤ s * ‖gn‖ := by
      rw [show zn - xn = -(θ • gn) by simp [zn], norm_neg, norm_smul,
        Real.norm_of_nonneg hθ_mem.1.le]
      exact mul_le_mul_of_nonneg_right hθ_mem.2.le (norm_nonneg _)
    have htri : ‖zn - xBar‖ ≤ ‖zn - xn‖ + ‖xn - xBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (zn - xn) (xn - xBar)
    linarith
  have hxn_near : ‖xn - xBar‖ < rad := by linarith [norm_nonneg (xn - xBar)]
  have hgrad_diff_le : ‖(∫ v, gradL zn v ∂(D xn)) - gn‖ ≤ δ := by
    rw [← integral_sub (hgrad_int zn) (hgrad_int xn)]
    calc ‖∫ v, (gradL zn v - gradL xn v) ∂(D xn)‖
        ≤ ∫ v, ‖gradL zn v - gradL xn v‖ ∂(D xn) := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, δ ∂(D xn) :=
          integral_mono ((hgrad_int zn).sub (hgrad_int xn)).norm (integrable_const _)
            (fun v ↦ hrad zn xn v hzn_near hxn_near)
      _ = δ := by simp
  have hinner_low : ‖gn‖ ^ 2 - δ * ‖gn‖ ≤ ⟪∫ v, gradL zn v ∂(D xn), gn⟫_ℝ := by
    have hsplit : ⟪∫ v, gradL zn v ∂(D xn), gn⟫_ℝ =
        ‖gn‖ ^ 2 + ⟪(∫ v, gradL zn v ∂(D xn)) - gn, gn⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs : -(δ * ‖gn‖) ≤ ⟪(∫ v, gradL zn v ∂(D xn)) - gn, gn⟫_ℝ := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm
        ((∫ v, gradL zn v ∂(D xn)) - gn) gn)).1
      have h2 := mul_le_mul_of_nonneg_right hgrad_diff_le (norm_nonneg gn)
      linarith
    linarith
  have hkr_low : -(L₁ * ε * (s * ‖gn‖)) ≤
      (∫ v, l yn v ∂(D xn)) - (∫ v, l yn v ∂(D yn)) := (abs_le.mp hkr).1
  have hcomb : s * (‖gn‖ ^ 2 - δ * ‖gn‖) - L₁ * ε * (s * ‖gn‖) < σ * s * ‖gn‖ ^ 2 := by
    have hmul_s := mul_le_mul_of_nonneg_left hinner_low hs_pos.le
    linarith
  have hsgn_pos : 0 < s * ‖gn‖ := mul_pos hs_pos hgn_pos
  nlinarith

/-- **Proposition `prop::converge-stationary-armijo`** (repaired for `σ ∈ (0, 1)` and
`L₁`-Lipschitz continuity in `v`): for an AGD sequence using Armijo backtracking on a real
inner-product space, every subsequential limit point `xBar` satisfies
`‖∫ v, gradL xBar v ∂(D xBar)‖ ≤ ε * L₁ / (1 - σ)`. -/
theorem converge_stationary_armijo
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {α₀ β σ ε L₁ : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {φ : ℕ → ℕ} {xBar : E}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁)
    (hprob : ∀ y, IsProbabilityMeasure (D y))
    (hl_lip : ∀ y v₁ v₂, |l y v₁ - l y v₂| ≤ L₁ * dist v₁ v₂)
    (hl_int : ∀ y z, Integrable (l y) (D z))
    (hgrad_int : ∀ y z, Integrable (gradL y) (D z))
    (hdiff : ∀ y z, HasFDerivAt (fun w ↦ ∫ v, l w v ∂(D y))
      (innerSL ℝ (∫ v, gradL z v ∂(D y))) z)
    (hg_cont : ContinuousAt (fun y ↦ ∫ v, gradL y v ∂(D y)) xBar)
    (hgrad_equi : ∀ δ > 0, ∃ r > 0, ∀ y z v,
      ‖y - xBar‖ < r → ‖z - xBar‖ < r → ‖gradL y v - gradL z v‖ ≤ δ)
    (hstep : ∀ r, x (r + 1) = x r - η r • (∫ v, gradL (x r) v ∂(D (x r))))
    (harm : ∀ r, IsArmijoBacktrackingStep (fun y ↦ ∫ v, l y v ∂(D y))
      (fun y ↦ ∫ v, gradL y v ∂(D y)) α₀ β σ (x r) (η r))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    ‖∫ v, gradL xBar v ∂(D xBar)‖ ≤ ε * L₁ / (1 - σ) := by
  let f : E → ℝ := fun y ↦ ∫ v, l y v ∂(D y)
  let g : E → E := fun y ↦ ∫ v, gradL y v ∂(D y)
  have hf_cont : ContinuousAt f xBar :=
    continuousAt_expected_obj hD hL₁ hl_lip (Eventually.of_forall fun y ↦ hl_int y y)
      (Eventually.of_forall fun y ↦ hl_int y xBar) (hdiff xBar xBar).continuousAt
  have hη_pos : ∀ r, 0 < η r := fun r ↦ by
    obtain ⟨m, hm, _, _⟩ := harm r
    rw [hm]
    exact mul_pos hα₀ (pow_pos hβ₀ m)
  have hf_dec : ∀ r, σ * η r * ‖g (x r)‖ ^ 2 ≤ f (x r) - f (x (r + 1)) := fun r ↦ by
    obtain ⟨_, _, hdec, _⟩ := harm r
    simpa [f, g, hstep r] using hdec
  have hf_anti : Antitone (f ∘ x) := antitone_nat_of_succ_le fun r ↦ by
    have hnonneg : 0 ≤ σ * η r * ‖g (x r)‖ ^ 2 := by
      have := hη_pos r; positivity
    dsimp only [Function.comp_apply]
    linarith [hf_dec r]
  have hf_sub_lim : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f xBar)) :=
    hf_cont.tendsto.comp hφ_lim
  have hf_bdd : ∀ r, f xBar ≤ f (x r) := fun r ↦
    le_of_tendsto hf_sub_lim <|
      (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop r)).mono fun n hn ↦ hf_anti hn
  have hf_lim : Tendsto (fun r ↦ f (x r)) atTop (𝓝 (f xBar)) := by
    have hci : Tendsto (fun r ↦ f (x r)) atTop (𝓝 (⨅ r, f (x r))) :=
      tendsto_atTop_ciInf hf_anti ⟨f xBar, by rintro _ ⟨r, rfl⟩; exact hf_bdd r⟩
    have heq : ⨅ r, f (x r) = f xBar :=
      tendsto_nhds_unique (hci.comp hφ_mono.tendsto_atTop) hf_sub_lim
    rwa [heq] at hci
  have hdiff_lim : Tendsto (fun n ↦ f (x (φ n)) - f (x (φ n + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ f (x r) - f (x (r + 1))) atTop (𝓝 0) := by
      simpa using hf_lim.sub (hf_lim.comp (tendsto_add_atTop_nat 1))
    exact h1.comp hφ_mono.tendsto_atTop
  by_contra hlt
  push Not at hlt
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  set G : ℝ := ‖g xBar‖
  have hG_pos : 0 < G := (div_nonneg (mul_nonneg hD.nonneg hL₁) h1σ.le).trans_lt hlt
  have hgap : 0 < (1 - σ) * G - ε * L₁ := by
    have := (div_lt_iff₀ h1σ).mp hlt
    linarith
  have hgn_lim : Tendsto (fun n ↦ ‖g (x (φ n))‖) atTop (𝓝 G) :=
    (hg_cont.tendsto.comp hφ_lim).norm
  have hη_sub_lim : Tendsto (fun n ↦ η (φ n)) atTop (𝓝 0) := by
    have hden : 0 < σ * (G / 2) ^ 2 := by positivity
    have hupp : Tendsto
        (fun n ↦ (f (x (φ n)) - f (x (φ n + 1))) / (σ * (G / 2) ^ 2)) atTop (𝓝 0) := by
      simpa using hdiff_lim.div_const (σ * (G / 2) ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ (hη_pos (φ n)).le) ?_ hupp
    filter_upwards [hgn_lim.eventually (Ioi_mem_nhds (half_lt_self hG_pos))] with n hgn
    have hsq : (G / 2) ^ 2 ≤ ‖g (x (φ n))‖ ^ 2 := by nlinarith
    have hmul : σ * (G / 2) ^ 2 * η (φ n) ≤ f (x (φ n)) - f (x (φ n + 1)) := by
      have hση : 0 ≤ σ * η (φ n) := mul_nonneg hσ₀.le (hη_pos (φ n)).le
      have h1 : σ * (G / 2) ^ 2 * η (φ n) ≤ σ * η (φ n) * ‖g (x (φ n))‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hση
        linarith
      exact h1.trans (hf_dec (φ n))
    exact (le_div_iff₀ hden).mpr (by linarith)
  set δ : ℝ := ((1 - σ) * G - ε * L₁) / 2
  have hδ_pos : 0 < δ := half_pos hgap
  obtain ⟨rad, hrad_pos, hrad⟩ := hgrad_equi δ hδ_pos
  have hs_lim : Tendsto (fun n ↦ (η (φ n) / β) * ‖g (x (φ n))‖) atTop (𝓝 0) := by
    simpa using (hη_sub_lim.div_const β).mul hgn_lim
  have hev_ineq : ∀ᶠ n in atTop, (1 - σ) * ‖g (x (φ n))‖ - ε * L₁ ≤ δ := by
    have hx_near : ∀ᶠ n in atTop, ‖x (φ n) - xBar‖ < rad / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).eventually
        (Iio_mem_nhds (half_pos hrad_pos))
    filter_upwards [hη_sub_lim.eventually (Iio_mem_nhds hα₀),
      hgn_lim.eventually (Ioi_mem_nhds (half_lt_self hG_pos)),
      hx_near, hs_lim.eventually (Iio_mem_nhds (half_pos hrad_pos))]
      with n hη_lt hgn_gt hx_lt hs_lt
    obtain ⟨m, hm_eq, _, hm_fail⟩ := harm (φ n)
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, pow_zero, mul_one] at hm_eq
      linarith
    have hm_pred : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos
    set s : ℝ := α₀ * β ^ (m - 1)
    have hs_eq : s = η (φ n) / β := by
      have hpow : β ^ m = β ^ (m - 1) * β := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne), pow_succ]
      rw [hm_eq, hpow]
      field_simp [hβ₀.ne']
      rfl
    exact armijo_failed_step_bound (mul_pos hα₀ (pow_pos hβ₀ _)) hD hL₁ (hprob (x (φ n)))
      hl_lip hl_int (fun y ↦ hgrad_int y (x (φ n))) (hdiff (x (φ n))) hrad hx_lt
      (by change s * _ < _; rw [hs_eq]; exact hs_lt) (by linarith) (hm_fail (m - 1) hm_pred)
  have hlim_le : (1 - σ) * G - ε * L₁ ≤ δ :=
    le_of_tendsto ((hgn_lim.const_mul (1 - σ)).sub_const (ε * L₁)) hev_ineq
  dsimp only [δ] at hlim_le
  linarith

/-- Corollary of `converge_stationary_armijo` when `gradL` is globally `L₂`-Lipschitz in both `x`
and `v`: gradient continuity and uniform equicontinuity follow automatically. -/
theorem converge_stationary_armijo_of_lipschitzGrad
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {α₀ β σ ε L₁ L₂ : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {φ : ℕ → ℕ} {xBar : E}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hD : IsEpsSensitive D ε) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hprob : ∀ y, IsProbabilityMeasure (D y))
    (hl_lip : ∀ y v₁ v₂, |l y v₁ - l y v₂| ≤ L₁ * dist v₁ v₂)
    (hgrad_lip_x : ∀ y z v, ‖gradL y v - gradL z v‖ ≤ L₂ * ‖y - z‖)
    (hgrad_lip_v : ∀ y v₁ v₂, ‖gradL y v₁ - gradL y v₂‖ ≤ L₂ * dist v₁ v₂)
    (hl_int : ∀ y z, Integrable (l y) (D z))
    (hgrad_int : ∀ y z, Integrable (gradL y) (D z))
    (hdiff : ∀ y z, HasFDerivAt (fun w ↦ ∫ v, l w v ∂(D y))
      (innerSL ℝ (∫ v, gradL z v ∂(D y))) z)
    (hstep : ∀ r, x (r + 1) = x r - η r • (∫ v, gradL (x r) v ∂(D (x r))))
    (harm : ∀ r, IsArmijoBacktrackingStep (fun y ↦ ∫ v, l y v ∂(D y))
      (fun y ↦ ∫ v, gradL y v ∂(D y)) α₀ β σ (x r) (η r))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    ‖∫ v, gradL xBar v ∂(D xBar)‖ ≤ ε * L₁ / (1 - σ) := by
  have hg_cont : ContinuousAt (fun y ↦ ∫ v, gradL y v ∂(D y)) xBar := by
    have hK : 0 ≤ (ε + 1) * L₂ := by have := hD.nonneg; positivity
    have hlip : LipschitzWith (Real.toNNReal ((ε + 1) * L₂))
        (fun y ↦ ∫ v, gradL y v ∂(D y)) :=
      LipschitzWith.of_dist_le_mul fun y z ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal _ hK] using
          norm_expected_grad_sub_le hD hL₂ hprob hgrad_int hgrad_lip_x hgrad_lip_v y z
    exact hlip.continuous.continuousAt
  have hgrad_equi : ∀ δ > 0, ∃ r > 0, ∀ y z v,
      ‖y - xBar‖ < r → ‖z - xBar‖ < r → ‖gradL y v - gradL z v‖ ≤ δ := by
    intro δ hδ
    refine ⟨δ / (2 * (L₂ + 1)), by positivity, fun y z v hy hz ↦ ?_⟩
    have htri : ‖y - z‖ ≤ ‖y - xBar‖ + ‖z - xBar‖ := by
      have := norm_sub_le (y - xBar) (z - xBar)
      simpa [sub_sub_sub_cancel_right] using this
    have h2r : ‖y - z‖ ≤ δ / (L₂ + 1) := by
      have : 2 * (δ / (2 * (L₂ + 1))) = δ / (L₂ + 1) := by
        field_simp [(by linarith : L₂ + 1 ≠ 0)]
      linarith
    calc ‖gradL y v - gradL z v‖
        ≤ L₂ * ‖y - z‖ := hgrad_lip_x y z v
      _ ≤ L₂ * (δ / (L₂ + 1)) := mul_le_mul_of_nonneg_left h2r hL₂
      _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < L₂ + 1)]
        nlinarith
  exact converge_stationary_armijo hα₀ hβ₀ hσ₀ hσ₁ hD hL₁ hprob hl_lip hl_int hgrad_int
    hdiff hg_cont hgrad_equi hstep harm hφ_mono hφ_lim

end ArmijoBacktracking

/-! ### 3. Diminishing Step-Size Convergence (`prop::converge-stationary`) -/

section DiminishingStep

private lemma integrable_of_integral_eq_one
    {V : Type*} [MeasurableSpace V] {ν : Measure V} {p : V → ℝ}
    (hp : ∫ v, p v ∂ν = 1) : Integrable p ν := by
  by_contra h
  rw [integral_undef h] at hp
  norm_num at hp

private lemma integrable_smul_of_bounded
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]
    {ν : Measure V} [IsFiniteMeasure ν] {a : V → ℝ} {b : V → E} {A B : ℝ}
    (ha_meas : AEStronglyMeasurable a ν) (hb_meas : AEStronglyMeasurable b ν)
    (ha : ∀ v, |a v| ≤ A) (hb : ∀ v, ‖b v‖ ≤ B) :
    Integrable (fun v ↦ a v • b v) ν := by
  refine (integrable_const (A * B)).mono' (ha_meas.smul hb_meas) (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (ha v) (hb v) (norm_nonneg _) ((abs_nonneg _).trans (ha v))

private lemma norm_integral_l_smul_gradPdf_sub_le
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]
    {ν : Measure V} [IsFiniteMeasure ν]
    {l : E → V → ℝ} {gradPdf : E → V → E} {L₁ L₃ L₄ L₅ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₄ : 0 ≤ L₄)
    (hl_meas : ∀ x, AEStronglyMeasurable (l x) ν)
    (hgradPdf_meas : ∀ x, AEStronglyMeasurable (gradPdf x) ν)
    (hl_lip_x : ∀ x y v, |l x v - l y v| ≤ L₁ * ‖x - y‖)
    (hgradPdf_lip : ∀ x y v, ‖gradPdf x v - gradPdf y v‖ ≤ L₃ * ‖x - y‖)
    (hl_bdd : ∀ x v, |l x v| ≤ L₄)
    (hgradPdf_bdd : ∀ x v, ‖gradPdf x v‖ ≤ L₅)
    (x y : E) :
    ‖(∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν)‖ ≤
      (ν Set.univ).toReal * (L₁ * L₅ + L₄ * L₃) * ‖x - y‖ := by
  have hint : ∀ a b, Integrable (fun v ↦ l a v • gradPdf b v) ν := fun a b ↦
    integrable_smul_of_bounded (hl_meas a) (hgradPdf_meas b) (hl_bdd a) (hgradPdf_bdd b)
  have htri : ‖(∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν)‖ ≤
      ‖(∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l x v • gradPdf y v ∂ν)‖ +
        ‖(∫ v, l x v • gradPdf y v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      ((∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l x v • gradPdf y v ∂ν))
      ((∫ v, l x v • gradPdf y v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν))
  have hIa : ‖(∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l x v • gradPdf y v ∂ν)‖ ≤
      (ν Set.univ).toReal * (L₄ * L₃ * ‖x - y‖) := by
    rw [← integral_sub (hint x x) (hint x y)]
    calc ‖∫ v, (l x v • gradPdf x v - l x v • gradPdf y v) ∂ν‖
        ≤ ∫ v, ‖l x v • gradPdf x v - l x v • gradPdf y v‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, L₄ * (L₃ * ‖x - y‖) ∂ν := by
          refine integral_mono ((hint x x).sub (hint x y)).norm (integrable_const _) fun v ↦ ?_
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hl_bdd x v) (hgradPdf_lip x y v) (norm_nonneg _) hL₄
      _ = (ν Set.univ).toReal * (L₄ * L₃ * ‖x - y‖) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]; ring
  have hIb : ‖(∫ v, l x v • gradPdf y v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν)‖ ≤
      (ν Set.univ).toReal * (L₁ * L₅ * ‖x - y‖) := by
    rw [← integral_sub (hint x y) (hint y y)]
    calc ‖∫ v, (l x v • gradPdf y v - l y v • gradPdf y v) ∂ν‖
        ≤ ∫ v, ‖l x v • gradPdf y v - l y v • gradPdf y v‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, (L₁ * ‖x - y‖) * L₅ ∂ν := by
          refine integral_mono ((hint x y).sub (hint y y)).norm (integrable_const _) fun v ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hl_lip_x x y v) (hgradPdf_bdd y v) (norm_nonneg _)
            (mul_nonneg hL₁ (norm_nonneg _))
      _ = (ν Set.univ).toReal * (L₁ * L₅ * ‖x - y‖) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]; ring
  linarith

private lemma norm_integral_pdf_smul_gradL_fixed_sub_le
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]
    {ν : Measure V} {pdf : V → ℝ} {gradL : E → V → E} {L₂ : ℝ} {x y : E}
    (hpdf_nonneg : ∀ v, 0 ≤ pdf v) (hpdf_one : ∫ v, pdf v ∂ν = 1)
    (hint1 : Integrable (fun v ↦ pdf v • gradL x v) ν)
    (hint2 : Integrable (fun v ↦ pdf v • gradL y v) ν)
    (hgradL_lip_x : ∀ v, ‖gradL x v - gradL y v‖ ≤ L₂ * ‖x - y‖) :
    ‖(∫ v, pdf v • gradL x v ∂ν) - (∫ v, pdf v • gradL y v ∂ν)‖ ≤ L₂ * ‖x - y‖ := by
  have hpdf_int : Integrable pdf ν := integrable_of_integral_eq_one hpdf_one
  rw [← integral_sub hint1 hint2]
  calc ‖∫ v, (pdf v • gradL x v - pdf v • gradL y v) ∂ν‖
      ≤ ∫ v, ‖pdf v • gradL x v - pdf v • gradL y v‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ v, pdf v * (L₂ * ‖x - y‖) ∂ν := by
        refine integral_mono (hint1.sub hint2).norm (hpdf_int.mul_const _) fun v ↦ ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hpdf_nonneg v)]
        exact mul_le_mul_of_nonneg_left (hgradL_lip_x v) (hpdf_nonneg v)
    _ = L₂ * ‖x - y‖ := by
        rw [integral_mul_const, hpdf_one, one_mul]

/-- Norm bound on the distribution-gradient perturbation term
`‖∫ v, l x v • gradPdf x v ∂ν‖ ≤ L₄ * L₅ * (ν Set.univ).toReal` under `assum::bound` and
`assum::same-limit-range`. -/
theorem norm_integral_smul_gradPdf_le
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]
    {ν : Measure V} [IsFiniteMeasure ν] {l : V → ℝ} {gradPdf : V → E} {L₄ L₅ : ℝ}
    (hL₄ : 0 ≤ L₄)
    (hl_meas : AEStronglyMeasurable l ν) (hgradPdf_meas : AEStronglyMeasurable gradPdf ν)
    (hl_bdd : ∀ v, |l v| ≤ L₄) (hgradPdf_bdd : ∀ v, ‖gradPdf v‖ ≤ L₅) :
    ‖∫ v, l v • gradPdf v ∂ν‖ ≤ L₄ * L₅ * (ν Set.univ).toReal := by
  have hint := integrable_smul_of_bounded hl_meas hgradPdf_meas hl_bdd hgradPdf_bdd
  calc ‖∫ v, l v • gradPdf v ∂ν‖
      ≤ ∫ v, ‖l v • gradPdf v‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _v, L₄ * L₅ ∂ν := by
        refine integral_mono hint.norm (integrable_const _) fun v ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hl_bdd v) (hgradPdf_bdd v) (norm_nonneg _) hL₄
    _ = L₄ * L₅ * (ν Set.univ).toReal := by
        rw [integral_const, smul_eq_mul, Measure.real_def]; ring

/-- **Proposition `prop::converge-stationary` (Step 1)**: under finite base measure `ν`
(`S_Ω := (ν Set.univ).toReal`), `ε`-sensitive probability densities `pdf`, `assum::lip`
together with `v`-Lipschitzness of `gradL`, `assum::bound`, and Leibniz differentiation
(`hasFDerivAt_integral_mul_pdf`), the expected objective `f x = ∫ v, l x v * pdf x v ∂ν` has
globally Lipschitz gradient with constant `(ε + 1) * L₂ + S_Ω * (L₁ * L₅ + L₄ * L₃)`. -/
theorem hasLipschitzGrad_expected_objective
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {ν : Measure V} [IsFiniteMeasure ν]
    {l pdf : E → V → ℝ} {gradL gradPdf : E → V → E}
    {ε L₁ L₂ L₃ L₄ L₅ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hL₄ : 0 ≤ L₄) (hL₅ : 0 ≤ L₅)
    (hpdf_nonneg : ∀ x v, 0 ≤ pdf x v)
    (hpdf_one : ∀ x, ∫ v, pdf x v ∂ν = 1)
    (hD : IsEpsSensitive (fun x ↦ ν.withDensity (fun v ↦ ENNReal.ofReal (pdf x v))) ε)
    (hl_meas : ∀ x, AEStronglyMeasurable (l x) ν)
    (hgradPdf_meas : ∀ x, AEStronglyMeasurable (gradPdf x) ν)
    (hpdf_gradL_int : ∀ x y, Integrable (fun v ↦ pdf y v • gradL x v) ν)
    (hl_lip_x : ∀ x y v, |l x v - l y v| ≤ L₁ * ‖x - y‖)
    (hgradL_lip_x : ∀ x y v, ‖gradL x v - gradL y v‖ ≤ L₂ * ‖x - y‖)
    (hgradL_lip_v : ∀ x v₁ v₂, ‖gradL x v₁ - gradL x v₂‖ ≤ L₂ * dist v₁ v₂)
    (hgradPdf_lip : ∀ x y v, ‖gradPdf x v - gradPdf y v‖ ≤ L₃ * ‖x - y‖)
    (hl_bdd : ∀ x v, |l x v| ≤ L₄)
    (hgradPdf_bdd : ∀ x v, ‖gradPdf x v‖ ≤ L₅)
    (hf_diff : ∀ x, HasFDerivAt (fun z ↦ ∫ v, l z v * pdf z v ∂ν)
      (innerSL ℝ ((∫ v, pdf x v • gradL x v ∂ν) + (∫ v, l x v • gradPdf x v ∂ν))) x) :
    TauCeti.HasLipschitzGrad
      ((ε + 1) * L₂ + (ν Set.univ).toReal * (L₁ * L₅ + L₄ * L₃))
      (fun x ↦ ∫ v, l x v * pdf x v ∂ν)
      (fun x ↦ (∫ v, pdf x v • gradL x v ∂ν) + (∫ v, l x v • gradPdf x v ∂ν)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by have := hD.nonneg; positivity, hf_diff, fun x y ↦ ?_⟩
  let D : E → Measure V := fun z ↦ ν.withDensity (fun v ↦ ENNReal.ofReal (pdf z v))
  have hpdf_aem : ∀ z, AEMeasurable (fun v ↦ ENNReal.ofReal (pdf z v)) ν := fun z ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (integrable_of_integral_eq_one (hpdf_one z)).aemeasurable
  have hD_int_eq : ∀ a b, ∫ v, gradL a v ∂(D b) = ∫ v, pdf b v • gradL a v ∂ν := fun a b ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hpdf_aem b)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpdf_nonneg b v)]
  have hD_integrable : ∀ a b, Integrable (gradL a) (D b) := fun a b ↦ by
    rw [integrable_withDensity_iff_integrable_smul₀' (hpdf_aem b)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun v ↦ (ENNReal.ofReal (pdf b v)).toReal • gradL a v) =
        fun v ↦ pdf b v • gradL a v := funext fun v ↦ by
      rw [ENNReal.toReal_ofReal (hpdf_nonneg b v)]
    rw [heq]
    exact hpdf_gradL_int a b
  have hI := norm_integral_l_smul_gradPdf_sub_le hL₁ hL₄ hl_meas hgradPdf_meas hl_lip_x
    hgradPdf_lip hl_bdd hgradPdf_bdd x y
  have hIIa : ‖(∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν)‖ ≤
      ε * L₂ * ‖x - y‖ := by
    rw [← hD_int_eq x x, ← hD_int_eq x y]
    have h := norm_integral_sub_integral_le_of_isEpsSensitive hD hL₂ (hgradL_lip_v x)
      (hD_integrable x x) (hD_integrable x y)
    rw [dist_eq_norm] at h
    linarith
  have hIIb := norm_integral_pdf_smul_gradL_fixed_sub_le (hpdf_nonneg y) (hpdf_one y)
    (hpdf_gradL_int x y) (hpdf_gradL_int y y) (hgradL_lip_x x y)
  have hsplit : ((∫ v, pdf x v • gradL x v ∂ν) + (∫ v, l x v • gradPdf x v ∂ν)) -
      ((∫ v, pdf y v • gradL y v ∂ν) + (∫ v, l y v • gradPdf y v ∂ν)) =
      ((∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν)) +
      ((∫ v, pdf y v • gradL x v ∂ν) - (∫ v, pdf y v • gradL y v ∂ν)) +
      ((∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν)) := by abel
  rw [hsplit]
  have h1 := norm_add_le
    (((∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν)) +
      ((∫ v, pdf y v • gradL x v ∂ν) - (∫ v, pdf y v • gradL y v ∂ν)))
    ((∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν))
  have h2 := norm_add_le
    ((∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν))
    ((∫ v, pdf y v • gradL x v ∂ν) - (∫ v, pdf y v • gradL y v ∂ν))
  linarith

/-- **Proposition `prop::converge-stationary` (Step 1 variant without `v`-Lipschitz)**: assuming
bounded gradient `‖gradL x v‖ ≤ L₁` and Lipschitz density `|pdf x v - pdf y v| ≤ L₅ * ‖x - y‖`
(as follows from MVT and `‖gradPdf‖ ≤ L₅`), the expected objective has globally Lipschitz gradient
with constant `L₂ + S_Ω * (2 * L₁ * L₅ + L₄ * L₃)` without requiring `v`-Lipschitzness of `gradL`
or `ε`-sensitivity. -/
theorem hasLipschitzGrad_expected_objective_without_vLip
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace V]
    {ν : Measure V} [IsFiniteMeasure ν]
    {l pdf : E → V → ℝ} {gradL gradPdf : E → V → E}
    {L₁ L₂ L₃ L₄ L₅ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hL₄ : 0 ≤ L₄) (hL₅ : 0 ≤ L₅)
    (hpdf_nonneg : ∀ x v, 0 ≤ pdf x v)
    (hpdf_one : ∀ x, ∫ v, pdf x v ∂ν = 1)
    (hl_meas : ∀ x, AEStronglyMeasurable (l x) ν)
    (hgradL_meas : ∀ x, AEStronglyMeasurable (gradL x) ν)
    (hgradPdf_meas : ∀ x, AEStronglyMeasurable (gradPdf x) ν)
    (hl_lip_x : ∀ x y v, |l x v - l y v| ≤ L₁ * ‖x - y‖)
    (hgradL_bdd : ∀ x v, ‖gradL x v‖ ≤ L₁)
    (hgradL_lip_x : ∀ x y v, ‖gradL x v - gradL y v‖ ≤ L₂ * ‖x - y‖)
    (hpdf_lip : ∀ x y v, |pdf x v - pdf y v| ≤ L₅ * ‖x - y‖)
    (hgradPdf_lip : ∀ x y v, ‖gradPdf x v - gradPdf y v‖ ≤ L₃ * ‖x - y‖)
    (hl_bdd : ∀ x v, |l x v| ≤ L₄)
    (hgradPdf_bdd : ∀ x v, ‖gradPdf x v‖ ≤ L₅)
    (hf_diff : ∀ x, HasFDerivAt (fun z ↦ ∫ v, l z v * pdf z v ∂ν)
      (innerSL ℝ ((∫ v, pdf x v • gradL x v ∂ν) + (∫ v, l x v • gradPdf x v ∂ν))) x) :
    TauCeti.HasLipschitzGrad
      (L₂ + (ν Set.univ).toReal * (2 * L₁ * L₅ + L₄ * L₃))
      (fun x ↦ ∫ v, l x v * pdf x v ∂ν)
      (fun x ↦ (∫ v, pdf x v • gradL x v ∂ν) + (∫ v, l x v • gradPdf x v ∂ν)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, hf_diff, fun x y ↦ ?_⟩
  have hpdf_gradL_int : ∀ a b, Integrable (fun v ↦ pdf b v • gradL a v) ν := fun a b ↦ by
    have hp := integrable_of_integral_eq_one (hpdf_one b)
    refine (hp.norm.mul_const L₁).mono' (hp.aestronglyMeasurable.smul (hgradL_meas a))
      (Eventually.of_forall fun v ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hgradL_bdd a v) (norm_nonneg _)
  have hI := norm_integral_l_smul_gradPdf_sub_le hL₁ hL₄ hl_meas hgradPdf_meas hl_lip_x
    hgradPdf_lip hl_bdd hgradPdf_bdd x y
  have hIIa : ‖(∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν)‖ ≤
      (ν Set.univ).toReal * (L₁ * L₅ * ‖x - y‖) := by
    rw [← integral_sub (hpdf_gradL_int x x) (hpdf_gradL_int x y)]
    calc ‖∫ v, (pdf x v • gradL x v - pdf y v • gradL x v) ∂ν‖
        ≤ ∫ v, ‖pdf x v • gradL x v - pdf y v • gradL x v‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, (L₅ * ‖x - y‖) * L₁ ∂ν := by
          refine integral_mono ((hpdf_gradL_int x x).sub (hpdf_gradL_int x y)).norm
            (integrable_const _) fun v ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hpdf_lip x y v) (hgradL_bdd x v) (norm_nonneg _)
            (mul_nonneg hL₅ (norm_nonneg _))
      _ = (ν Set.univ).toReal * (L₁ * L₅ * ‖x - y‖) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]; ring
  have hIIb := norm_integral_pdf_smul_gradL_fixed_sub_le (hpdf_nonneg y) (hpdf_one y)
    (hpdf_gradL_int x y) (hpdf_gradL_int y y) (hgradL_lip_x x y)
  have hsplit : ((∫ v, pdf x v • gradL x v ∂ν) + (∫ v, l x v • gradPdf x v ∂ν)) -
      ((∫ v, pdf y v • gradL y v ∂ν) + (∫ v, l y v • gradPdf y v ∂ν)) =
      ((∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν)) +
      ((∫ v, pdf y v • gradL x v ∂ν) - (∫ v, pdf y v • gradL y v ∂ν)) +
      ((∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν)) := by abel
  rw [hsplit]
  have h1 := norm_add_le
    (((∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν)) +
      ((∫ v, pdf y v • gradL x v ∂ν) - (∫ v, pdf y v • gradL y v ∂ν)))
    ((∫ v, l x v • gradPdf x v ∂ν) - (∫ v, l y v • gradPdf y v ∂ν))
  have h2 := norm_add_le
    ((∫ v, pdf x v • gradL x v ∂ν) - (∫ v, pdf y v • gradL x v ∂ν))
    ((∫ v, pdf y v • gradL x v ∂ν) - (∫ v, pdf y v • gradL y v ∂ν))
  linarith

private lemma sum_range_shift_sub {a : ℕ → ℝ} (R N : ℕ) :
    ∑ k ∈ Finset.range N, a (R + k) =
      (∑ r ∈ Finset.range (R + N), a r) - (∑ r ∈ Finset.range R, a r) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, Finset.sum_range_succ]
    ring

private lemma sum_range_telescope {a : ℕ → ℝ} (R N : ℕ) :
    ∑ k ∈ Finset.range N, (a (R + k) - a (R + k + 1)) = a R - a (R + N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
    ring

private lemma sum_Ico_telescope_vec {E : Type*} [AddCommGroup E] {x : ℕ → E} {m n : ℕ}
    (hmn : m ≤ n) :
    ∑ r ∈ Finset.Ico m n, (x r - x (r + 1)) = x m - x n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih]
    abel

/-- **Proposition `prop::converge-stationary` (Step 2, repaired)**: for an `L`-smooth objective `f`
whose gradient decomposes as `gradF = g + c` with bounded perturbation `‖c x‖ ≤ M`, diminishing
non-summable step sizes (`η r > 0`, `η r → 0`, `∑ η r = ∞`), and objective bounded below along
the iterates `x (r + 1) = x r - η r • g (x r)`, the gradient norms visit `(-∞, M + δ)` infinitely
often for every `δ > 0` (`liminf ‖g (x r)‖ ≤ M`). -/
theorem diminishing_step_liminf_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {gradF g c : E → E} {L M : ℝ} {x : ℕ → E} {η : ℕ → ℝ}
    (hL : TauCeti.HasLipschitzGrad L f gradF)
    (hdecomp : ∀ y, gradF y = g y + c y)
    (hM : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M)
    (hη_pos : ∀ r, 0 < η r)
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hη_sum : Tendsto (fun N ↦ ∑ r ∈ Finset.range N, η r) atTop atTop)
    (hbdd : ∃ f_min, ∀ r, f_min ≤ f (x r))
    (hstep : ∀ r, x (r + 1) = x r - η r • g (x r)) :
    ∀ δ > 0, ∃ᶠ r in atTop, ‖g (x r)‖ < M + δ := by
  intro δ hδ
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hnot
  set θ : ℝ := δ / (2 * (M + δ))
  have hMδ_pos : 0 < M + δ := by linarith
  have hθ_pos : 0 < θ := by positivity
  have hηL_lim : Tendsto (fun r ↦ L * η r / 2) atTop (𝓝 0) := by
    simpa using (hη_lim.const_mul L).div_const 2
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (hηL_lim.eventually (Iio_mem_nhds hθ_pos))
  set R : ℕ := max R₁ R₂
  obtain ⟨f_min, hf_min⟩ := hbdd
  set c₀ : ℝ := (M + δ) * (δ / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hdec : ∀ r ≥ R, c₀ * η r ≤ f (x r) - f (x (r + 1)) := by
    intro r hr
    have hg_ge : M + δ ≤ ‖g (x r)‖ := le_of_not_gt (hR₁ r ((le_max_left R₁ R₂).trans hr))
    have hLη_le : L * η r / 2 ≤ θ := (hR₂ r ((le_max_right R₁ R₂).trans hr)).le
    have hdesc := hL.apply_le_add_inner_add_div_norm_sq (x r) (x (r + 1))
    have hdx : x (r + 1) - x r = -(η r • g (x r)) := by rw [hstep r]; abel
    rw [hdx, hdecomp (x r), inner_neg_right, real_inner_smul_right, inner_add_left,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (hη_pos r).le,
      mul_pow] at hdesc
    have hcs : -(M * ‖g (x r)‖) ≤ ⟪c (x r), g (x r)⟫_ℝ := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm (c (x r)) (g (x r)))).1
      have h2 := mul_le_mul_of_nonneg_right (hc (x r)) (norm_nonneg (g (x r)))
      linarith
    have h1θ : 0 ≤ 1 - θ := by
      have : θ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hprod : (1 - θ) * (M + δ) ≤ (1 - L * η r / 2) * ‖g (x r)‖ :=
      mul_le_mul (by linarith) hg_ge hMδ_pos.le (by linarith)
    have hθ_cancel : θ * (M + δ) = δ / 2 := by
      dsimp [θ]
      field_simp [hMδ_pos.ne']
    have hbracket : δ / 2 ≤ (1 - L * η r / 2) * ‖g (x r)‖ - M := by nlinarith
    have hηg : η r * (M + δ) ≤ η r * ‖g (x r)‖ :=
      mul_le_mul_of_nonneg_left hg_ge (hη_pos r).le
    have hstep1 : c₀ * η r ≤ η r * ‖g (x r)‖ * ((1 - L * η r / 2) * ‖g (x r)‖ - M) := by
      have h1 : c₀ * η r = (η r * (M + δ)) * (δ / 2) := by dsimp [c₀]; ring
      rw [h1]
      exact mul_le_mul hηg hbracket (by positivity) (mul_nonneg (hη_pos r).le (norm_nonneg _))
    have hstep2 : η r * ‖g (x r)‖ * ((1 - L * η r / 2) * ‖g (x r)‖ - M) ≤
        f (x r) - f (x (r + 1)) := by
      have hη_cs : -(η r * (M * ‖g (x r)‖)) ≤ η r * ⟪c (x r), g (x r)⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left hcs (hη_pos r).le
        linarith
      nlinarith
    exact hstep1.trans hstep2
  have hsum_bdd : ∀ N : ℕ, ∑ r ∈ Finset.range (R + N), η r ≤
      (∑ r ∈ Finset.range R, η r) + (f (x R) - f_min) / c₀ := by
    intro N
    have htel : c₀ * ∑ k ∈ Finset.range N, η (R + k) ≤ f (x R) - f (x (R + N)) := by
      rw [Finset.mul_sum, ← sum_range_telescope (a := fun r ↦ f (x r)) R N]
      exact Finset.sum_le_sum fun k _ ↦ hdec (R + k) (Nat.le_add_right R k)
    have hle : c₀ * ∑ k ∈ Finset.range N, η (R + k) ≤ f (x R) - f_min :=
      htel.trans (by linarith [hf_min (R + N)])
    rw [sum_range_shift_sub R N] at hle
    have hdiv : (∑ r ∈ Finset.range (R + N), η r) - (∑ r ∈ Finset.range R, η r) ≤
        (f (x R) - f_min) / c₀ := (le_div_iff₀ hc₀_pos).mpr (by linarith)
    linarith
  have htend_shift : Tendsto (fun N ↦ ∑ r ∈ Finset.range (R + N), η r) atTop atTop :=
    hη_sum.comp ((tendsto_add_atTop_nat R).congr fun n ↦ Nat.add_comm n R)
  obtain ⟨N, hN⟩ := (htend_shift.eventually_gt_atTop
    ((∑ r ∈ Finset.range R, η r) + (f (x R) - f_min) / c₀)).exists
  linarith [hsum_bdd N]

/-- Specialization of `diminishing_step_liminf_le` connecting Step 1
(`hasLipschitzGrad_expected_objective`) directly to Step 2 with the explicit perturbation bound
`M = L₄ * L₅ * (ν Set.univ).toReal`. -/
theorem diminishing_step_liminf_le_pdf_bound
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {ν : Measure V} [IsFiniteMeasure ν]
    {l pdf : E → V → ℝ} {gradL gradPdf : E → V → E}
    {ε L₁ L₂ L₃ L₄ L₅ : ℝ} {x : ℕ → E} {η : ℕ → ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hL₄ : 0 ≤ L₄) (hL₅ : 0 ≤ L₅)
    (hpdf_nonneg : ∀ y v, 0 ≤ pdf y v)
    (hpdf_one : ∀ y, ∫ v, pdf y v ∂ν = 1)
    (hD : IsEpsSensitive (fun y ↦ ν.withDensity (fun v ↦ ENNReal.ofReal (pdf y v))) ε)
    (hl_meas : ∀ y, AEStronglyMeasurable (l y) ν)
    (hgradPdf_meas : ∀ y, AEStronglyMeasurable (gradPdf y) ν)
    (hpdf_gradL_int : ∀ y z, Integrable (fun v ↦ pdf z v • gradL y v) ν)
    (hl_lip_x : ∀ y z v, |l y v - l z v| ≤ L₁ * ‖y - z‖)
    (hgradL_lip_x : ∀ y z v, ‖gradL y v - gradL z v‖ ≤ L₂ * ‖y - z‖)
    (hgradL_lip_v : ∀ y v₁ v₂, ‖gradL y v₁ - gradL y v₂‖ ≤ L₂ * dist v₁ v₂)
    (hgradPdf_lip : ∀ y z v, ‖gradPdf y v - gradPdf z v‖ ≤ L₃ * ‖y - z‖)
    (hl_bdd : ∀ y v, |l y v| ≤ L₄)
    (hgradPdf_bdd : ∀ y v, ‖gradPdf y v‖ ≤ L₅)
    (hf_diff : ∀ y, HasFDerivAt (fun z ↦ ∫ v, l z v * pdf z v ∂ν)
      (innerSL ℝ ((∫ v, pdf y v • gradL y v ∂ν) + (∫ v, l y v • gradPdf y v ∂ν))) y)
    (hη_pos : ∀ r, 0 < η r)
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hη_sum : Tendsto (fun N ↦ ∑ r ∈ Finset.range N, η r) atTop atTop)
    (hbdd : ∃ f_min, ∀ r, f_min ≤ ∫ v, l (x r) v * pdf (x r) v ∂ν)
    (hstep : ∀ r, x (r + 1) = x r - η r • ∫ v, pdf (x r) v • gradL (x r) v ∂ν) :
    ∀ δ > 0, ∃ᶠ r in atTop,
      ‖∫ v, pdf (x r) v • gradL (x r) v ∂ν‖ < L₄ * L₅ * (ν Set.univ).toReal + δ :=
  diminishing_step_liminf_le
    (hasLipschitzGrad_expected_objective hL₁ hL₂ hL₃ hL₄ hL₅ hpdf_nonneg hpdf_one hD
      hl_meas hgradPdf_meas hpdf_gradL_int hl_lip_x hgradL_lip_x hgradL_lip_v
      hgradPdf_lip hl_bdd hgradPdf_bdd hf_diff)
    (fun _ ↦ rfl) (by positivity)
    (fun y ↦ norm_integral_smul_gradPdf_le hL₄ (hl_meas y) (hgradPdf_meas y)
      (hl_bdd y) (hgradPdf_bdd y))
    hη_pos hη_lim hη_sum hbdd hstep

/-- Whole-sequence convergence under non-summable nonnegative step sizes: if the entire iterate
sequence `x (r + 1) = x r - η r • g (x r)` converges to `xBar` where `g` is continuous and
`∑ η r = ∞`, then `g xBar = 0`. -/
theorem diminishing_step_stationary_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {x : ℕ → E} {η : ℕ → ℝ} {xBar : E}
    (hg_cont : ContinuousAt g xBar)
    (hη_nonneg : ∀ r, 0 ≤ η r)
    (hη_sum : Tendsto (fun N ↦ ∑ r ∈ Finset.range N, η r) atTop atTop)
    (hstep : ∀ r, x (r + 1) = x r - η r • g (x r))
    (hlim : Tendsto x atTop (𝓝 xBar)) :
    g xBar = 0 := by
  by_contra hne
  have hg_pos : 0 < ‖g xBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hinner_lim : Tendsto (fun r ↦ ⟪g xBar, g (x r)⟫_ℝ) atTop (𝓝 (‖g xBar‖ ^ 2)) := by
    have h := (innerSL ℝ (g xBar)).continuous.continuousAt.tendsto.comp (hg_cont.tendsto.comp hlim)
    simpa [Function.comp_def, real_inner_self_eq_norm_sq] using h
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (hinner_lim.eventually (Ioi_mem_nhds (half_lt_self hg_pos)))
  have htel : ∀ N : ℕ, (‖g xBar‖ ^ 2 / 2) * ∑ k ∈ Finset.range N, η (R + k) ≤
      ⟪g xBar, x R - x (R + N)⟫_ℝ := by
    intro N
    have heq : ⟪g xBar, x R - x (R + N)⟫_ℝ =
        ∑ k ∈ Finset.range N, ⟪g xBar, x (R + k) - x (R + k + 1)⟫_ℝ := by
      have hvec : x R - x (R + N) = ∑ k ∈ Finset.range N, (x (R + k) - x (R + k + 1)) := by
        induction N with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]; abel
      rw [hvec, inner_sum]
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdx : x (R + k) - x (R + k + 1) = η (R + k) • g (x (R + k)) := by
      rw [hstep (R + k)]; abel
    rw [hdx, real_inner_smul_right]
    have hge := (hR (R + k) (Nat.le_add_right R k)).le
    have := mul_le_mul_of_nonneg_left hge (hη_nonneg (R + k))
    linarith
  have hnat_shift : Tendsto (fun N : ℕ ↦ R + N) atTop atTop :=
    (tendsto_add_atTop_nat R).congr fun n ↦ Nat.add_comm n R
  have htop : Tendsto (fun N ↦ (‖g xBar‖ ^ 2 / 2) * ∑ k ∈ Finset.range N, η (R + k))
      atTop atTop := by
    have hshift : Tendsto (fun N ↦ ∑ r ∈ Finset.range (R + N), η r) atTop atTop :=
      hη_sum.comp hnat_shift
    have hsub : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, η (R + k)) atTop atTop := by
      simp_rw [sum_range_shift_sub R]
      exact hshift.atTop_add tendsto_const_nhds
    exact hsub.const_mul_atTop (half_pos hg_pos)
  have hconv : Tendsto (fun N ↦ ⟪g xBar, x R - x (R + N)⟫_ℝ) atTop
      (𝓝 ⟪g xBar, x R - xBar⟫_ℝ) := by
    have hseq : Tendsto (fun N ↦ x R - x (R + N)) atTop (𝓝 (x R - xBar)) :=
      tendsto_const_nhds.sub (hlim.comp hnat_shift)
    exact ((innerSL ℝ (g xBar)).continuous.continuousAt.tendsto).comp hseq
  obtain ⟨N, hN1, hN2⟩ := ((htop.eventually_gt_atTop (⟪g xBar, x R - xBar⟫_ℝ + 1)).and
    (hconv.eventually (Iio_mem_nhds (lt_add_one ⟪g xBar, x R - xBar⟫_ℝ)))).exists
  linarith [htel N]

/-- Decision-independent (`c = 0`) full-sequence gradient vanishing (Bertsekas's Lipschitz-gradient
argument): for an `L`-smooth objective `f` bounded below along `x (r + 1) = x r - η r • g (x r)`
with `η r > 0`, `η r → 0`, and `∑ η r = ∞`, the full sequence of gradient norms converges to `0`. -/
theorem diminishing_step_tendsto_norm_grad_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L : ℝ} {x : ℕ → E} {η : ℕ → ℝ}
    (hL : TauCeti.HasLipschitzGrad L f g)
    (hη_pos : ∀ r, 0 < η r)
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hη_sum : Tendsto (fun N ↦ ∑ r ∈ Finset.range N, η r) atTop atTop)
    (hbdd : ∃ f_min, ∀ r, f_min ≤ f (x r))
    (hstep : ∀ r, x (r + 1) = x r - η r • g (x r)) :
    Tendsto (fun r ↦ ‖g (x r)‖) atTop (𝓝 0) := by
  classical
  have hinf : ∀ δ > 0, ∃ᶠ r in atTop, ‖g (x r)‖ < δ := by
    intro δ hδ
    simpa using diminishing_step_liminf_le hL (fun y ↦ (add_zero (g y)).symm) le_rfl
      (fun _ ↦ by simp) hη_pos hη_lim hη_sum hbdd hstep δ hδ
  rcases hL.nonneg.eq_or_lt with hL0 | hL_pos
  · have hg_const : ∀ y z, g y = g z := fun y z ↦ by
      have h := hL.lipschitz y z
      rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
      exact h
    have hg0 : ∀ r, ‖g (x r)‖ = 0 := fun r ↦ by
      by_contra hne
      have hpos : 0 < ‖g (x r)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      obtain ⟨k, hk⟩ := (hinf ‖g (x r)‖ hpos).exists
      rw [hg_const (x k) (x r)] at hk
      exact lt_irrefl _ hk
    simp_rw [hg0]
    exact tendsto_const_nhds
  · have hηL_lim : Tendsto (fun r ↦ L * η r / 2) atTop (𝓝 0) := by
      simpa using (hη_lim.const_mul L).div_const 2
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      (hηL_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨f_min, hf_min⟩ := hbdd
    have hdec : ∀ r ≥ R₀, (1 / 2) * (η r * ‖g (x r)‖ ^ 2) ≤ f (x r) - f (x (r + 1)) := by
      intro r hr
      have hdesc := hL.apply_le_add_inner_add_div_norm_sq (x r) (x (r + 1))
      have hdx : x (r + 1) - x r = -(η r • g (x r)) := by rw [hstep r]; abel
      rw [hdx, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
        norm_smul, Real.norm_of_nonneg (hη_pos r).le, mul_pow] at hdesc
      have hLη := (hR₀ r hr).le
      have hnonneg : 0 ≤ η r * ‖g (x r)‖ ^ 2 := mul_nonneg (hη_pos r).le (sq_nonneg _)
      nlinarith
    have hsumm : Summable (fun r ↦ η r * ‖g (x r)‖ ^ 2) := by
      refine summable_of_sum_range_le (fun r ↦ mul_nonneg (hη_pos r).le (sq_nonneg _))
        (c := (∑ r ∈ Finset.range R₀, η r * ‖g (x r)‖ ^ 2) + 2 * (f (x R₀) - f_min)) fun N ↦ ?_
      rcases le_total N R₀ with hNR | hRN
      · have hle : ∑ r ∈ Finset.range N, η r * ‖g (x r)‖ ^ 2 ≤
            ∑ r ∈ Finset.range R₀, η r * ‖g (x r)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNR)
            (fun r _ _ ↦ mul_nonneg (hη_pos r).le (sq_nonneg _))
        linarith [hf_min R₀]
      · set M : ℕ := N - R₀
        have hN_eq : N = R₀ + M := (Nat.add_sub_of_le hRN).symm
        rw [hN_eq]
        have htail : (1 / 2) * ∑ k ∈ Finset.range M, η (R₀ + k) * ‖g (x (R₀ + k))‖ ^ 2 ≤
            f (x R₀) - f (x (R₀ + M)) := by
          rw [Finset.mul_sum, ← sum_range_telescope (a := fun r ↦ f (x r)) R₀ M]
          exact Finset.sum_le_sum fun k _ ↦ hdec (R₀ + k) (Nat.le_add_right R₀ k)
        have hshift := sum_range_shift_sub (a := fun r ↦ η r * ‖g (x r)‖ ^ 2) R₀ M
        linarith [hf_min (R₀ + M)]
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
    set ε : ℝ := ε₀ / 2
    have hε_pos : 0 < ε := half_pos hε₀
    have hcauchy : CauchySeq (fun N ↦ ∑ r ∈ Finset.range N, η r * ‖g (x r)‖ ^ 2) :=
      hsumm.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hcauchy (ε ^ 2 / L) (by positivity)
    obtain ⟨m, hm_ge, hm_dist⟩ := hfreq N₀
    have hm_norm : 2 * ε ≤ ‖g (x m)‖ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm_dist
      dsimp only [ε]
      linarith
    have hex_d : ∃ d : ℕ, ‖g (x (m + d))‖ < ε := by
      obtain ⟨k, hk_ge, hk_lt⟩ := (Filter.frequently_atTop.mp (hinf ε hε_pos)) m
      exact ⟨k - m, by rwa [Nat.add_sub_of_le hk_ge]⟩
    set d : ℕ := Nat.find hex_d
    set n : ℕ := m + d
    have hn_lt : ‖g (x n)‖ < ε := Nat.find_spec hex_d
    have hmn : m ≤ n := Nat.le_add_right m d
    have hmid : ∀ r ∈ Finset.Ico m n, ε ≤ ‖g (x r)‖ := by
      intro r hr
      have hrm : m ≤ r := (Finset.mem_Ico.mp hr).1
      have hrn : r < m + d := (Finset.mem_Ico.mp hr).2
      have hlt_d : r - m < d := by omega
      have := Nat.find_min hex_d hlt_d
      rw [Nat.add_sub_of_le hrm] at this
      exact le_of_not_gt this
    have hcross : ε < L * ∑ r ∈ Finset.Ico m n, η r * ‖g (x r)‖ := by
      have h1 : ε < ‖g (x m) - g (x n)‖ := by
        have := norm_sub_norm_le (g (x m)) (g (x n))
        linarith
      have h2 : ‖g (x m) - g (x n)‖ ≤ L * ‖x m - x n‖ := hL.lipschitz (x m) (x n)
      have h3 : ‖x m - x n‖ ≤ ∑ r ∈ Finset.Ico m n, η r * ‖g (x r)‖ := by
        rw [← sum_Ico_telescope_vec hmn]
        calc ‖∑ r ∈ Finset.Ico m n, (x r - x (r + 1))‖
            ≤ ∑ r ∈ Finset.Ico m n, ‖x r - x (r + 1)‖ := norm_sum_le _ _
          _ = ∑ r ∈ Finset.Ico m n, η r * ‖g (x r)‖ := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [show x r - x (r + 1) = η r • g (x r) by rw [hstep r]; abel, norm_smul,
                Real.norm_of_nonneg (hη_pos r).le]
      exact h1.trans_le (h2.trans (mul_le_mul_of_nonneg_left h3 hL_pos.le))
    have hsq_lt : ε ^ 2 < L * ∑ r ∈ Finset.Ico m n, η r * ‖g (x r)‖ ^ 2 := by
      have hmul : ε * ε < L * ∑ r ∈ Finset.Ico m n, ε * (η r * ‖g (x r)‖) := by
        rw [← Finset.mul_sum]
        have := mul_lt_mul_of_pos_left hcross hε_pos
        linarith
      have hsum_le : ∑ r ∈ Finset.Ico m n, ε * (η r * ‖g (x r)‖) ≤
          ∑ r ∈ Finset.Ico m n, η r * ‖g (x r)‖ ^ 2 := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hge := hmid r hr
        have hnonneg : 0 ≤ η r * ‖g (x r)‖ := mul_nonneg (hη_pos r).le (norm_nonneg _)
        have hmul_r := mul_le_mul_of_nonneg_left hge hnonneg
        linarith
      have := mul_le_mul_of_nonneg_left hsum_le hL_pos.le
      nlinarith
    have htail_lt : ∑ r ∈ Finset.Ico m n, η r * ‖g (x r)‖ ^ 2 < ε ^ 2 / L := by
      have hd := hN₀ n (hm_ge.trans hmn) m hm_ge
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn,
        abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hη_pos r).le (sq_nonneg _))] at hd
      exact hd
    have htail_mul : L * ∑ r ∈ Finset.Ico m n, η r * ‖g (x r)‖ ^ 2 < ε ^ 2 := by
      have := (lt_div_iff₀ hL_pos).mp htail_lt
      linarith
    linarith

/-- Decision-independent (`c = 0`) subsequential stationarity: every subsequential limit point
`xBar` of diminishing-step gradient descent on an `L`-smooth objective bounded below along the
iterates satisfies `g xBar = 0`. -/
theorem diminishing_step_stationary_of_zero_perturbation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {φ : ℕ → ℕ} {xBar : E}
    (hL : TauCeti.HasLipschitzGrad L f g)
    (hη_pos : ∀ r, 0 < η r)
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hη_sum : Tendsto (fun N ↦ ∑ r ∈ Finset.range N, η r) atTop atTop)
    (hbdd : ∃ f_min, ∀ r, f_min ≤ f (x r))
    (hstep : ∀ r, x (r + 1) = x r - η r • g (x r))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    g xBar = 0 := by
  have hzero := (diminishing_step_tendsto_norm_grad_zero hL hη_pos hη_lim hη_sum hbdd hstep).comp
    hφ_mono.tendsto_atTop
  have hlim : Tendsto (fun n ↦ ‖g (x (φ n))‖) atTop (𝓝 ‖g xBar‖) :=
    (hL.continuous_grad.continuousAt.tendsto.comp hφ_lim).norm
  exact norm_eq_zero.mp (tendsto_nhds_unique hlim hzero)

end DiminishingStep

end Papers.arxiv_2304_13924
