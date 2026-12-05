module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Polunin, Vladimir Vasilyev,
   Nelly Erygina, "Mapping properties of certain integral operators", arXiv:2305.08214 (v1),
   https://arxiv.org/abs/2305.08214v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_08214.Defs

import PaperLib.Analysis.IntegralOperator.MixedHilleTamarkin

/-!
# Boundedness of Power-Kernel Integral Operators on Weighted Hilbert Spaces

This module formalizes Section 2 of Victor Polunin, Vladimir Vasilyev, and Nelly Erygina,
*Mapping properties of certain integral operators* (`arXiv:2305.08214v1`).

Given a scalar field `𝕜` satisfying `[RCLike 𝕜]` and a measurable kernel `K : ℝ → ℝ → 𝕜` obeying
the power bound `‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)` almost everywhere on `ℝ × ℝ` (in
particular, any kernel satisfying the two-sided equivalence
`|K(x, y)| ∼ (1 + |x| + |y|) ^ (-κ)`), we study the integral operator
$$(Kf)(x) = \int_{-\infty}^{+\infty} K(x, y) f(y)\,dy$$
acting between the power-weighted Hilbert spaces
`Papers.arxiv_2305_08214.WeightedSobolevH 𝕜 s` with norm
$$\|f\|_s = \left(\int_{\mathbb{R}} |f(x)|^2 (1 + |x|)^{2s}\,dx\right)^{1/2}.$$

When `s₁ < 0` and `max (1 / 2 - s₁) (1 + s₂ - s₁) < κ`, conjugating the unweighted `(2, 2, 2)`
Hille–Tamarkin operator for `(x, y) ↦ (1 + |x|) ^ s₂ • K x y * (1 + |y|) ^ (-s₁)` by the
weight-transfer linear isometries `Papers.arxiv_2305_08214.powerWeightL2Isometry` yields a
continuous linear map `Papers.arxiv_2305_08214.hilbertPowerKernelCLM` from
`WeightedSobolevH 𝕜 s₁` to `WeightedSobolevH 𝕜 s₂` acting almost everywhere by
`x ↦ ∫ y : ℝ, K x y * f y`. Specializing to `s₁ = s₂ = s < 0` gives the bounded endomorphism
`Papers.arxiv_2305_08214.hilbertPowerKernelEndCLM` under `max (1 / 2 - s) 1 < κ`.

Finally, we establish intended-domain non-vacuity and sharpness witnesses: the constant function
`1` does not belong to unweighted `L²(ℝ)` yet lies in `WeightedSobolevH ℝ (-1)` and is mapped by
`modelPowerKernel ℝ 2` to the nonzero function `x ↦ 2 / (1 + |x|)` in both
`WeightedSobolevH ℝ (-1 / 2)` and `WeightedSobolevH ℝ (-1)`, whereas for positive source weight
`s₁ = 2 > 0` (with `s₂ = 0`, `κ = 0`, and `max (1 / 2 - s₁) (1 + s₂ - s₁) = -1 < 0`) the function
`y ↦ (1 + |y|) ^ (-3) ∈ WeightedSobolevH ℝ 2` is mapped by `modelPowerKernel ℝ 0 = 1` to the
constant `1 ∉ WeightedSobolevH ℝ 0`.

## Main declarations

* `Papers.arxiv_2305_08214.integrable_hilbertPowerKernel_mul_of_le`,
  `Papers.arxiv_2305_08214.ae_integrable_hilbertPowerKernel_mul_of_lt`,
  `Papers.arxiv_2305_08214.ae_integrable_hilbertPowerKernel_mul`: fiberwise Lebesgue integrability
  of `y ↦ K x y * f y` for `f : WeightedSobolevH 𝕜 s₁`.
* `Papers.arxiv_2305_08214.hilbertPowerKernelCLM`: continuous linear integral operator
  `WeightedSobolevH 𝕜 s₁ →L[𝕜] WeightedSobolevH 𝕜 s₂` for `s₁ < 0` and
  `max (1 / 2 - s₁) (1 + s₂ - s₁) < κ`, together with
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelCLM`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelCLM_eq_iff`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelCLM_congr_ae`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelCLMOfEquiv`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelCLMOfEquiv_eq`,
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelCLMOfEquiv`, and
  `Papers.arxiv_2305_08214.exists_hilbertPowerKernel_norm_sq_le`.
* `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLM`: diagonal continuous linear operator
  `WeightedSobolevH 𝕜 s →L[𝕜] WeightedSobolevH 𝕜 s` for `s < 0` and `max (1 / 2 - s) 1 < κ`,
  together with `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLM_def`,
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLM_eq_iff`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLMOfEquiv`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLMOfEquiv_eq`, and
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelEndCLMOfEquiv`.
* `Papers.arxiv_2305_08214.memLp_two_one_add_abs_rpow_powerWeightMeasure_iff`,
  `Papers.arxiv_2305_08214.powerWeightMeasure_zero`,
  `Papers.arxiv_2305_08214.not_memLp_two_const_one_volume`,
  `Papers.arxiv_2305_08214.memLp_two_const_one_powerWeightMeasure_neg_two`,
  `Papers.arxiv_2305_08214.constOneWeightedSobolevHNegOne`,
  `Papers.arxiv_2305_08214.coeFn_constOneWeightedSobolevHNegOne`,
  `Papers.arxiv_2305_08214.integral_modelPowerKernel_two_mul_one`,
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelCLM_modelPowerKernel_two_constOne`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelCLM_modelPowerKernel_two_constOne_ne_zero`,
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelEndCLM_modelPowerKernel_two_constOne`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLM_modelPowerKernel_two_constOne_ne_zero`,
  `Papers.arxiv_2305_08214.not_memLp_hilbertPowerKernel_pos_weight_witness`: intended-domain
  non-vacuity and negative-weight sharpness witnesses.

## Source correspondence

* `arXiv:2305.08214v1`, Section 2, Theorem 1 (boundedness of $K : H^{s_1}(\mathbb{R}) \to
  H^{s_2}(\mathbb{R})$ for $s_1 < 0$ and $\varkappa > \max\{1/2 - s_1, 1 + s_2 - s_1\}$, and the
  squared weighted-norm bound in its proof):
  `Papers.arxiv_2305_08214.ae_integrable_hilbertPowerKernel_mul`,
  `Papers.arxiv_2305_08214.integrable_hilbertPowerKernel_mul_of_le`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelCLM`,
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelCLM`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelCLMOfEquiv`,
  `Papers.arxiv_2305_08214.exists_hilbertPowerKernel_norm_sq_le`.
* `arXiv:2305.08214v1`, Section 2, Corollary 1 (boundedness of $K : H^s(\mathbb{R}) \to
  H^s(\mathbb{R})$ for $s < 0$ and $\varkappa > \max\{1/2 - s, 1\}$):
  `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.coeFn_hilbertPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.hilbertPowerKernelEndCLMOfEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08214

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Private weight-conjugation helpers -/

section PrivateHelpers

private theorem holderConjugate_two_two : (2 : ℝ).HolderConjugate 2 :=
  Real.holderConjugate_iff.2 (by norm_num)

private theorem memLp_two_rpow_smul_weightedSobolevH {𝕜 : Type*} [RCLike 𝕜] {s : ℝ}
    (f : WeightedSobolevH 𝕜 s) :
    MemLp (fun y : ℝ ↦ ((1 + |y|) ^ s : ℝ) • (f : ℝ → 𝕜) y) (ENNReal.ofReal 2) volume := by
  refine (Lp.memLp (powerWeightL2Isometry 𝕜 (2 * s) f)).ae_eq ?_
  filter_upwards [coeFn_powerWeightL2Isometry f] with y hy
  rw [hy, mul_div_cancel_left₀ s two_ne_zero]

private noncomputable def hilbertWeightedKernel {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (s₁ s₂ : ℝ) (x y : ℝ) : 𝕜 :=
  ((1 + |x|) ^ s₂ : ℝ) • K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)

private theorem hilbertWeightedKernel_mul_rpow_smul {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (s₁ s₂ x y : ℝ) (v : 𝕜) :
    hilbertWeightedKernel K s₁ s₂ x y * (((1 + |y|) ^ s₁ : ℝ) • v) =
      ((1 + |x|) ^ s₂ : ℝ) • (K x y * v) := by
  dsimp only [hilbertWeightedKernel]
  have hy0 : 0 < 1 + |y| := one_add_abs_pos y
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  have hcancel : (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜) * (((1 + |y|) ^ s₁ : ℝ) : 𝕜) = 1 := by
    rw [← map_mul, ← Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero, map_one]
  calc (algebraMap ℝ 𝕜 ((1 + |x|) ^ s₂) * K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)) *
        (algebraMap ℝ 𝕜 ((1 + |y|) ^ s₁) * v)
      = algebraMap ℝ 𝕜 ((1 + |x|) ^ s₂) * (K x y * v) *
          ((((1 + |y|) ^ (-s₁) : ℝ) : 𝕜) * (((1 + |y|) ^ s₁ : ℝ) : 𝕜)) := by
          simp only [RCLike.algebraMap_eq_ofReal]
          ring
    _ = algebraMap ℝ 𝕜 ((1 + |x|) ^ s₂) * (K x y * v) := by rw [hcancel, mul_one]

private theorem isMixedHilleTamarkinKernel_hilbertWeightedKernel {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ s₂ κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ) :
    IsMixedHilleTamarkinKernel volume volume 2 2 2 (hilbertWeightedKernel K s₁ s₂) := by
  rcases hK.exists_ae_norm_le with ⟨C, hC, hK_bound⟩
  have hinner : 1 / (2 : ℝ) - s₁ < κ := (le_max_left _ _).trans_lt hκ
  have houter : 1 / (2 : ℝ) + 1 / 2 + s₂ - s₁ < κ := by
    linarith [(le_max_right (1 / 2 - s₁) (1 + s₂ - s₁)).trans_lt hκ]
  exact isMixedHilleTamarkinKernel_mul_weighted_power_of_bound holderConjugate_two_two
    one_le_two hs₁.le hinner houter hK.aestronglyMeasurable hC hK_bound

end PrivateHelpers

/-! ### Fiberwise integrability on `WeightedSobolevH` -/

/-- For every `x : ℝ`, if `1 / 2 - s₁ < κ`, `K x` is Borel measurable on `ℝ`, and
`‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)` for all `y : ℝ`, then `y ↦ K x y * f y` is Lebesgue
integrable on `ℝ` for every `f : WeightedSobolevH 𝕜 s₁`. -/
theorem integrable_hilbertPowerKernel_mul_of_le {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ κ C : ℝ} (hκ : 1 / 2 - s₁ < κ) (x : ℝ)
    (hKx : Measurable (K x))
    (hKx_bound : ∀ y : ℝ, ‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ))
    (f : WeightedSobolevH 𝕜 s₁) :
    Integrable (fun y : ℝ ↦ K x y * f y) volume :=
  integrable_power_kernel_mul_of_le holderConjugate_two_two hκ x hKx hKx_bound
    (memLp_two_rpow_smul_weightedSobolevH f)

/-- If `K` satisfies `IsPowerBoundedKernel K κ` with `1 / 2 - s₁ < κ`, then for almost every
`x : ℝ` the fiber `y ↦ K x y * f y` is Lebesgue integrable on `ℝ` for every
`f : WeightedSobolevH 𝕜 s₁`. -/
theorem ae_integrable_hilbertPowerKernel_mul_of_lt {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ κ : ℝ} (hK : IsPowerBoundedKernel K κ)
    (hκ : 1 / 2 - s₁ < κ) (f : WeightedSobolevH 𝕜 s₁) :
    ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume := by
  rcases hK.exists_ae_norm_le with ⟨C, hC, hK_bound⟩
  let K₁ : ℝ × ℝ → 𝕜 := hK.aestronglyMeasurable.mk (Function.uncurry K)
  have hK₁_meas : Measurable K₁ := hK.aestronglyMeasurable.measurable_mk
  have hae_prod : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      K z.1 z.2 = K₁ z ∧ ‖K₁ z‖ ≤ C * (1 + |z.1| + |z.2|) ^ (-κ) := by
    filter_upwards [hK.aestronglyMeasurable.ae_eq_mk, hK_bound] with z hz hbz
    refine ⟨hz, ?_⟩
    dsimp only [K₁]
    rw [← hz]
    exact hbz
  filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with x hx
  let S : Set ℝ := {y : ℝ | ‖K₁ (x, y)‖ ≤ C * (1 + |x| + |y|) ^ (-κ)}
  have hKx_meas : Measurable (fun y : ℝ ↦ K₁ (x, y)) := hK₁_meas.comp measurable_prodMk_left
  have hbound_cont : Continuous (fun y : ℝ ↦ C * (1 + |x| + |y|) ^ (-κ)) :=
    continuous_const.mul
      (((continuous_const.add continuous_abs).rpow_const fun y ↦
        Or.inl (by positivity : (1 + |x| + |y|) ≠ 0)))
  have hS_meas : MeasurableSet S :=
    measurableSet_le hKx_meas.norm hbound_cont.measurable
  let K' : ℝ → ℝ → 𝕜 := fun _ y ↦ S.indicator (fun t ↦ K₁ (x, t)) y
  have hK'_meas : Measurable (K' x) := hKx_meas.indicator hS_meas
  have hK'_bound : ∀ y : ℝ, ‖K' x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ) := fun y ↦ by
    dsimp only [K']
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      exact hy
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  have hint := integrable_hilbertPowerKernel_mul_of_le hκ x hK'_meas hK'_bound f
  refine hint.congr ?_
  filter_upwards [hx] with y ⟨hy_eq, hy_le⟩
  dsimp only [K']
  have hyS : y ∈ S := hy_le
  rw [Set.indicator_of_mem hyS, hy_eq]

/-- Under `IsPowerBoundedKernel K κ`, `s₁ < 0`, and `max (1 / 2 - s₁) (1 + s₂ - s₁) < κ`, the
integrand `y ↦ K x y * f y` is Lebesgue integrable on `ℝ` for almost every `x : ℝ` and every
`f : WeightedSobolevH 𝕜 s₁`. -/
theorem ae_integrable_hilbertPowerKernel_mul {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ s₂ κ : ℝ} (hK : IsPowerBoundedKernel K κ)
    (hs₁ : s₁ < 0) (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ)
    (f : WeightedSobolevH 𝕜 s₁) :
    ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume := by
  have hK_mht := isMixedHilleTamarkinKernel_hilbertWeightedKernel hK hs₁ hκ
  let u := powerWeightL2Isometry 𝕜 (2 * s₁) f
  have hu_coe : ∀ᵐ y : ℝ, u y = ((1 + |y|) ^ s₁ : ℝ) • f y := by
    filter_upwards [coeFn_powerWeightL2Isometry f] with y hy
    rw [hy, mul_div_cancel_left₀ s₁ two_ne_zero]
  filter_upwards [ae_integrable_mixedHilleTamarkin_mul hK_mht (Lp.memLp u)] with x hx
  have hx_smul : Integrable (fun y : ℝ ↦ ((1 + |x|) ^ s₂ : ℝ) • (K x y * f y)) volume := by
    refine hx.congr ?_
    filter_upwards [hu_coe] with y hy
    rw [hy, hilbertWeightedKernel_mul_rpow_smul]
  refine (hx_smul.smul ((1 + |x|) ^ (-s₂) : ℝ)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Pi.smul_apply, smul_smul, ← Real.rpow_add (one_add_abs_pos x), neg_add_cancel,
    Real.rpow_zero, one_smul]

/-! ### Off-diagonal boundedness `WeightedSobolevH 𝕜 s₁ →L[𝕜] WeightedSobolevH 𝕜 s₂` -/

/-- Continuous linear integral operator `WeightedSobolevH 𝕜 s₁ →L[𝕜] WeightedSobolevH 𝕜 s₂`
associated with a kernel `K` satisfying `IsPowerBoundedKernel K κ`, when `s₁ < 0` and
`max (1 / 2 - s₁) (1 + s₂ - s₁) < κ`. -/
noncomputable def hilbertPowerKernelCLM {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ) :
    WeightedSobolevH 𝕜 s₁ →L[𝕜] WeightedSobolevH 𝕜 s₂ :=
  ((powerWeightL2Isometry 𝕜 (2 * s₂)).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((mixedHilleTamarkinCLM (hilbertWeightedKernel K s₁ s₂)
        (isMixedHilleTamarkinKernel_hilbertWeightedKernel hK hs₁ hκ)).comp
      (powerWeightL2Isometry 𝕜 (2 * s₁)).toLinearIsometry.toContinuousLinearMap)

/-- Almost-everywhere integral formula for `hilbertPowerKernelCLM`: for every
`f : WeightedSobolevH 𝕜 s₁`, `(hilbertPowerKernelCLM K hK hs₁ hκ f) x = ∫ y : ℝ, K x y * f y`
for almost every `x : ℝ`. -/
theorem coeFn_hilbertPowerKernelCLM {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ) (f : WeightedSobolevH 𝕜 s₁) :
    ∀ᵐ x : ℝ, hilbertPowerKernelCLM K hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y := by
  let hK_mht := isMixedHilleTamarkinKernel_hilbertWeightedKernel hK hs₁ hκ
  let u := powerWeightL2Isometry 𝕜 (2 * s₁) f
  let v := mixedHilleTamarkinCLM (hilbertWeightedKernel K s₁ s₂) hK_mht u
  have hu_coe : ∀ᵐ y : ℝ, u y = ((1 + |y|) ^ s₁ : ℝ) • f y := by
    filter_upwards [coeFn_powerWeightL2Isometry f] with y hy
    rw [hy, mul_div_cancel_left₀ s₁ two_ne_zero]
  filter_upwards [coeFn_powerWeightL2Isometry_symm (r := 2 * s₂) v,
    coeFn_mixedHilleTamarkinCLM hK_mht u] with x hx_symm hx_mht
  change (powerWeightL2Isometry 𝕜 (2 * s₂)).symm v x = ∫ y : ℝ, K x y * f y
  have hint_eq : (∫ y : ℝ, hilbertWeightedKernel K s₁ s₂ x y * u y) =
      ((1 + |x|) ^ s₂ : ℝ) • ∫ y : ℝ, K x y * f y := by
    calc (∫ y : ℝ, hilbertWeightedKernel K s₁ s₂ x y * u y)
        = ∫ y : ℝ, ((1 + |x|) ^ s₂ : ℝ) • (K x y * f y) := by
          refine integral_congr_ae ?_
          filter_upwards [hu_coe] with y hy
          rw [hy, hilbertWeightedKernel_mul_rpow_smul]
      _ = ((1 + |x|) ^ s₂ : ℝ) • ∫ y : ℝ, K x y * f y := integral_smul _ _
  have hneg_div : -(2 * s₂) / 2 = -s₂ := by ring
  rw [hx_symm, hneg_div, hx_mht, hint_eq, smul_smul, ← Real.rpow_add (one_add_abs_pos x),
    neg_add_cancel, Real.rpow_zero, one_smul]

/-- Almost-everywhere equality characterization of `hilbertPowerKernelCLM K hK hs₁ hκ f = g`. -/
theorem hilbertPowerKernelCLM_eq_iff {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ)
    {f : WeightedSobolevH 𝕜 s₁} {g : WeightedSobolevH 𝕜 s₂} :
    hilbertPowerKernelCLM K hK hs₁ hκ f = g ↔
      ∀ᵐ x : ℝ, (∫ y : ℝ, K x y * f y) = g x := by
  constructor
  · intro h
    subst h
    exact (coeFn_hilbertPowerKernelCLM hK hs₁ hκ f).mono fun _ hx ↦ hx.symm
  · intro h
    refine Lp.ext (ae_eq_powerWeightMeasure_iff.2 ?_)
    filter_upwards [coeFn_hilbertPowerKernelCLM hK hs₁ hκ f, h] with _ hx hgx
    exact hx.trans hgx

/-- `hilbertPowerKernelCLM` depends only on the `(volume.prod volume)`-almost-everywhere
equivalence class of the kernel `K`. -/
theorem hilbertPowerKernelCLM_congr_ae {𝕜 : Type*} [RCLike 𝕜] {K K' : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hK' : IsPowerBoundedKernel K' κ)
    (hs₁ : s₁ < 0) (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ)
    (hEq : Function.uncurry K =ᵐ[volume.prod volume] Function.uncurry K') :
    hilbertPowerKernelCLM K hK hs₁ hκ = hilbertPowerKernelCLM K' hK' hs₁ hκ := by
  refine ContinuousLinearMap.ext fun f ↦ (hilbertPowerKernelCLM_eq_iff hK hs₁ hκ).2 ?_
  filter_upwards [coeFn_hilbertPowerKernelCLM hK' hs₁ hκ f,
    Measure.ae_ae_of_ae_prod hEq] with x hx hxy
  rw [hx]
  refine integral_congr_ae (hxy.mono fun y hy ↦ ?_)
  dsimp only [Function.uncurry] at hy ⊢
  rw [hy]

/-- Continuous linear integral operator `WeightedSobolevH 𝕜 s₁ →L[𝕜] WeightedSobolevH 𝕜 s₂` for a
kernel satisfying the two-sided power-equivalence condition `IsPowerEquivKernel K κ`, when
`s₁ < 0` and `max (1 / 2 - s₁) (1 + s₂ - s₁) < κ`. -/
noncomputable def hilbertPowerKernelCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) {s₁ s₂ κ : ℝ} (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ) :
    WeightedSobolevH 𝕜 s₁ →L[𝕜] WeightedSobolevH 𝕜 s₂ :=
  hilbertPowerKernelCLM K hK.isPowerBoundedKernel hs₁ hκ

@[simp, grind =]
theorem hilbertPowerKernelCLMOfEquiv_eq {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) {s₁ s₂ κ : ℝ} (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ) :
    hilbertPowerKernelCLMOfEquiv K hK hs₁ hκ =
      hilbertPowerKernelCLM K hK.isPowerBoundedKernel hs₁ hκ := by
  rfl

/-- Almost-everywhere integral formula for `hilbertPowerKernelCLMOfEquiv`. -/
theorem coeFn_hilbertPowerKernelCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ : ℝ} (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ) (f : WeightedSobolevH 𝕜 s₁) :
    ∀ᵐ x : ℝ, hilbertPowerKernelCLMOfEquiv K hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_hilbertPowerKernelCLM hK.isPowerBoundedKernel hs₁ hκ f

/-- Squared weighted-norm inequality for a power-bounded integral kernel: when `s₁ < 0` and
`max (1 / 2 - s₁) (1 + s₂ - s₁) < κ`, there exists `M ≥ 0` independent of `f` such that for every
`f : WeightedSobolevH 𝕜 s₁`, the inner fiber `y ↦ K x y * f y` is Lebesgue integrable for almost
every `x : ℝ`, the outer weighted squared norm is Lebesgue integrable on `ℝ`, and
`∫ x : ℝ, (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ 2 ≤
M * ∫ y : ℝ, ‖f y‖ ^ 2 * (1 + |y|) ^ (2 * s₁)`. -/
theorem exists_hilbertPowerKernel_norm_sq_le {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / 2 - s₁) (1 + s₂ - s₁) < κ) :
    ∃ M ≥ (0 : ℝ), ∀ f : WeightedSobolevH 𝕜 s₁,
      (∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume) ∧
        Integrable (fun x : ℝ ↦ (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ 2) volume ∧
        ∫ x : ℝ, (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ 2 ≤
          M * ∫ y : ℝ, ‖f y‖ ^ 2 * (1 + |y|) ^ (2 * s₁) := by
  let T := hilbertPowerKernelCLM K hK hs₁ hκ
  refine ⟨‖T‖ ^ 2, sq_nonneg ‖T‖, fun f ↦ ?_⟩
  have hae_inner : ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume :=
    ae_integrable_hilbertPowerKernel_mul hK hs₁ hκ f
  have hTf_mem : MemLp (T f) (ENNReal.ofReal 2) (powerWeightMeasure (2 * s₂)) := by
    simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (T f)
  have hTf_int : Integrable (fun x : ℝ ↦ ‖T f x‖ ^ (2 : ℝ) * (1 + |x|) ^ (2 * s₂)) volume :=
    ((memLp_powerWeightMeasure_iff zero_lt_two).1 hTf_mem).2
  have hout_ae :
      (fun x : ℝ ↦ ‖T f x‖ ^ (2 : ℝ) * (1 + |x|) ^ (2 * s₂)) =ᵐ[volume]
        fun x : ℝ ↦ (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ 2 := by
    filter_upwards [coeFn_hilbertPowerKernelCLM hK hs₁ hκ f] with x hx
    rw [Real.rpow_two, hx, mul_comm]
  have hout_int :
      Integrable (fun x : ℝ ↦ (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ 2) volume :=
    hTf_int.congr hout_ae
  have hsq : ‖T f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
    calc ‖T f‖ ^ 2
        ≤ (‖T‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2
      _ = ‖T‖ ^ 2 * ‖f‖ ^ 2 := mul_pow ‖T‖ ‖f‖ 2
  have hlhs : ∫ x : ℝ, (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ 2 = ‖T f‖ ^ 2 := by
    rw [norm_sq_weightedSobolevH_eq (T f)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hilbertPowerKernelCLM hK hs₁ hκ f] with x hx
    rw [hx, mul_comm]
  refine ⟨hae_inner, hout_int, ?_⟩
  rw [hlhs, ← norm_sq_weightedSobolevH_eq f]
  exact hsq

/-! ### Diagonal boundedness `WeightedSobolevH 𝕜 s →L[𝕜] WeightedSobolevH 𝕜 s` -/

/-- Diagonal continuous linear integral operator `WeightedSobolevH 𝕜 s →L[𝕜] WeightedSobolevH 𝕜 s`
for a kernel `K` satisfying `IsPowerBoundedKernel K κ`, when `s < 0` and
`max (1 / 2 - s) 1 < κ`. -/
noncomputable def hilbertPowerKernelEndCLM {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / 2 - s) 1 < κ) :
    WeightedSobolevH 𝕜 s →L[𝕜] WeightedSobolevH 𝕜 s :=
  hilbertPowerKernelCLM K hK hs (by simpa only [add_sub_cancel_right] using hκ)

/-- Unfolding equation expressing `hilbertPowerKernelEndCLM` as the `s₁ = s₂ = s` specialization
of `hilbertPowerKernelCLM`. -/
theorem hilbertPowerKernelEndCLM_def {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / 2 - s) 1 < κ) :
    hilbertPowerKernelEndCLM K hK hs hκ =
      hilbertPowerKernelCLM K hK hs (by simpa only [add_sub_cancel_right] using hκ) := by
  rfl

/-- Almost-everywhere integral formula for `hilbertPowerKernelEndCLM`. -/
theorem coeFn_hilbertPowerKernelEndCLM {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / 2 - s) 1 < κ) (f : WeightedSobolevH 𝕜 s) :
    ∀ᵐ x : ℝ, hilbertPowerKernelEndCLM K hK hs hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_hilbertPowerKernelCLM hK hs (by simpa only [add_sub_cancel_right] using hκ) f

/-- Almost-everywhere equality characterization of `hilbertPowerKernelEndCLM K hK hs hκ f = g`. -/
theorem hilbertPowerKernelEndCLM_eq_iff {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ : ℝ} (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / 2 - s) 1 < κ) {f g : WeightedSobolevH 𝕜 s} :
    hilbertPowerKernelEndCLM K hK hs hκ f = g ↔
      ∀ᵐ x : ℝ, (∫ y : ℝ, K x y * f y) = g x :=
  hilbertPowerKernelCLM_eq_iff hK hs (by simpa only [add_sub_cancel_right] using hκ)

/-- Diagonal continuous linear integral operator `WeightedSobolevH 𝕜 s →L[𝕜] WeightedSobolevH 𝕜 s`
for a kernel satisfying the two-sided power-equivalence condition `IsPowerEquivKernel K κ`, when
`s < 0` and `max (1 / 2 - s) 1 < κ`. -/
noncomputable def hilbertPowerKernelEndCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) {s κ : ℝ} (hK : IsPowerEquivKernel K κ) (hs : s < 0)
    (hκ : max (1 / 2 - s) 1 < κ) :
    WeightedSobolevH 𝕜 s →L[𝕜] WeightedSobolevH 𝕜 s :=
  hilbertPowerKernelEndCLM K hK.isPowerBoundedKernel hs hκ

@[simp, grind =]
theorem hilbertPowerKernelEndCLMOfEquiv_eq {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) {s κ : ℝ} (hK : IsPowerEquivKernel K κ) (hs : s < 0)
    (hκ : max (1 / 2 - s) 1 < κ) :
    hilbertPowerKernelEndCLMOfEquiv K hK hs hκ =
      hilbertPowerKernelEndCLM K hK.isPowerBoundedKernel hs hκ := by
  rfl

/-- Almost-everywhere integral formula for `hilbertPowerKernelEndCLMOfEquiv`. -/
theorem coeFn_hilbertPowerKernelEndCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ : ℝ} (hK : IsPowerEquivKernel K κ) (hs : s < 0)
    (hκ : max (1 / 2 - s) 1 < κ) (f : WeightedSobolevH 𝕜 s) :
    ∀ᵐ x : ℝ, hilbertPowerKernelEndCLMOfEquiv K hK hs hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_hilbertPowerKernelEndCLM hK.isPowerBoundedKernel hs hκ f

/-! ### Intended-domain non-vacuity and negative-weight sharpness witnesses -/

/-- Exact power-membership criterion in `WeightedSobolevH ℝ s`: the Japanese-bracket power
`x ↦ (1 + |x|) ^ α` belongs to `L^2(powerWeightMeasure (2 * s))` if and only if
`2 * (α + s) < -1`. -/
theorem memLp_two_one_add_abs_rpow_powerWeightMeasure_iff {α s : ℝ} :
    MemLp (fun x : ℝ ↦ (1 + |x|) ^ α) 2 (powerWeightMeasure (2 * s)) ↔
      2 * (α + s) < -1 := by
  rw [← ENNReal.ofReal_ofNat 2, memLp_powerWeightMeasure_iff zero_lt_two,
    and_iff_right (continuous_one_add_abs_rpow α).aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ ‖(1 + |x|) ^ α‖ ^ (2 : ℝ) * (1 + |x|) ^ (2 * s)) =
      fun x : ℝ ↦ (1 + |x|) ^ (2 * (α + s)) := funext fun x ↦ by
    have hx0 : 0 < 1 + |x| := one_add_abs_pos x
    rw [Real.norm_of_nonneg (one_add_abs_rpow_nonneg α x), ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0]
    congr 1
    ring
  rw [heq, integrable_one_add_abs_rpow_iff]

@[simp]
theorem powerWeightMeasure_zero : powerWeightMeasure 0 = volume := by
  rw [powerWeightMeasure_def]
  simp

/-- The constant function `x ↦ (1 : ℝ)` does not belong to unweighted `L²(ℝ)`. -/
theorem not_memLp_two_const_one_volume :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume : Measure ℝ) := by
  intro h
  have hrpow : MemLp (fun x : ℝ ↦ (1 + |x|) ^ (0 : ℝ)) 2 (powerWeightMeasure (2 * 0)) := by
    simpa only [Real.rpow_zero, mul_zero, powerWeightMeasure_zero] using h
  have hlt := (memLp_two_one_add_abs_rpow_powerWeightMeasure_iff (α := 0) (s := 0)).1 hrpow
  norm_num at hlt

/-- The constant function `x ↦ (1 : ℝ)` belongs to `L^2(powerWeightMeasure (2 * (-1)))`, i.e.
represents an element of `WeightedSobolevH ℝ (-1)`. -/
theorem memLp_two_const_one_powerWeightMeasure_neg_two :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (powerWeightMeasure (2 * (-1))) := by
  have h := (memLp_two_one_add_abs_rpow_powerWeightMeasure_iff (α := 0) (s := -1)).2 (by norm_num)
  simpa only [Real.rpow_zero] using h

/-- The constant function `1` packaged as an element of the negative-weight Hilbert space
`WeightedSobolevH ℝ (-1)`. -/
noncomputable def constOneWeightedSobolevHNegOne : WeightedSobolevH ℝ (-1) :=
  memLp_two_const_one_powerWeightMeasure_neg_two.toLp (fun _ : ℝ ↦ (1 : ℝ))

/-- Almost-everywhere evaluation of `constOneWeightedSobolevHNegOne` on `ℝ`. -/
theorem coeFn_constOneWeightedSobolevHNegOne :
    ∀ᵐ x : ℝ, constOneWeightedSobolevHNegOne x = 1 :=
  ae_eq_powerWeightMeasure_iff.1
    (MemLp.coeFn_toLp memLp_two_const_one_powerWeightMeasure_neg_two)

/-- Exact closed-form fiberwise integral of the canonical model kernel `modelPowerKernel ℝ 2`
against the constant function `1` at every `x : ℝ`:
`∫ y : ℝ, (1 + |x| + |y|) ^ (-2) * 1 = 2 / (1 + |x|)`. -/
theorem integral_modelPowerKernel_two_mul_one (x : ℝ) :
    ∫ y : ℝ, modelPowerKernel ℝ 2 x y * (1 : ℝ) = 2 / (1 + |x|) := by
  have hx0 : 0 < 1 + |x| := one_add_abs_pos x
  have h := integral_one_add_abs_add_abs_rpow (r := 2) one_lt_two x
  calc ∫ y : ℝ, modelPowerKernel ℝ 2 x y * (1 : ℝ)
      = ∫ y : ℝ, (1 + |x| + |y|) ^ (-2 : ℝ) := by simp
    _ = (2 / (2 - 1)) * (1 + |x|) ^ (1 - (2 : ℝ)) := h
    _ = 2 * (1 + |x|) ^ (-1 : ℝ) := by norm_num
    _ = 2 / (1 + |x|) := by rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- At `s₁ = -1`, `s₂ = -1 / 2`, and `κ = 2`, `hilbertPowerKernelCLM` for `modelPowerKernel ℝ 2`
maps the constant-one element `constOneWeightedSobolevHNegOne` almost everywhere to
`x ↦ 2 / (1 + |x|)`. -/
theorem coeFn_hilbertPowerKernelCLM_modelPowerKernel_two_constOne :
    ∀ᵐ x : ℝ,
      hilbertPowerKernelCLM (modelPowerKernel ℝ 2)
        (isPowerBoundedKernel_modelPowerKernel ℝ 2)
        (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : max (1 / 2 - (-1 : ℝ)) (1 + (-1 / 2) - (-1)) < 2)
        constOneWeightedSobolevHNegOne x = 2 / (1 + |x|) := by
  filter_upwards [coeFn_hilbertPowerKernelCLM
    (isPowerBoundedKernel_modelPowerKernel ℝ 2)
    (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : max (1 / 2 - (-1 : ℝ)) (1 + (-1 / 2) - (-1)) < 2)
    constOneWeightedSobolevHNegOne] with x hx
  rw [hx, ← integral_modelPowerKernel_two_mul_one x]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constOneWeightedSobolevHNegOne] with y hy
  rw [hy]

private theorem ne_zero_of_ae_eq_two_div_one_add_abs {s : ℝ} {g : WeightedSobolevH ℝ s}
    (hg : ∀ᵐ x : ℝ, g x = 2 / (1 + |x|)) : g ≠ 0 := by
  intro h0
  have hae0 : ∀ᵐ x : ℝ, (g : ℝ → ℝ) x = 0 :=
    ae_eq_powerWeightMeasure_iff.1 (h0 ▸ Lp.coeFn_zero ℝ 2 (powerWeightMeasure (2 * s)))
  have hae : ∀ᵐ x : ℝ, (2 : ℝ) / (1 + |x|) = 0 := by
    filter_upwards [hg, hae0] with x hx hx0
    exact hx.symm.trans hx0
  obtain ⟨x, hx⟩ := hae.exists
  exact (div_pos zero_lt_two (one_add_abs_pos x)).ne' hx

/-- Intended-domain non-vacuity for off-diagonal Hilbert spaces (`s₁ = -1, s₂ = -1 / 2, κ = 2`):
`hilbertPowerKernelCLM` for `modelPowerKernel ℝ 2` maps `constOneWeightedSobolevHNegOne`
(whose underlying function `1` is not in unweighted `L²(ℝ)`) to a strictly nonzero element of
`WeightedSobolevH ℝ (-1 / 2)`. -/
theorem hilbertPowerKernelCLM_modelPowerKernel_two_constOne_ne_zero :
    hilbertPowerKernelCLM (modelPowerKernel ℝ 2)
      (isPowerBoundedKernel_modelPowerKernel ℝ 2)
      (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : max (1 / 2 - (-1 : ℝ)) (1 + (-1 / 2) - (-1)) < 2)
      constOneWeightedSobolevHNegOne ≠ 0 :=
  ne_zero_of_ae_eq_two_div_one_add_abs coeFn_hilbertPowerKernelCLM_modelPowerKernel_two_constOne

/-- At `s = -1` and `κ = 2`, the diagonal operator `hilbertPowerKernelEndCLM` for
`modelPowerKernel ℝ 2` maps `constOneWeightedSobolevHNegOne` almost everywhere to
`x ↦ 2 / (1 + |x|)`. -/
theorem coeFn_hilbertPowerKernelEndCLM_modelPowerKernel_two_constOne :
    ∀ᵐ x : ℝ,
      hilbertPowerKernelEndCLM (modelPowerKernel ℝ 2)
        (isPowerBoundedKernel_modelPowerKernel ℝ 2)
        (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : max (1 / 2 - (-1 : ℝ)) 1 < 2)
        constOneWeightedSobolevHNegOne x = 2 / (1 + |x|) := by
  filter_upwards [coeFn_hilbertPowerKernelEndCLM
    (isPowerBoundedKernel_modelPowerKernel ℝ 2)
    (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : max (1 / 2 - (-1 : ℝ)) 1 < 2)
    constOneWeightedSobolevHNegOne] with x hx
  rw [hx, ← integral_modelPowerKernel_two_mul_one x]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constOneWeightedSobolevHNegOne] with y hy
  rw [hy]

/-- Intended-domain non-vacuity for the diagonal endomorphism (`s = -1, κ = 2`):
`hilbertPowerKernelEndCLM` for `modelPowerKernel ℝ 2` maps `constOneWeightedSobolevHNegOne` to a
strictly nonzero element of `WeightedSobolevH ℝ (-1)`. -/
theorem hilbertPowerKernelEndCLM_modelPowerKernel_two_constOne_ne_zero :
    hilbertPowerKernelEndCLM (modelPowerKernel ℝ 2)
      (isPowerBoundedKernel_modelPowerKernel ℝ 2)
      (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : max (1 / 2 - (-1 : ℝ)) 1 < 2)
      constOneWeightedSobolevHNegOne ≠ 0 :=
  ne_zero_of_ae_eq_two_div_one_add_abs coeFn_hilbertPowerKernelEndCLM_modelPowerKernel_two_constOne

/-- Sharpness of the negative-weight hypothesis `s₁ < 0`: for `s₁ = 2 > 0`, `s₂ = 0`, and `κ = 0`,
the kernel `K = modelPowerKernel ℝ 0` satisfies `IsPowerEquivKernel K 0` and the exponent inequality
`max (1 / 2 - s₁) (1 + s₂ - s₁) = -1 < 0 = κ` holds, and `f(y) = (1 + |y|) ^ (-3)` belongs to
`WeightedSobolevH ℝ 2` with `y ↦ K x y * f y` integrable and integrating to `1` at every `x : ℝ`,
yet `x ↦ ∫ y : ℝ, K x y * f y` does not belong to `WeightedSobolevH ℝ 0` (nor does any element of
`WeightedSobolevH ℝ 0` agree with it almost everywhere). -/
theorem not_memLp_hilbertPowerKernel_pos_weight_witness :
    let K : ℝ → ℝ → ℝ := modelPowerKernel ℝ 0
    let f : ℝ → ℝ := fun y ↦ (1 + |y|) ^ (-3 : ℝ)
    IsPowerEquivKernel K 0 ∧
      max (1 / 2 - (2 : ℝ)) (1 + (0 : ℝ) - 2) < 0 ∧
      MemLp f 2 (powerWeightMeasure (2 * 2)) ∧
      (∀ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume) ∧
      (∀ x : ℝ, ∫ y : ℝ, K x y * f y = 1) ∧
      ¬ MemLp (fun x : ℝ ↦ ∫ y : ℝ, K x y * f y) 2 (powerWeightMeasure (2 * 0)) ∧
      ¬ ∃ g : WeightedSobolevH ℝ 0, ∀ᵐ x : ℝ, g x = ∫ y : ℝ, K x y * f y := by
  intro K f
  have hf_mem : MemLp f 2 (powerWeightMeasure (2 * 2)) :=
    (memLp_two_one_add_abs_rpow_powerWeightMeasure_iff (α := -3) (s := 2)).2 (by norm_num)
  have hf_int : Integrable f volume :=
    integrable_one_add_abs_rpow_iff.2 (by norm_num : (-3 : ℝ) < -1)
  have hKf_eq : ∀ x : ℝ, (fun y : ℝ ↦ K x y * f y) = f := fun x ↦ funext fun y ↦ by
    simp [K, f]
  have hint : ∀ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume := fun x ↦ by
    rw [hKf_eq x]
    exact hf_int
  have hval : ∀ x : ℝ, ∫ y : ℝ, K x y * f y = 1 := fun x ↦ by
    rw [hKf_eq x]
    dsimp only [f]
    rw [integral_one_add_abs_rpow (by norm_num : (-3 : ℝ) < -1)]
    norm_num
  have hnot_mem : ¬ MemLp (fun x : ℝ ↦ ∫ y : ℝ, K x y * f y) 2 (powerWeightMeasure (2 * 0)) := by
    simp_rw [hval]
    intro h1
    have hrpow : MemLp (fun x : ℝ ↦ (1 + |x|) ^ (0 : ℝ)) 2 (powerWeightMeasure (2 * 0)) := by
      simpa only [Real.rpow_zero] using h1
    have hlt := (memLp_two_one_add_abs_rpow_powerWeightMeasure_iff (α := 0) (s := 0)).1 hrpow
    norm_num at hlt
  refine ⟨isPowerEquivKernel_modelPowerKernel ℝ 0, by norm_num, hf_mem, hint, hval, hnot_mem, ?_⟩
  rintro ⟨g, hg⟩
  refine hnot_mem ((Lp.memLp g).ae_eq ?_)
  exact ae_eq_powerWeightMeasure_iff.2 hg

end Papers.arxiv_2305_08214
