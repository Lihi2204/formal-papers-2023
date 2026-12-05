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
# Mapping Properties in the First Weighted Space $H^{s,p}(\mathbb{R})$

This module formalizes Section 3.1 ("First variant") of Victor Polunin, Vladimir Vasilyev, and
Nelly Erygina, *Mapping properties of certain integral operators* (`arXiv:2305.08214v1`).

For $1 < p < \infty$, the first weighted Banach space
`Papers.arxiv_2305_08214.WeightedSobolevFirst 𝕜 s p` ($H^{s,p}(\mathbb{R})$) carries the norm
$$\|f\|_{s,p} = \left(\int_{\mathbb{R}} |f(x)|^p (1 + |x|)^{p s}\,dx\right)^{1/p}.$$
Conjugating by the weight-transfer linear isometries
`Papers.arxiv_2305_08214.powerWeightLpIsometry` identifies the integral operator
$$(K f)(x) = \int_{-\infty}^{+\infty} K(x, y) f(y)\,dy$$
from $H^{s_1, p_1}(\mathbb{R})$ to $H^{s_2, p_2}(\mathbb{R})$ with the unweighted off-diagonal
Hille–Tamarkin operator of kernel $(1 + |x|)^{s_2} K(x, y) (1 + |y|)^{-s_1}$ from
$L^{p_1}(\mathbb{R})$ to $L^{p_2}(\mathbb{R})$. When $1 < p_1, p_2 < \infty$,
$1 / p_1 + 1 / q_1 = 1$, $s_1 < 0$, and
$$\varkappa > \max\!\left\{\frac{1}{q_1} - s_1,\;
  \frac{1}{p_2} + \frac{1}{q_1} + s_2 - s_1\right\},$$
every power-bounded kernel $K$ defines a bounded linear operator
$H^{s_1, p_1}(\mathbb{R}) \to H^{s_2, p_2}(\mathbb{R})$. Setting
$(s_1, p_1) = (s_2, p_2) = (s, p)$ yields the diagonal endomorphism bound for
$\varkappa > \max\{1 / q - s, 1\}$. We also construct explicit off-diagonal ($p_2 = 2 < 4 = p_1$)
and diagonal ($p = 4$) non-vacuity witnesses on the constant function
$f \equiv 1 \in H^{-1, 4}(\mathbb{R}) \setminus L^4(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2305_08214.ae_integrable_firstPowerKernel_mul`,
  `Papers.arxiv_2305_08214.integrable_firstPowerKernel_mul_of_le`: almost-everywhere and
  pointwise fiberwise Lebesgue integrability of `y ↦ K x y * f y` for
  `f : WeightedSobolevFirst 𝕜 s₁ p₁`.
* `Papers.arxiv_2305_08214.firstPowerKernelCLM`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelCLM`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLM_eq_iff`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLMOfEquiv`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLMOfEquiv_eq`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelCLMOfEquiv`: continuous linear integral operator
  `WeightedSobolevFirst 𝕜 s₁ p₁ →L[𝕜] WeightedSobolevFirst 𝕜 s₂ p₂` and its almost-everywhere
  Bochner integral characterization.
* `Papers.arxiv_2305_08214.exists_firstPowerKernel_integral_rpow_le`: function-level weighted
  integral norm inequality
  $\int_{\mathbb{R}} (1 + |x|)^{p_2 s_2} |(Kf)(x)|^{p_2}\,dx \le M \|f\|_{s_1, p_1}^{p_2}$.
* `Papers.arxiv_2305_08214.firstPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLM_eq_iff`,
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLMOfEquiv`,
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLMOfEquiv_eq`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelEndCLMOfEquiv`: diagonal continuous linear
  endomorphism `WeightedSobolevFirst 𝕜 s p →L[𝕜] WeightedSobolevFirst 𝕜 s p`.
* `Papers.arxiv_2305_08214.not_memLp_const_one_four_firstVariant`,
  `Papers.arxiv_2305_08214.memLp_const_one_weightedSobolevFirst_four`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelCLM_modelThree_const_one`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLM_modelThree_const_one_ne_zero`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLM_modelThree_four_two_ne_zero`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelEndCLM_modelThree_const_one`,
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLM_modelThree_const_one_ne_zero`,
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLM_modelThree_four_ne_zero`: concrete off-diagonal
  (`p₁ = 4, p₂ = 2, s₁ = -1, s₂ = -1 / 2, κ = 3`) and diagonal (`p = 4, s = -1, κ = 3`)
  non-vacuity witnesses on `f ≡ 1`.

## Source correspondence

* `arXiv:2305.08214v1`, Section 3.1, Theorem 2 (off-diagonal boundedness
  $K : H^{s_1, p_1}(\mathbb{R}) \to H^{s_2, p_2}(\mathbb{R})$ and weighted integral estimate):
  `Papers.arxiv_2305_08214.ae_integrable_firstPowerKernel_mul`,
  `Papers.arxiv_2305_08214.integrable_firstPowerKernel_mul_of_le`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLM`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelCLM`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLM_eq_iff`,
  `Papers.arxiv_2305_08214.firstPowerKernelCLMOfEquiv`,
  `Papers.arxiv_2305_08214.exists_firstPowerKernel_integral_rpow_le`.
* `arXiv:2305.08214v1`, Section 3.1, Corollary 2 (diagonal boundedness
  $K : H^{s, p}(\mathbb{R}) \to H^{s, p}(\mathbb{R})$):
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.coeFn_firstPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLM_eq_iff`,
  `Papers.arxiv_2305_08214.firstPowerKernelEndCLMOfEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08214

open MeasureTheory
open scoped ENNReal

/-! ### Private weight-conjugation helpers -/

section PrivateHelpers

private theorem coeFn_powerWeightLpIsometry_first {𝕜 : Type*} [RCLike 𝕜] {s p : ℝ} [Fact (1 ≤ p)]
    (f : WeightedSobolevFirst 𝕜 s p) :
    ∀ᵐ y : ℝ, powerWeightLpIsometry 𝕜 p (p * s) f y = ((1 + |y|) ^ s : ℝ) • f y := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  filter_upwards [coeFn_powerWeightLpIsometry f] with y hy
  rw [hy, mul_div_cancel_left₀ s hp0]

private theorem coeFn_powerWeightLpIsometry_first_symm {𝕜 : Type*} [RCLike 𝕜] {s p : ℝ}
    [Fact (1 ≤ p)] (g : Lp 𝕜 (ENNReal.ofReal p) (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, (powerWeightLpIsometry 𝕜 p (p * s)).symm g x = ((1 + |x|) ^ (-s) : ℝ) • g x := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  filter_upwards [coeFn_powerWeightLpIsometry_symm g] with x hx
  rw [hx, neg_mul_eq_mul_neg, mul_div_cancel_left₀ (-s) hp0]

private theorem weighted_kernel_mul_smul_eq {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜) (s₁ s₂ x y : ℝ)
    (v : 𝕜) :
    (((1 + |x|) ^ s₂ : ℝ) • K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)) *
        (((1 + |y|) ^ s₁ : ℝ) • v) =
      ((1 + |x|) ^ s₂ : ℝ) • (K x y * v) := by
  have hy0 : 0 < 1 + |y| := one_add_abs_pos y
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  calc ((((1 + |x|) ^ s₂ : ℝ) : 𝕜) * K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)) *
          ((((1 + |y|) ^ s₁ : ℝ) : 𝕜) * v)
      = (((1 + |x|) ^ s₂ : ℝ) : 𝕜) * (K x y * v) *
          ((((1 + |y|) ^ (-s₁) : ℝ) : 𝕜) * (((1 + |y|) ^ s₁ : ℝ) : 𝕜)) := by ring
    _ = (((1 + |x|) ^ s₂ : ℝ) : 𝕜) * (K x y * v) *
          (((1 + |y|) ^ (-s₁) * (1 + |y|) ^ s₁ : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_mul]
    _ = (((1 + |x|) ^ s₂ : ℝ) : 𝕜) * (K x y * v) := by
        rw [← Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero, RCLike.ofReal_one, mul_one]

private theorem neg_rpow_smul_rpow_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (s x : ℝ)
    (v : E) :
    ((1 + |x|) ^ (-s) : ℝ) • (((1 + |x|) ^ s : ℝ) • v) = v := by
  rw [smul_smul, ← Real.rpow_add (one_add_abs_pos x), neg_add_cancel, Real.rpow_zero, one_smul]

private theorem isMixedHilleTamarkinKernel_weighted_first {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ ≤ 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ) :
    IsMixedHilleTamarkinKernel volume volume p₁ q₁ p₂
      (fun x y : ℝ ↦ ((1 + |x|) ^ s₂ : ℝ) • K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)) := by
  rcases hK.exists_ae_norm_le with ⟨C, hC, hKb⟩
  exact isMixedHilleTamarkinKernel_mul_weighted_power_of_bound
    (holderConjugate_of_one_lt_and_inv_add hp₁ hq₁) hp₂ hs₁
    ((le_max_left _ _).trans_lt hκ) ((le_max_right _ _).trans_lt hκ)
    hK.aestronglyMeasurable hC hKb

private noncomputable def firstPowerKernelCLMOfNonpos {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ ≤ 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ) :
    WeightedSobolevFirst 𝕜 s₁ p₁ →L[𝕜] WeightedSobolevFirst 𝕜 s₂ p₂ :=
  ((powerWeightLpIsometry 𝕜 p₂ (p₂ * s₂)).symm.toLinearIsometry.toContinuousLinearMap.comp
    (mixedHilleTamarkinCLM
      (fun x y : ℝ ↦ ((1 + |x|) ^ s₂ : ℝ) • K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜))
      (isMixedHilleTamarkinKernel_weighted_first (Fact.out : 1 < p₁) (Fact.out : 1 < p₂).le
        hq₁ hK hs₁ hκ))).comp
    (powerWeightLpIsometry 𝕜 p₁ (p₁ * s₁)).toLinearIsometry.toContinuousLinearMap

private theorem coeFn_firstPowerKernelCLMOfNonpos {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ ≤ 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ)
    (f : WeightedSobolevFirst 𝕜 s₁ p₁) :
    ∀ᵐ x : ℝ, firstPowerKernelCLMOfNonpos K hq₁ hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y := by
  let hKmht := isMixedHilleTamarkinKernel_weighted_first (Fact.out : 1 < p₁)
    (Fact.out : 1 < p₂).le hq₁ hK hs₁ hκ
  let u := powerWeightLpIsometry 𝕜 p₁ (p₁ * s₁) f
  have hu : ∀ᵐ y : ℝ, u y = ((1 + |y|) ^ s₁ : ℝ) • f y := coeFn_powerWeightLpIsometry_first f
  let v := mixedHilleTamarkinCLM
    (fun x y : ℝ ↦ ((1 + |x|) ^ s₂ : ℝ) • K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)) hKmht u
  filter_upwards [coeFn_powerWeightLpIsometry_first_symm (s := s₂) v,
    coeFn_mixedHilleTamarkinCLM hKmht u] with x hx_symm hx_int
  change (powerWeightLpIsometry 𝕜 p₂ (p₂ * s₂)).symm v x = ∫ y : ℝ, K x y * f y
  rw [hx_symm, hx_int]
  have hint_eq :
      (∫ y : ℝ, (((1 + |x|) ^ s₂ : ℝ) • K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)) * u y) =
        ((1 + |x|) ^ s₂ : ℝ) • ∫ y : ℝ, K x y * f y := by
    calc (∫ y : ℝ, (((1 + |x|) ^ s₂ : ℝ) • K x y * (((1 + |y|) ^ (-s₁) : ℝ) : 𝕜)) * u y)
        = ∫ y : ℝ, ((1 + |x|) ^ s₂ : ℝ) • (K x y * f y) := by
            refine integral_congr_ae (hu.mono fun y hy ↦ ?_)
            dsimp only
            rw [hy, weighted_kernel_mul_smul_eq]
      _ = ((1 + |x|) ^ s₂ : ℝ) • ∫ y : ℝ, K x y * f y := integral_smul _ _
  rw [hint_eq, neg_rpow_smul_rpow_smul]

end PrivateHelpers

/-! ### Off-diagonal boundedness on `WeightedSobolevFirst` -/

/-- Almost-everywhere fiberwise Lebesgue integrability of `y ↦ K x y * f y` for a power-bounded
kernel `K` and `f ∈ WeightedSobolevFirst 𝕜 s₁ p₁` when `1 < p₁, p₂ < ∞`, `1 / p₁ + 1 / q₁ = 1`,
`s₁ < 0`, and `max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ`. -/
theorem ae_integrable_firstPowerKernel_mul {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ)
    (f : WeightedSobolevFirst 𝕜 s₁ p₁) :
    ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume := by
  let hKmht := isMixedHilleTamarkinKernel_weighted_first (Fact.out : 1 < p₁)
    (Fact.out : 1 < p₂).le hq₁ hK hs₁.le hκ
  let u := powerWeightLpIsometry 𝕜 p₁ (p₁ * s₁) f
  have hu : ∀ᵐ y : ℝ, u y = ((1 + |y|) ^ s₁ : ℝ) • f y := coeFn_powerWeightLpIsometry_first f
  filter_upwards [ae_integrable_mixedHilleTamarkin_mul hKmht (Lp.memLp u)] with x hint
  have hsmul : Integrable (fun y : ℝ ↦ ((1 + |x|) ^ s₂ : ℝ) • (K x y * f y)) volume := by
    refine hint.congr (hu.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, weighted_kernel_mul_smul_eq]
  exact (hsmul.smul ((1 + |x|) ^ (-s₂) : ℝ)).congr
    (Filter.Eventually.of_forall fun y ↦ neg_rpow_smul_rpow_smul s₂ x (K x y * f y))

/-- Everywhere fiberwise Lebesgue integrability of `y ↦ K x y * f y` at a given point `x : ℝ` when
`1 < p₁ < ∞`, `1 / p₁ + 1 / q₁ = 1`, `1 / q₁ - s₁ < κ`, `K x` is Borel measurable with
`‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)` for all `y : ℝ`, and `f ∈ WeightedSobolevFirst 𝕜 s₁ p₁`. -/
theorem integrable_firstPowerKernel_mul_of_le {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ κ p₁ q₁ C : ℝ} [Fact (1 < p₁)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hinner : 1 / q₁ - s₁ < κ) (f : WeightedSobolevFirst 𝕜 s₁ p₁) (x : ℝ)
    (hKx : Measurable (K x))
    (hKx_bound : ∀ y : ℝ, ‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)) :
    Integrable (fun y : ℝ ↦ K x y * f y) volume := by
  have hg : MemLp (fun y : ℝ ↦ ((1 + |y|) ^ s₁ : ℝ) • (f : ℝ → 𝕜) y) (ENNReal.ofReal p₁) volume :=
    (Lp.memLp (powerWeightLpIsometry 𝕜 p₁ (p₁ * s₁) f)).ae_eq
      (coeFn_powerWeightLpIsometry_first f)
  exact integrable_power_kernel_mul_of_le
    (holderConjugate_of_one_lt_and_inv_add (Fact.out : 1 < p₁) hq₁) hinner x hKx hKx_bound hg

/-- Continuous linear integral operator `WeightedSobolevFirst 𝕜 s₁ p₁ →L[𝕜]
WeightedSobolevFirst 𝕜 s₂ p₂` ($H^{s_1,p_1}(\mathbb{R}) \to H^{s_2,p_2}(\mathbb{R})$) induced by a
power-bounded kernel `K` when `1 < p₁, p₂ < ∞`, `1 / p₁ + 1 / q₁ = 1`, `s₁ < 0`, and
`max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ`. -/
noncomputable def firstPowerKernelCLM {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ) :
    WeightedSobolevFirst 𝕜 s₁ p₁ →L[𝕜] WeightedSobolevFirst 𝕜 s₂ p₂ :=
  firstPowerKernelCLMOfNonpos K hq₁ hK hs₁.le hκ

/-- `firstPowerKernelCLM` acts almost everywhere on `ℝ` as the Bochner integral
`x ↦ ∫ y : ℝ, K x y * f y`. -/
theorem coeFn_firstPowerKernelCLM {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ)
    (f : WeightedSobolevFirst 𝕜 s₁ p₁) :
    ∀ᵐ x : ℝ, firstPowerKernelCLM K hq₁ hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_firstPowerKernelCLMOfNonpos hq₁ hK hs₁.le hκ f

/-- Almost-everywhere equality characterization of `firstPowerKernelCLM K hq₁ hK hs₁ hκ f = g`. -/
theorem firstPowerKernelCLM_eq_iff {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ)
    {f : WeightedSobolevFirst 𝕜 s₁ p₁} {g : WeightedSobolevFirst 𝕜 s₂ p₂} :
    firstPowerKernelCLM K hq₁ hK hs₁ hκ f = g ↔
      ∀ᵐ x : ℝ, (∫ y : ℝ, K x y * f y) = g x :=
  ⟨fun h ↦ h ▸ (coeFn_firstPowerKernelCLM hq₁ hK hs₁ hκ f).mono fun _ hx ↦ hx.symm,
    fun h ↦ Lp.ext <| ae_eq_powerWeightMeasure_iff.2 <| by
      filter_upwards [coeFn_firstPowerKernelCLM hq₁ hK hs₁ hκ f, h] with _ hx₁ hx₂
      exact hx₁.trans hx₂⟩

/-- Specialization of `firstPowerKernelCLM` to kernels satisfying the two-sided power equivalence
`IsPowerEquivKernel K κ` ($|K(x, y)| \sim (1 + |x| + |y|)^{-\varkappa}$). -/
noncomputable def firstPowerKernelCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ) :
    WeightedSobolevFirst 𝕜 s₁ p₁ →L[𝕜] WeightedSobolevFirst 𝕜 s₂ p₂ :=
  firstPowerKernelCLM K hq₁ hK.isPowerBoundedKernel hs₁ hκ

@[simp, grind =]
theorem firstPowerKernelCLMOfEquiv_eq {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ) :
    firstPowerKernelCLMOfEquiv K hq₁ hK hs₁ hκ =
      firstPowerKernelCLM K hq₁ hK.isPowerBoundedKernel hs₁ hκ := by
  rfl

/-- `firstPowerKernelCLMOfEquiv` acts almost everywhere on `ℝ` as `x ↦ ∫ y : ℝ, K x y * f y`. -/
theorem coeFn_firstPowerKernelCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)] (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ)
    (f : WeightedSobolevFirst 𝕜 s₁ p₁) :
    ∀ᵐ x : ℝ, firstPowerKernelCLMOfEquiv K hq₁ hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_firstPowerKernelCLM hq₁ hK.isPowerBoundedKernel hs₁ hκ f

/-- Function-level weighted integral norm inequality: under `1 < p₁, p₂ < ∞`,
`1 / p₁ + 1 / q₁ = 1`, `IsPowerBoundedKernel K κ`, `s₁ < 0`, and
`max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ`, there exists a constant `M ≥ 0` independent of
`f` such that for every `f ∈ L^{p₁}((1 + |y|)^{p₁ s₁} dy)`, the inner fiber `y ↦ K x y * f y` is
Lebesgue integrable for almost every `x : ℝ`, and the weighted output density
`x ↦ (1 + |x|)^{p₂ s₂} ‖∫ y, K x y * f y‖^{p₂}` is Lebesgue integrable and bounded in integral by
`M * (∫ y, ‖f y‖^{p₁} * (1 + |y|)^{p₁ s₁})^{p₂ / p₁}`. -/
theorem exists_firstPowerKernel_integral_rpow_le {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - s₁) (1 / p₂ + 1 / q₁ + s₂ - s₁) < κ) :
    ∃ M ≥ (0 : ℝ), ∀ f : ℝ → 𝕜,
      MemLp f (ENNReal.ofReal p₁) (powerWeightMeasure (p₁ * s₁)) →
        (∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume) ∧
          Integrable (fun x : ℝ ↦ (1 + |x|) ^ (p₂ * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂) volume ∧
          ∫ x : ℝ, (1 + |x|) ^ (p₂ * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂ ≤
            M * (∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (p₁ * s₁)) ^ (p₂ / p₁) := by
  have : Fact (1 < p₁) := ⟨hp₁⟩
  have : Fact (1 < p₂) := ⟨hp₂⟩
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂
  let T := firstPowerKernelCLM K hq₁ hK hs₁ hκ
  refine ⟨‖T‖ ^ p₂, Real.rpow_nonneg (norm_nonneg T) p₂, fun f hf ↦ ?_⟩
  let F : WeightedSobolevFirst 𝕜 s₁ p₁ := hf.toLp f
  have hF : ∀ᵐ y : ℝ, F y = f y := ae_eq_powerWeightMeasure_iff.1 (MemLp.coeFn_toLp hf)
  have hae_inner : ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume := by
    filter_upwards [ae_integrable_firstPowerKernel_mul hq₁ hK hs₁ hκ F] with x hx
    exact hx.congr (hF.mono fun y hy ↦ by dsimp only; rw [hy])
  have hTF : ∀ᵐ x : ℝ, T F x = ∫ y : ℝ, K x y * f y := by
    filter_upwards [coeFn_firstPowerKernelCLM hq₁ hK hs₁ hκ F] with x hx
    exact hx.trans (integral_congr_ae (hF.mono fun y hy ↦ by dsimp only; rw [hy]))
  have hTF_int : Integrable (fun x : ℝ ↦ ‖T F x‖ ^ p₂ * (1 + |x|) ^ (p₂ * s₂)) volume :=
    ((memLp_powerWeightMeasure_iff hp₂0).1 (Lp.memLp (T F))).2
  have hae_integrand :
      (fun x : ℝ ↦ ‖T F x‖ ^ p₂ * (1 + |x|) ^ (p₂ * s₂)) =ᵐ[volume]
        fun x : ℝ ↦ (1 + |x|) ^ (p₂ * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂ :=
    hTF.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm]
  refine ⟨hae_inner, hTF_int.congr hae_integrand, ?_⟩
  have hlhs :
      ∫ x : ℝ, (1 + |x|) ^ (p₂ * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂ = ‖T F‖ ^ p₂ :=
    (integral_congr_ae hae_integrand.symm).trans (norm_rpow_weightedSobolevFirst_eq (T F)).symm
  have hF_norm_eq :
      ‖F‖ = (∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (p₁ * s₁)) ^ (1 / p₁) := by
    rw [norm_weightedSobolevFirst_eq F]
    congr 1
    exact integral_congr_ae (hF.mono fun y hy ↦ by dsimp only; rw [hy])
  have hI_nonneg : 0 ≤ ∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (p₁ * s₁) :=
    integral_nonneg fun y ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p₁) (one_add_abs_rpow_nonneg (p₁ * s₁) y)
  calc ∫ x : ℝ, (1 + |x|) ^ (p₂ * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂
      = ‖T F‖ ^ p₂ := hlhs
    _ ≤ (‖T‖ * ‖F‖) ^ p₂ :=
        Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm F) hp₂0.le
    _ = ‖T‖ ^ p₂ * ‖F‖ ^ p₂ :=
        Real.mul_rpow (norm_nonneg T) (norm_nonneg F)
    _ = ‖T‖ ^ p₂ * (∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (p₁ * s₁)) ^ (p₂ / p₁) := by
        rw [hF_norm_eq, ← Real.rpow_mul hI_nonneg, one_div_mul_eq_div]

/-! ### Diagonal endomorphism on `WeightedSobolevFirst` -/

/-- Continuous linear endomorphism `WeightedSobolevFirst 𝕜 s p →L[𝕜] WeightedSobolevFirst 𝕜 s p`
($H^{s,p}(\mathbb{R}) \to H^{s,p}(\mathbb{R})$) induced by a power-bounded kernel `K` when
`1 < p < ∞`, `1 / p + 1 / q = 1`, `s < 0`, and `max (1 / q - s) 1 < κ`. -/
noncomputable def firstPowerKernelEndCLM {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerBoundedKernel K κ) (hs : s < 0) (hκ : max (1 / q - s) 1 < κ) :
    WeightedSobolevFirst 𝕜 s p →L[𝕜] WeightedSobolevFirst 𝕜 s p :=
  firstPowerKernelCLM K hq hK hs (by rwa [add_sub_cancel_right, hq])

/-- `firstPowerKernelEndCLM` acts almost everywhere on `ℝ` as `x ↦ ∫ y : ℝ, K x y * f y`. -/
theorem coeFn_firstPowerKernelEndCLM {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerBoundedKernel K κ) (hs : s < 0) (hκ : max (1 / q - s) 1 < κ)
    (f : WeightedSobolevFirst 𝕜 s p) :
    ∀ᵐ x : ℝ, firstPowerKernelEndCLM K hq hK hs hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_firstPowerKernelCLM hq hK hs _ f

/-- Almost-everywhere equality characterization of `firstPowerKernelEndCLM K hq hK hs hκ f = g`. -/
theorem firstPowerKernelEndCLM_eq_iff {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerBoundedKernel K κ) (hs : s < 0) (hκ : max (1 / q - s) 1 < κ)
    {f g : WeightedSobolevFirst 𝕜 s p} :
    firstPowerKernelEndCLM K hq hK hs hκ f = g ↔
      ∀ᵐ x : ℝ, (∫ y : ℝ, K x y * f y) = g x :=
  firstPowerKernelCLM_eq_iff hq hK hs _

/-- Specialization of `firstPowerKernelEndCLM` to kernels satisfying `IsPowerEquivKernel K κ`
($|K(x, y)| \sim (1 + |x| + |y|)^{-\varkappa}$). -/
noncomputable def firstPowerKernelEndCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerEquivKernel K κ) (hs : s < 0) (hκ : max (1 / q - s) 1 < κ) :
    WeightedSobolevFirst 𝕜 s p →L[𝕜] WeightedSobolevFirst 𝕜 s p :=
  firstPowerKernelEndCLM K hq hK.isPowerBoundedKernel hs hκ

@[simp, grind =]
theorem firstPowerKernelEndCLMOfEquiv_eq {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerEquivKernel K κ) (hs : s < 0) (hκ : max (1 / q - s) 1 < κ) :
    firstPowerKernelEndCLMOfEquiv K hq hK hs hκ =
      firstPowerKernelEndCLM K hq hK.isPowerBoundedKernel hs hκ := by
  rfl

/-- `firstPowerKernelEndCLMOfEquiv` acts almost everywhere on `ℝ` as
`x ↦ ∫ y : ℝ, K x y * f y`. -/
theorem coeFn_firstPowerKernelEndCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerEquivKernel K κ) (hs : s < 0) (hκ : max (1 / q - s) 1 < κ)
    (f : WeightedSobolevFirst 𝕜 s p) :
    ∀ᵐ x : ℝ, firstPowerKernelEndCLMOfEquiv K hq hK hs hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_firstPowerKernelEndCLM hq hK.isPowerBoundedKernel hs hκ f

/-! ### Off-diagonal and diagonal non-vacuity witnesses (`p₁ = 4, p₂ = 2` and `p = 4`) -/

/-- The nonzero constant function `fun _ : ℝ ↦ (1 : ℝ)` does not belong to unweighted `L^4(ℝ)`. -/
theorem not_memLp_const_one_four_firstVariant :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 4) volume := by
  intro hmem
  have hint : Integrable (fun x : ℝ ↦ ‖(1 : ℝ)‖ ^ (4 : ℝ)) volume :=
    hmem.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      |> fun h ↦ by simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)] using h
  have h1 : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (0 : ℝ)) volume :=
    hint.congr (Filter.Eventually.of_forall fun x ↦ by norm_num)
  have hlt : (0 : ℝ) < -1 := integrable_one_add_abs_rpow_iff.1 h1
  linarith

/-- The constant function `fun _ : ℝ ↦ (1 : ℝ)` belongs to the negatively weighted space
`WeightedSobolevFirst ℝ (-1) 4` (`L^4(powerWeightMeasure (4 * (-1)))`). -/
theorem memLp_const_one_weightedSobolevFirst_four :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 4) (powerWeightMeasure (4 * (-1))) := by
  rw [memLp_powerWeightMeasure_iff (by norm_num : (0 : ℝ) < 4)]
  refine ⟨aestronglyMeasurable_const, ?_⟩
  have hint : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-4 : ℝ)) volume :=
    integrable_one_add_abs_rpow_iff.2 (by norm_num)
  exact hint.congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    norm_num)

private theorem integral_modelPowerKernel_three_mul_const_one (x : ℝ)
    {f : ℝ → ℝ} (hf : ∀ᵐ y : ℝ, f y = 1) :
    (∫ y : ℝ, modelPowerKernel ℝ 3 x y * f y) = (1 + |x|) ^ (-2 : ℝ) := by
  calc (∫ y : ℝ, modelPowerKernel ℝ 3 x y * f y)
      = ∫ y : ℝ, (1 + |x| + |y|) ^ (-3 : ℝ) := by
          refine integral_congr_ae (hf.mono fun y hy ↦ ?_)
          simp [hy]
    _ = (2 / ((3 : ℝ) - 1)) * (1 + |x|) ^ (1 - (3 : ℝ)) :=
          integral_one_add_abs_add_abs_rpow (by norm_num : (1 : ℝ) < 3) x
    _ = (1 + |x|) ^ (-2 : ℝ) := by norm_num

private theorem ne_zero_of_coeFn_eq_inv_sq {s p : ℝ}
    {g : WeightedSobolevFirst ℝ s p} (hg : ∀ᵐ x : ℝ, g x = (1 + |x|) ^ (-2 : ℝ)) :
    g ≠ 0 := by
  intro h0
  have hzero : ∀ᵐ x : ℝ, (0 : WeightedSobolevFirst ℝ s p) x = 0 :=
    ae_eq_powerWeightMeasure_iff.1 (Lp.coeFn_zero ℝ (ENNReal.ofReal p) (powerWeightMeasure (p * s)))
  have hae : ∀ᵐ x : ℝ, (1 + |x|) ^ (-2 : ℝ) = 0 := by
    filter_upwards [hg, hzero] with x hx hx0
    rw [← hx, h0, hx0]
  obtain ⟨x, hx⟩ := hae.exists
  exact (one_add_abs_rpow_pos (-2) x).ne' hx

/-- Off-diagonal evaluation (`p₁ = 4, q₁ = 4 / 3, p₂ = 2 < p₁, s₁ = -1, s₂ = -1 / 2, κ = 3`):
`firstPowerKernelCLM` with kernel `modelPowerKernel ℝ 3` maps the constant function
`1 ∈ H^{-1,4}(ℝ) \ L^4(ℝ)` almost everywhere to `x ↦ (1 + |x|) ^ (-2) ∈ H^{-1/2,2}(ℝ)`. -/
theorem coeFn_firstPowerKernelCLM_modelThree_const_one :
    ∀ᵐ x : ℝ,
      firstPowerKernelCLM (modelPowerKernel ℝ 3) (s₁ := -1) (s₂ := -1 / 2)
        (p₁ := 4) (p₂ := 2) (q₁ := 4 / 3) (by norm_num)
        (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num) (by norm_num)
        (memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ))) x =
        (1 + |x|) ^ (-2 : ℝ) := by
  have hf : ∀ᵐ y : ℝ,
      memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ)) y = 1 :=
    ae_eq_powerWeightMeasure_iff.1
      (MemLp.coeFn_toLp memLp_const_one_weightedSobolevFirst_four)
  filter_upwards [coeFn_firstPowerKernelCLM (K := modelPowerKernel ℝ 3) (s₁ := -1) (s₂ := -1 / 2)
    (p₁ := 4) (p₂ := 2) (q₁ := 4 / 3) (by norm_num)
    (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num) (by norm_num)
    (memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ)))] with x hx
  exact hx.trans (integral_modelPowerKernel_three_mul_const_one x hf)

/-- Off-diagonal non-vacuity witness (`p₂ = 2 < 4 = p₁`): the image of the constant function
`1 ∈ WeightedSobolevFirst ℝ (-1) 4` under `firstPowerKernelCLM (modelPowerKernel ℝ 3)` in
`WeightedSobolevFirst ℝ (-1 / 2) 2` is strictly nonzero. -/
theorem firstPowerKernelCLM_modelThree_const_one_ne_zero :
    firstPowerKernelCLM (modelPowerKernel ℝ 3) (s₁ := -1) (s₂ := -1 / 2)
      (p₁ := 4) (p₂ := 2) (q₁ := 4 / 3) (by norm_num)
      (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num) (by norm_num)
      (memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ))) ≠ 0 :=
  ne_zero_of_coeFn_eq_inv_sq coeFn_firstPowerKernelCLM_modelThree_const_one

/-- The off-diagonal operator `firstPowerKernelCLM (modelPowerKernel ℝ 3)` from
`WeightedSobolevFirst ℝ (-1) 4` to `WeightedSobolevFirst ℝ (-1 / 2) 2` is nonzero. -/
theorem firstPowerKernelCLM_modelThree_four_two_ne_zero :
    firstPowerKernelCLM (modelPowerKernel ℝ 3) (s₁ := -1) (s₂ := -1 / 2)
      (p₁ := 4) (p₂ := 2) (q₁ := 4 / 3) (by norm_num)
      (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num) (by norm_num) ≠ 0 := by
  intro h0
  exact firstPowerKernelCLM_modelThree_const_one_ne_zero (by rw [h0]; rfl)

/-- Diagonal evaluation (`p = 4, q = 4 / 3, s = -1, κ = 3`): `firstPowerKernelEndCLM` with kernel
`modelPowerKernel ℝ 3` maps the constant function `1 ∈ H^{-1,4}(ℝ) \ L^4(ℝ)` almost everywhere to
`x ↦ (1 + |x|) ^ (-2) ∈ H^{-1,4}(ℝ)`. -/
theorem coeFn_firstPowerKernelEndCLM_modelThree_const_one :
    ∀ᵐ x : ℝ,
      firstPowerKernelEndCLM (modelPowerKernel ℝ 3) (s := -1) (p := 4) (q := 4 / 3)
        (by norm_num) (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num) (by norm_num)
        (memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ))) x =
        (1 + |x|) ^ (-2 : ℝ) := by
  have hf : ∀ᵐ y : ℝ,
      memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ)) y = 1 :=
    ae_eq_powerWeightMeasure_iff.1
      (MemLp.coeFn_toLp memLp_const_one_weightedSobolevFirst_four)
  filter_upwards [coeFn_firstPowerKernelEndCLM (K := modelPowerKernel ℝ 3) (s := -1) (p := 4)
    (q := 4 / 3) (by norm_num) (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num)
    (by norm_num) (memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ)))] with x hx
  exact hx.trans (integral_modelPowerKernel_three_mul_const_one x hf)

/-- Diagonal non-vacuity witness (`p = 4, q = 4 / 3, s = -1, κ = 3`): the image of the constant
function `1 ∈ WeightedSobolevFirst ℝ (-1) 4` under `firstPowerKernelEndCLM (modelPowerKernel ℝ 3)`
is strictly nonzero. -/
theorem firstPowerKernelEndCLM_modelThree_const_one_ne_zero :
    firstPowerKernelEndCLM (modelPowerKernel ℝ 3) (s := -1) (p := 4) (q := 4 / 3)
      (by norm_num) (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num) (by norm_num)
      (memLp_const_one_weightedSobolevFirst_four.toLp (fun _ : ℝ ↦ (1 : ℝ))) ≠ 0 :=
  ne_zero_of_coeFn_eq_inv_sq coeFn_firstPowerKernelEndCLM_modelThree_const_one

/-- The diagonal endomorphism `firstPowerKernelEndCLM (modelPowerKernel ℝ 3)` on
`WeightedSobolevFirst ℝ (-1) 4` is nonzero. -/
theorem firstPowerKernelEndCLM_modelThree_four_ne_zero :
    firstPowerKernelEndCLM (modelPowerKernel ℝ 3) (s := -1) (p := 4) (q := 4 / 3)
      (by norm_num) (isPowerBoundedKernel_modelPowerKernel ℝ 3) (by norm_num) (by norm_num) ≠
      0 := by
  intro h0
  exact firstPowerKernelEndCLM_modelThree_const_one_ne_zero (by rw [h0]; rfl)

end Papers.arxiv_2305_08214
