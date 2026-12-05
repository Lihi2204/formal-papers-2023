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
# Boundedness of Power-Kernel Integral Operators on Second-Variant Weighted Banach Spaces

This module formalizes Section 3.2 of Victor Polunin, Vladimir Vasilyev, and Nelly Erygina,
*Mapping properties of certain integral operators* (`arXiv:2305.08214v1`).

For `1 < p < ∞` and `s : ℝ`, the second Banach-space generalization
`Papers.arxiv_2305_08214.WeightedSobolevSecond 𝕜 p s` models the space $H^{p,s}(\mathbb{R})$ with
norm
$$\|f\|_{p,s} = \left(\int_{\mathbb{R}} |f(x)|^p (1 + |x|)^{2s}\,dx\right)^{1/p}.$$
Given a measurable kernel `K : ℝ → ℝ → 𝕜` satisfying
`Papers.arxiv_2305_08214.IsPowerBoundedKernel K κ` (in particular, any kernel satisfying the
two-sided equivalence `|K(x, y)| ∼ (1 + |x| + |y|) ^ (-κ)`), we study the integral operator
$$(Kf)(x) = \int_{-\infty}^{+\infty} K(x, y) f(y)\,dy$$
from `WeightedSobolevSecond 𝕜 p₁ s₁` to `WeightedSobolevSecond 𝕜 p₂ s₂` for `1 < p₁, p₂ < ∞` and
Hölder conjugate exponent `q₁` (`1 / p₁ + 1 / q₁ = 1`).

When `s₁ < 0` and `max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ`,
conjugating the unweighted `(p₁, q₁, p₂)` mixed Hille–Tamarkin operator for
`(x, y) ↦ (1 + |x|) ^ (2 * s₂ / p₂) • K x y * (1 + |y|) ^ (-(2 * s₁ / p₁))` by the weight-transfer
linear isometries `Papers.arxiv_2305_08214.powerWeightLpIsometry` yields the continuous linear map
`Papers.arxiv_2305_08214.secondPowerKernelCLM`. In the regime `p₂ ≤ p₁`, the printed decay
threshold `max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ` implies the
repaired threshold (`Papers.arxiv_2305_08214.secondPowerKernelCLMOfLe`), and on the diagonal
`p₁ = p₂ = p`, `s₁ = s₂ = s < 0` both thresholds coincide with `max (1 / q - 2 * s / p) 1 < κ`
(`Papers.arxiv_2305_08214.secondPowerKernelEndCLM`).

For the strictly expanding regime `p₁ < p₂`, see
`Papers/arxiv_2305_08214/SecondVariantCounterexample.lean` for standing-assumption-compliant
counterexamples and the direct disproof
`Papers.arxiv_2305_08214.not_unedited_secondPowerKernel_bounded` showing that the printed
denominator `2 * s₁ / p₂` does not suffice when `p₁ < p₂`. In the final section of this module,
we give concrete off-diagonal (`p₁ = 2`, `p₂ = 4`) and non-Hilbert diagonal (`p = 4`) non-vacuity
witnesses on the constant function `1`.

## Main declarations

* `Papers.arxiv_2305_08214.integrable_secondPowerKernel_mul_of_le`,
  `Papers.arxiv_2305_08214.ae_integrable_secondPowerKernel_mul_of_lt`,
  `Papers.arxiv_2305_08214.ae_integrable_secondPowerKernel_mul`: fiberwise Lebesgue integrability
  of `y ↦ K x y * f y` for `f : WeightedSobolevSecond 𝕜 p₁ s₁`.
* `Papers.arxiv_2305_08214.secondPowerKernelCLM`: continuous linear integral operator
  `WeightedSobolevSecond 𝕜 p₁ s₁ →L[𝕜] WeightedSobolevSecond 𝕜 p₂ s₂` under `1 / p₁ + 1 / q₁ = 1`,
  `s₁ < 0`, and `max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ`,
  together with `Papers.arxiv_2305_08214.coeFn_secondPowerKernelCLM`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLM_eq_iff`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLM_congr_ae`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLMOfEquiv`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLMOfEquiv_eq`,
  `Papers.arxiv_2305_08214.coeFn_secondPowerKernelCLMOfEquiv`,
  `Papers.arxiv_2305_08214.secondPowerKernel_threshold_le_of_le`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLMOfLe`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLMOfLe_def`,
  `Papers.arxiv_2305_08214.coeFn_secondPowerKernelCLMOfLe`, and
  `Papers.arxiv_2305_08214.exists_secondPowerKernel_integral_rpow_le`.
* `Papers.arxiv_2305_08214.secondPowerKernelEndCLM`: diagonal continuous linear integral operator
  `WeightedSobolevSecond 𝕜 p s →L[𝕜] WeightedSobolevSecond 𝕜 p s` under `1 / p + 1 / q = 1`,
  `s < 0`, and `max (1 / q - 2 * s / p) 1 < κ`, together with
  `Papers.arxiv_2305_08214.secondPowerKernelEndCLM_def`,
  `Papers.arxiv_2305_08214.coeFn_secondPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.secondPowerKernelEndCLM_eq_iff`,
  `Papers.arxiv_2305_08214.secondPowerKernelEndCLMOfEquiv`,
  `Papers.arxiv_2305_08214.secondPowerKernelEndCLMOfEquiv_eq`, and
  `Papers.arxiv_2305_08214.coeFn_secondPowerKernelEndCLMOfEquiv`.
* `Papers.arxiv_2305_08214.memLp_one_add_abs_rpow_second_iff`,
  `Papers.arxiv_2305_08214.not_memLp_const_one_volume_second`,
  `Papers.arxiv_2305_08214.memLp_const_one_second_two_neg_two`,
  `Papers.arxiv_2305_08214.constOneWeightedSobolevSecondTwoNegTwo`,
  `Papers.arxiv_2305_08214.coeFn_constOneWeightedSobolevSecondTwoNegTwo`,
  `Papers.arxiv_2305_08214.coeFn_secondPowerKernelCLM_modelPowerKernel_three_constOne`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLM_modelPowerKernel_three_constOne_ne_zero`,
  `Papers.arxiv_2305_08214.repaired_secondPowerKernel_offDiag_witness`,
  `Papers.arxiv_2305_08214.memLp_const_one_second_four_neg_two`,
  `Papers.arxiv_2305_08214.constOneWeightedSobolevSecondFourNegTwo`,
  `Papers.arxiv_2305_08214.coeFn_constOneWeightedSobolevSecondFourNegTwo`,
  `Papers.arxiv_2305_08214.secondPowerKernelEndCLM_modelPowerKernel_three_constOne_ne_zero`:
  intended-domain off-diagonal (`p₁ = 2, p₂ = 4`) and non-Hilbert diagonal (`p = 4`) non-vacuity
  witnesses.

## Source correspondence

* `arXiv:2305.08214v1`, Section 3.2, Theorem 3 (boundedness of $K : H^{p_1,s_1}(\mathbb{R}) \to
  H^{p_2,s_2}(\mathbb{R})$ for $s_1 < 0$ with repaired inner threshold $1/q_1 - 2s_1/p_1$, its
  automatic validity under the printed threshold when $p_2 \le p_1$, and the $p_2$-th power weighted
  integral inequality in its proof):
  `Papers.arxiv_2305_08214.integrable_secondPowerKernel_mul_of_le`,
  `Papers.arxiv_2305_08214.ae_integrable_secondPowerKernel_mul`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLM`,
  `Papers.arxiv_2305_08214.coeFn_secondPowerKernelCLM`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLMOfEquiv`,
  `Papers.arxiv_2305_08214.secondPowerKernelCLMOfLe`,
  `Papers.arxiv_2305_08214.exists_secondPowerKernel_integral_rpow_le`.
* `arXiv:2305.08214v1`, Section 3.2, Corollary 3 (boundedness of $K : H^{p,s}(\mathbb{R}) \to
  H^{p,s}(\mathbb{R})$ for $s < 0$ and $\varkappa > \max\{1/q - 2s/p, 1\}$):
  `Papers.arxiv_2305_08214.secondPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.coeFn_secondPowerKernelEndCLM`,
  `Papers.arxiv_2305_08214.secondPowerKernelEndCLMOfEquiv`.

## Formalization Notes

* `arXiv:2305.08214v1`, Section 3.2, Theorem 3 (`main.tex` lines 248 and 287; also note a minor
  subscript typo $p-1$ for $p_1$ in $(1 + |y|)^{-2s_1/{p-1}}$ at line 279): line 287 rewrites the
  inner-integral convergence inequality $-q_1(2s_1/p_1 + \varkappa) < -1$ as
  $\varkappa > 1/q_1 - 2s_1/p_2$, carrying the denominator $p_2$ instead of $p_1$ into the first
  branch of the lower bound on $\varkappa$ in Theorem 3 (line 248). For $q_1 > 0$,
  $-q_1(2s_1/p_1 + \varkappa) < -1$ is algebraically equivalent to $\varkappa > 1/q_1 - 2s_1/p_1$.
  When $p_2 \le p_1$ and $s_1 < 0$, one has $1/q_1 - 2s_1/p_1 \le 1/q_1 - 2s_1/p_2$, so the printed
  condition is stronger and implies boundedness
  (`Papers.arxiv_2305_08214.secondPowerKernelCLMOfLe`). When $p_1 < p_2$, however, the printed
  threshold fails; see `Papers/arxiv_2305_08214/SecondVariantCounterexample.lean`
  (`Papers.arxiv_2305_08214.not_unedited_secondPowerKernel_bounded`). Replacing $2s_1/p_2$ with
  $2s_1/p_1$ restores Theorem 3 (`Papers.arxiv_2305_08214.secondPowerKernelCLM`). Corollary 3
  ($p_1 = p_2 = p$, line 303) is unaffected because $2s/p_2 = 2s/p_1 = 2s/p$.
-/

public section

namespace Papers.arxiv_2305_08214

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Private weight-conjugation helpers -/

section PrivateHelpers

private theorem memLp_rpow_smul_weightedSobolevSecond {𝕜 : Type*} [RCLike 𝕜]
    {p s : ℝ} [Fact (1 < p)] (f : WeightedSobolevSecond 𝕜 p s) :
    MemLp (fun y : ℝ ↦ ((1 + |y|) ^ (2 * s / p) : ℝ) • (f : ℝ → 𝕜) y)
      (ENNReal.ofReal p) volume :=
  (Lp.memLp (powerWeightLpIsometry 𝕜 p (2 * s) f)).ae_eq (coeFn_powerWeightLpIsometry f)

private noncomputable def secondWeightedKernel {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (p₁ p₂ s₁ s₂ : ℝ) (x y : ℝ) : 𝕜 :=
  ((1 + |x|) ^ (2 * s₂ / p₂) : ℝ) • K x y * (((1 + |y|) ^ (-(2 * s₁ / p₁)) : ℝ) : 𝕜)

private theorem secondWeightedKernel_mul_rpow_smul {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (p₁ p₂ s₁ s₂ x y : ℝ) (v : 𝕜) :
    secondWeightedKernel K p₁ p₂ s₁ s₂ x y * (((1 + |y|) ^ (2 * s₁ / p₁) : ℝ) • v) =
      ((1 + |x|) ^ (2 * s₂ / p₂) : ℝ) • (K x y * v) := by
  dsimp only [secondWeightedKernel]
  have hy0 : 0 < 1 + |y| := one_add_abs_pos y
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  have hcancel :
      (((1 + |y|) ^ (-(2 * s₁ / p₁)) : ℝ) : 𝕜) *
        (((1 + |y|) ^ (2 * s₁ / p₁) : ℝ) : 𝕜) = 1 := by
    rw [← map_mul, ← Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero, map_one]
  calc (algebraMap ℝ 𝕜 ((1 + |x|) ^ (2 * s₂ / p₂)) * K x y *
          (((1 + |y|) ^ (-(2 * s₁ / p₁)) : ℝ) : 𝕜)) *
        (algebraMap ℝ 𝕜 ((1 + |y|) ^ (2 * s₁ / p₁)) * v)
      = algebraMap ℝ 𝕜 ((1 + |x|) ^ (2 * s₂ / p₂)) * (K x y * v) *
          ((((1 + |y|) ^ (-(2 * s₁ / p₁)) : ℝ) : 𝕜) *
            (((1 + |y|) ^ (2 * s₁ / p₁) : ℝ) : 𝕜)) := by
          simp only [RCLike.algebraMap_eq_ofReal]
          ring
    _ = algebraMap ℝ 𝕜 ((1 + |x|) ^ (2 * s₂ / p₂)) * (K x y * v) := by
          rw [hcancel, mul_one]

private theorem isMixedHilleTamarkinKernel_secondWeightedKernel {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁)
      (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ) :
    IsMixedHilleTamarkinKernel volume volume p₁ q₁ p₂
      (secondWeightedKernel K p₁ p₂ s₁ s₂) := by
  rcases hK.exists_ae_norm_le with ⟨C, hC, hK_bound⟩
  have hp₁ : 1 < p₁ := Fact.out
  have hp₂ : 1 ≤ p₂ := (Fact.out : 1 < p₂).le
  have hpq : p₁.HolderConjugate q₁ := holderConjugate_of_one_lt_and_inv_add hp₁ hq₁
  have hβ : 2 * s₁ / p₁ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (zero_lt_one.trans hp₁).le
  exact isMixedHilleTamarkinKernel_mul_weighted_power_of_bound hpq hp₂ hβ
    ((le_max_left _ _).trans_lt hκ) ((le_max_right _ _).trans_lt hκ)
    hK.aestronglyMeasurable hC hK_bound

end PrivateHelpers

/-! ### Fiberwise integrability on `WeightedSobolevSecond` -/

/-- For every `x : ℝ`, if `1 < p₁`, `1 / p₁ + 1 / q₁ = 1`, `1 / q₁ - 2 * s₁ / p₁ < κ`, `K x` is
Borel measurable on `ℝ`, and `‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)` for all `y : ℝ`, then
`y ↦ K x y * f y` is Lebesgue integrable on `ℝ` for every `f : WeightedSobolevSecond 𝕜 p₁ s₁`. -/
theorem integrable_secondPowerKernel_mul_of_le {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ κ C p₁ q₁ : ℝ} [Fact (1 < p₁)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hκ : 1 / q₁ - 2 * s₁ / p₁ < κ) (x : ℝ)
    (hKx : Measurable (K x))
    (hKx_bound : ∀ y : ℝ, ‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ))
    (f : WeightedSobolevSecond 𝕜 p₁ s₁) :
    Integrable (fun y : ℝ ↦ K x y * f y) volume :=
  integrable_power_kernel_mul_of_le (holderConjugate_of_one_lt_and_inv_add Fact.out hq₁) hκ x
    hKx hKx_bound (memLp_rpow_smul_weightedSobolevSecond f)

/-- If `1 < p₁`, `1 / p₁ + 1 / q₁ = 1`, and `K` satisfies `IsPowerBoundedKernel K κ` with
`1 / q₁ - 2 * s₁ / p₁ < κ`, then for almost every `x : ℝ` the fiber `y ↦ K x y * f y` is Lebesgue
integrable on `ℝ` for every `f : WeightedSobolevSecond 𝕜 p₁ s₁`. -/
theorem ae_integrable_secondPowerKernel_mul_of_lt {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ κ p₁ q₁ : ℝ} [Fact (1 < p₁)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerBoundedKernel K κ)
    (hκ : 1 / q₁ - 2 * s₁ / p₁ < κ) (f : WeightedSobolevSecond 𝕜 p₁ s₁) :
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
      ((continuous_const.add continuous_abs).rpow_const fun _ ↦
        Or.inl (by positivity : (1 + |x| + |(_ : ℝ)|) ≠ 0))
  have hS_meas : MeasurableSet S := measurableSet_le hKx_meas.norm hbound_cont.measurable
  let K' : ℝ → ℝ → 𝕜 := fun _ y ↦ S.indicator (fun t ↦ K₁ (x, t)) y
  have hK'_meas : Measurable (K' x) := hKx_meas.indicator hS_meas
  have hK'_bound : ∀ y : ℝ, ‖K' x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ) := fun y ↦ by
    dsimp only [K']
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      exact hy
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  refine (integrable_secondPowerKernel_mul_of_le hq₁ hκ x hK'_meas hK'_bound f).congr ?_
  filter_upwards [hx] with y ⟨hy_eq, hy_le⟩
  dsimp only [K']
  have hyS : y ∈ S := hy_le
  rw [Set.indicator_of_mem hyS, hy_eq]

/-- Under `1 < p₁`, `1 < p₂`, `1 / p₁ + 1 / q₁ = 1`, `IsPowerBoundedKernel K κ`, `s₁ < 0`, and
`max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ`, the fiber
`y ↦ K x y * f y` is Lebesgue integrable on `ℝ` for almost every `x : ℝ` and every
`f : WeightedSobolevSecond 𝕜 p₁ s₁`. -/
theorem ae_integrable_secondPowerKernel_mul {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ)
    (f : WeightedSobolevSecond 𝕜 p₁ s₁) :
    ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume := by
  have hK_mht := isMixedHilleTamarkinKernel_secondWeightedKernel hq₁ hK hs₁ hκ
  let u := powerWeightLpIsometry 𝕜 p₁ (2 * s₁) f
  filter_upwards [ae_integrable_mixedHilleTamarkin_mul hK_mht (Lp.memLp u)] with x hx
  have hx_smul : Integrable (fun y : ℝ ↦ ((1 + |x|) ^ (2 * s₂ / p₂) : ℝ) • (K x y * f y))
      volume := by
    refine hx.congr ?_
    filter_upwards [coeFn_powerWeightLpIsometry f] with y hy
    rw [hy, secondWeightedKernel_mul_rpow_smul]
  refine (hx_smul.smul ((1 + |x|) ^ (-(2 * s₂ / p₂)) : ℝ)).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Pi.smul_apply, smul_smul, ← Real.rpow_add (one_add_abs_pos x), neg_add_cancel,
    Real.rpow_zero, one_smul]

/-! ### Off-diagonal boundedness on `WeightedSobolevSecond` -/

/-- Continuous linear integral operator
`WeightedSobolevSecond 𝕜 p₁ s₁ →L[𝕜] WeightedSobolevSecond 𝕜 p₂ s₂` associated with a kernel `K`
satisfying `IsPowerBoundedKernel K κ`, when `1 < p₁`, `1 < p₂`, `1 / p₁ + 1 / q₁ = 1`, `s₁ < 0`,
and `max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ`. -/
noncomputable def secondPowerKernelCLM {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ) :
    WeightedSobolevSecond 𝕜 p₁ s₁ →L[𝕜] WeightedSobolevSecond 𝕜 p₂ s₂ :=
  ((powerWeightLpIsometry 𝕜 p₂ (2 * s₂)).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((mixedHilleTamarkinCLM (secondWeightedKernel K p₁ p₂ s₁ s₂)
        (isMixedHilleTamarkinKernel_secondWeightedKernel hq₁ hK hs₁ hκ)).comp
      (powerWeightLpIsometry 𝕜 p₁ (2 * s₁)).toLinearIsometry.toContinuousLinearMap)

/-- Almost-everywhere integral formula for `secondPowerKernelCLM`: for every
`f : WeightedSobolevSecond 𝕜 p₁ s₁`, `(secondPowerKernelCLM K hq₁ hK hs₁ hκ f) x =
∫ y : ℝ, K x y * f y` for almost every `x : ℝ`. -/
theorem coeFn_secondPowerKernelCLM {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ)
    (f : WeightedSobolevSecond 𝕜 p₁ s₁) :
    ∀ᵐ x : ℝ, secondPowerKernelCLM K hq₁ hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y := by
  let hK_mht := isMixedHilleTamarkinKernel_secondWeightedKernel hq₁ hK hs₁ hκ
  let u := powerWeightLpIsometry 𝕜 p₁ (2 * s₁) f
  let v := mixedHilleTamarkinCLM (secondWeightedKernel K p₁ p₂ s₁ s₂) hK_mht u
  filter_upwards [coeFn_powerWeightLpIsometry_symm (p := p₂) (r := 2 * s₂) v,
    coeFn_mixedHilleTamarkinCLM hK_mht u] with x hx_symm hx_mht
  change (powerWeightLpIsometry 𝕜 p₂ (2 * s₂)).symm v x = ∫ y : ℝ, K x y * f y
  have hint_eq : (∫ y : ℝ, secondWeightedKernel K p₁ p₂ s₁ s₂ x y * u y) =
      ((1 + |x|) ^ (2 * s₂ / p₂) : ℝ) • ∫ y : ℝ, K x y * f y := by
    calc (∫ y : ℝ, secondWeightedKernel K p₁ p₂ s₁ s₂ x y * u y)
        = ∫ y : ℝ, ((1 + |x|) ^ (2 * s₂ / p₂) : ℝ) • (K x y * f y) := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_powerWeightLpIsometry f] with y hy
          rw [hy, secondWeightedKernel_mul_rpow_smul]
      _ = ((1 + |x|) ^ (2 * s₂ / p₂) : ℝ) • ∫ y : ℝ, K x y * f y := integral_smul _ _
  rw [hx_symm, neg_div, hx_mht, hint_eq, smul_smul, ← Real.rpow_add (one_add_abs_pos x),
    neg_add_cancel, Real.rpow_zero, one_smul]

/-- Almost-everywhere equality characterization of
`secondPowerKernelCLM K hq₁ hK hs₁ hκ f = g`. -/
theorem secondPowerKernelCLM_eq_iff {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ)
    {f : WeightedSobolevSecond 𝕜 p₁ s₁} {g : WeightedSobolevSecond 𝕜 p₂ s₂} :
    secondPowerKernelCLM K hq₁ hK hs₁ hκ f = g ↔
      ∀ᵐ x : ℝ, (∫ y : ℝ, K x y * f y) = g x := by
  constructor
  · intro h
    subst h
    exact (coeFn_secondPowerKernelCLM hq₁ hK hs₁ hκ f).mono fun _ hx ↦ hx.symm
  · intro h
    refine Lp.ext (ae_eq_powerWeightMeasure_iff.2 ?_)
    filter_upwards [coeFn_secondPowerKernelCLM hq₁ hK hs₁ hκ f, h] with _ hx hgx
    exact hx.trans hgx

/-- `secondPowerKernelCLM` depends only on the `(volume.prod volume)`-almost-everywhere equivalence
class of the kernel `K`. -/
theorem secondPowerKernelCLM_congr_ae {𝕜 : Type*} [RCLike 𝕜] {K K' : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerBoundedKernel K κ)
    (hK' : IsPowerBoundedKernel K' κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ)
    (hEq : Function.uncurry K =ᵐ[volume.prod volume] Function.uncurry K') :
    secondPowerKernelCLM K hq₁ hK hs₁ hκ = secondPowerKernelCLM K' hq₁ hK' hs₁ hκ := by
  refine ContinuousLinearMap.ext fun f ↦ (secondPowerKernelCLM_eq_iff hq₁ hK hs₁ hκ).2 ?_
  filter_upwards [coeFn_secondPowerKernelCLM hq₁ hK' hs₁ hκ f,
    Measure.ae_ae_of_ae_prod hEq] with x hx hxy
  rw [hx]
  refine integral_congr_ae (hxy.mono fun y hy ↦ ?_)
  dsimp only [Function.uncurry] at hy ⊢
  rw [hy]

/-- Continuous linear integral operator
`WeightedSobolevSecond 𝕜 p₁ s₁ →L[𝕜] WeightedSobolevSecond 𝕜 p₂ s₂` for a kernel satisfying the
two-sided power-equivalence condition `IsPowerEquivKernel K κ`, when `1 < p₁`, `1 < p₂`,
`1 / p₁ + 1 / q₁ = 1`, `s₁ < 0`, and
`max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ`. -/
noncomputable def secondPowerKernelCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ) :
    WeightedSobolevSecond 𝕜 p₁ s₁ →L[𝕜] WeightedSobolevSecond 𝕜 p₂ s₂ :=
  secondPowerKernelCLM K hq₁ hK.isPowerBoundedKernel hs₁ hκ

@[simp, grind =]
theorem secondPowerKernelCLMOfEquiv_eq {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ) :
    secondPowerKernelCLMOfEquiv K hq₁ hK hs₁ hκ =
      secondPowerKernelCLM K hq₁ hK.isPowerBoundedKernel hs₁ hκ := by
  rfl

/-- Almost-everywhere integral formula for `secondPowerKernelCLMOfEquiv`. -/
theorem coeFn_secondPowerKernelCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hK : IsPowerEquivKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ)
    (f : WeightedSobolevSecond 𝕜 p₁ s₁) :
    ∀ᵐ x : ℝ, secondPowerKernelCLMOfEquiv K hq₁ hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_secondPowerKernelCLM hq₁ hK.isPowerBoundedKernel hs₁ hκ f

/-- When `0 < p₂ ≤ p₁` and `s₁ ≤ 0`, the repaired decay threshold
`max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁)` is at most the threshold
`max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁)` with denominator `p₂` in
the first branch. -/
theorem secondPowerKernel_threshold_le_of_le {s₁ s₂ p₁ p₂ q₁ : ℝ}
    (hp₂ : 0 < p₂) (hp₂₁ : p₂ ≤ p₁) (hs₁ : s₁ ≤ 0) :
    max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) ≤
      max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) := by
  refine max_le_max_right _ ?_
  have hdiv : (-2 * s₁) / p₁ ≤ (-2 * s₁) / p₂ :=
    div_le_div_of_nonneg_left (by linarith) hp₂ hp₂₁
  linarith [show 1 / q₁ - 2 * s₁ / p₁ = 1 / q₁ + (-2 * s₁) / p₁ by ring,
    show 1 / q₁ - 2 * s₁ / p₂ = 1 / q₁ + (-2 * s₁) / p₂ by ring]

/-- In the contracting or diagonal exponent regime `p₂ ≤ p₁` with `s₁ < 0`, the threshold
`max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ` implies the
repaired threshold and yields a continuous linear integral operator
`WeightedSobolevSecond 𝕜 p₁ s₁ →L[𝕜] WeightedSobolevSecond 𝕜 p₂ s₂`. -/
noncomputable def secondPowerKernelCLMOfLe {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hp₂₁ : p₂ ≤ p₁)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ) :
    WeightedSobolevSecond 𝕜 p₁ s₁ →L[𝕜] WeightedSobolevSecond 𝕜 p₂ s₂ :=
  secondPowerKernelCLM K hq₁ hK hs₁
    ((secondPowerKernel_threshold_le_of_le (zero_lt_one.trans Fact.out) hp₂₁ hs₁.le).trans_lt hκ)

/-- Unfolding equation expressing `secondPowerKernelCLMOfLe` in terms of `secondPowerKernelCLM`. -/
theorem secondPowerKernelCLMOfLe_def {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hp₂₁ : p₂ ≤ p₁)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ) :
    secondPowerKernelCLMOfLe K hq₁ hp₂₁ hK hs₁ hκ =
      secondPowerKernelCLM K hq₁ hK hs₁
        ((secondPowerKernel_threshold_le_of_le (zero_lt_one.trans Fact.out) hp₂₁
          hs₁.le).trans_lt hκ) := by
  rfl

/-- Almost-everywhere integral formula for `secondPowerKernelCLMOfLe`. -/
theorem coeFn_secondPowerKernelCLMOfLe {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s₁ s₂ κ p₁ p₂ q₁ : ℝ} [Fact (1 < p₁)] [Fact (1 < p₂)]
    (hq₁ : 1 / p₁ + 1 / q₁ = 1) (hp₂₁ : p₂ ≤ p₁)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ)
    (f : WeightedSobolevSecond 𝕜 p₁ s₁) :
    ∀ᵐ x : ℝ, secondPowerKernelCLMOfLe K hq₁ hp₂₁ hK hs₁ hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_secondPowerKernelCLM hq₁ hK hs₁ _ f

/-- Function-level weighted `L^{p₁} → L^{p₂}` integral inequality: when `1 < p₁`, `1 < p₂`,
`1 / p₁ + 1 / q₁ = 1`, `IsPowerBoundedKernel K κ`, `s₁ < 0`, and
`max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ`, there exists
`M ≥ 0` such that for every `f : ℝ → 𝕜` in `L^{p₁}(powerWeightMeasure (2 * s₁))`, the inner fiber
`y ↦ K x y * f y` is integrable for almost every `x`, the outer weighted `p₂`-th power is
integrable on `ℝ`, and
`∫ x : ℝ, (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂ ≤
M * (∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (2 * s₁)) ^ (p₂ / p₁)`. -/
theorem exists_secondPowerKernel_integral_rpow_le {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {s₁ s₂ κ p₁ p₂ q₁ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hq₁ : 1 / p₁ + 1 / q₁ = 1)
    (hK : IsPowerBoundedKernel K κ) (hs₁ : s₁ < 0)
    (hκ : max (1 / q₁ - 2 * s₁ / p₁) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ) :
    ∃ M ≥ (0 : ℝ), ∀ f : ℝ → 𝕜,
      MemLp f (ENNReal.ofReal p₁) (powerWeightMeasure (2 * s₁)) →
        (∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume) ∧
          Integrable (fun x : ℝ ↦ (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂) volume ∧
          ∫ x : ℝ, (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂ ≤
            M * (∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (2 * s₁)) ^ (p₂ / p₁) := by
  let _ : Fact (1 < p₁) := ⟨hp₁⟩
  let _ : Fact (1 < p₂) := ⟨hp₂⟩
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂
  let T := secondPowerKernelCLM K hq₁ hK hs₁ hκ
  refine ⟨‖T‖ ^ p₂, Real.rpow_nonneg (norm_nonneg T) p₂, fun f hf ↦ ?_⟩
  let f₀ : WeightedSobolevSecond 𝕜 p₁ s₁ := hf.toLp f
  have hf₀ : (f₀ : ℝ → 𝕜) =ᵐ[volume] f := ae_eq_powerWeightMeasure_iff.1 (MemLp.coeFn_toLp hf)
  have hae_inner : ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ K x y * f y) volume := by
    filter_upwards [ae_integrable_secondPowerKernel_mul hq₁ hK hs₁ hκ f₀] with x hx
    exact hx.congr (hf₀.mono fun y hy ↦ by dsimp only; rw [hy])
  have hint_eq : ∀ x : ℝ, (∫ y : ℝ, K x y * f y) = ∫ y : ℝ, K x y * f₀ y := fun x ↦
    integral_congr_ae (hf₀.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  have hTf₀_int : Integrable (fun x : ℝ ↦ ‖(T f₀) x‖ ^ p₂ * (1 + |x|) ^ (2 * s₂)) volume :=
    ((memLp_powerWeightMeasure_iff hp₂0).1 (Lp.memLp (T f₀))).2
  have hout_ae :
      (fun x : ℝ ↦ ‖(T f₀) x‖ ^ p₂ * (1 + |x|) ^ (2 * s₂)) =ᵐ[volume]
        fun x : ℝ ↦ (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂ := by
    filter_upwards [coeFn_secondPowerKernelCLM hq₁ hK hs₁ hκ f₀] with x hx
    rw [hx, hint_eq x, mul_comm]
  have hout_int :
      Integrable (fun x : ℝ ↦ (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂) volume :=
    hTf₀_int.congr hout_ae
  have hlhs : ∫ x : ℝ, (1 + |x|) ^ (2 * s₂) * ‖∫ y : ℝ, K x y * f y‖ ^ p₂ = ‖T f₀‖ ^ p₂ := by
    rw [norm_rpow_weightedSobolevSecond_eq (T f₀)]
    exact integral_congr_ae hout_ae.symm
  have hrhs_int_eq :
      (∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (2 * s₁)) =
        ∫ y : ℝ, ‖f₀ y‖ ^ p₁ * (1 + |y|) ^ (2 * s₁) :=
    integral_congr_ae (hf₀.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  have hrhs_nn : 0 ≤ ∫ y : ℝ, ‖f₀ y‖ ^ p₁ * (1 + |y|) ^ (2 * s₁) :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p₁)
      (one_add_abs_rpow_nonneg (2 * s₁) y)
  have hf₀_rpow :
      ‖f₀‖ ^ p₂ = (∫ y : ℝ, ‖f y‖ ^ p₁ * (1 + |y|) ^ (2 * s₁)) ^ (p₂ / p₁) := by
    rw [norm_weightedSobolevSecond_eq f₀, ← Real.rpow_mul hrhs_nn, one_div_mul_eq_div,
      hrhs_int_eq]
  refine ⟨hae_inner, hout_int, ?_⟩
  rw [hlhs, ← hf₀_rpow]
  calc ‖T f₀‖ ^ p₂
      ≤ (‖T‖ * ‖f₀‖) ^ p₂ := Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm f₀) hp₂0.le
    _ = ‖T‖ ^ p₂ * ‖f₀‖ ^ p₂ := Real.mul_rpow (norm_nonneg T) (norm_nonneg f₀)

/-! ### Diagonal boundedness `WeightedSobolevSecond 𝕜 p s →L[𝕜] WeightedSobolevSecond 𝕜 p s` -/

/-- Diagonal continuous linear integral operator
`WeightedSobolevSecond 𝕜 p s →L[𝕜] WeightedSobolevSecond 𝕜 p s` for a kernel `K` satisfying
`IsPowerBoundedKernel K κ`, when `1 < p`, `1 / p + 1 / q = 1`, `s < 0`, and
`max (1 / q - 2 * s / p) 1 < κ`. -/
noncomputable def secondPowerKernelEndCLM {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / q - 2 * s / p) 1 < κ) :
    WeightedSobolevSecond 𝕜 p s →L[𝕜] WeightedSobolevSecond 𝕜 p s :=
  secondPowerKernelCLM K hq hK hs (by simpa only [add_sub_cancel_right, hq] using hκ)

/-- Unfolding equation expressing `secondPowerKernelEndCLM` as the `p₁ = p₂ = p`, `s₁ = s₂ = s`
specialization of `secondPowerKernelCLM`. -/
theorem secondPowerKernelEndCLM_def {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / q - 2 * s / p) 1 < κ) :
    secondPowerKernelEndCLM K hq hK hs hκ =
      secondPowerKernelCLM K hq hK hs (by simpa only [add_sub_cancel_right, hq] using hκ) := by
  rfl

/-- Almost-everywhere integral formula for `secondPowerKernelEndCLM`. -/
theorem coeFn_secondPowerKernelEndCLM {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / q - 2 * s / p) 1 < κ) (f : WeightedSobolevSecond 𝕜 p s) :
    ∀ᵐ x : ℝ, secondPowerKernelEndCLM K hq hK hs hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_secondPowerKernelCLM hq hK hs (by simpa only [add_sub_cancel_right, hq] using hκ) f

/-- Almost-everywhere equality characterization of
`secondPowerKernelEndCLM K hq hK hs hκ f = g`. -/
theorem secondPowerKernelEndCLM_eq_iff {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerBoundedKernel K κ) (hs : s < 0)
    (hκ : max (1 / q - 2 * s / p) 1 < κ) {f g : WeightedSobolevSecond 𝕜 p s} :
    secondPowerKernelEndCLM K hq hK hs hκ f = g ↔
      ∀ᵐ x : ℝ, (∫ y : ℝ, K x y * f y) = g x :=
  secondPowerKernelCLM_eq_iff hq hK hs (by simpa only [add_sub_cancel_right, hq] using hκ)

/-- Diagonal continuous linear integral operator
`WeightedSobolevSecond 𝕜 p s →L[𝕜] WeightedSobolevSecond 𝕜 p s` for a kernel satisfying the
two-sided power-equivalence condition `IsPowerEquivKernel K κ`, when `1 < p`, `1 / p + 1 / q = 1`,
`s < 0`, and `max (1 / q - 2 * s / p) 1 < κ`. -/
noncomputable def secondPowerKernelEndCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerEquivKernel K κ) (hs : s < 0)
    (hκ : max (1 / q - 2 * s / p) 1 < κ) :
    WeightedSobolevSecond 𝕜 p s →L[𝕜] WeightedSobolevSecond 𝕜 p s :=
  secondPowerKernelEndCLM K hq hK.isPowerBoundedKernel hs hκ

@[simp, grind =]
theorem secondPowerKernelEndCLMOfEquiv_eq {𝕜 : Type*} [RCLike 𝕜] (K : ℝ → ℝ → 𝕜)
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerEquivKernel K κ) (hs : s < 0)
    (hκ : max (1 / q - 2 * s / p) 1 < κ) :
    secondPowerKernelEndCLMOfEquiv K hq hK hs hκ =
      secondPowerKernelEndCLM K hq hK.isPowerBoundedKernel hs hκ := by
  rfl

/-- Almost-everywhere integral formula for `secondPowerKernelEndCLMOfEquiv`. -/
theorem coeFn_secondPowerKernelEndCLMOfEquiv {𝕜 : Type*} [RCLike 𝕜] {K : ℝ → ℝ → 𝕜}
    {s κ p q : ℝ} [Fact (1 < p)] (hq : 1 / p + 1 / q = 1)
    (hK : IsPowerEquivKernel K κ) (hs : s < 0)
    (hκ : max (1 / q - 2 * s / p) 1 < κ) (f : WeightedSobolevSecond 𝕜 p s) :
    ∀ᵐ x : ℝ, secondPowerKernelEndCLMOfEquiv K hq hK hs hκ f x = ∫ y : ℝ, K x y * f y :=
  coeFn_secondPowerKernelEndCLM hq hK.isPowerBoundedKernel hs hκ f

/-! ### Power-membership criterion in `WeightedSobolevSecond` -/

/-- Exact power-membership criterion in `WeightedSobolevSecond ℝ p s` for `0 < p`: the
Japanese-bracket power `x ↦ (1 + |x|) ^ α` belongs to `L^p(powerWeightMeasure (2 * s))` if and only
if `p * α + 2 * s < -1`. -/
theorem memLp_one_add_abs_rpow_second_iff {p α s : ℝ} (hp : 0 < p) :
    MemLp (fun x : ℝ ↦ (1 + |x|) ^ α) (ENNReal.ofReal p) (powerWeightMeasure (2 * s)) ↔
      p * α + 2 * s < -1 := by
  rw [memLp_powerWeightMeasure_iff hp,
    and_iff_right (continuous_one_add_abs_rpow α).aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ ‖(1 + |x|) ^ α‖ ^ p * (1 + |x|) ^ (2 * s)) =
      fun x : ℝ ↦ (1 + |x|) ^ (p * α + 2 * s) := funext fun x ↦ by
    have hx0 : 0 < 1 + |x| := one_add_abs_pos x
    rw [Real.norm_of_nonneg (one_add_abs_rpow_nonneg α x), ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0]
    congr 1
    ring
  rw [heq, integrable_one_add_abs_rpow_iff]

/-! ### Intended-domain non-vacuity witnesses (`p₁ = 2 < p₂ = 4` and diagonal `p = 4`) -/

/-- For every `0 < p`, the constant function `x ↦ (1 : ℝ)` does not belong to unweighted
`L^p(ℝ, volume)`. -/
theorem not_memLp_const_one_volume_second {p : ℝ} (hp : 0 < p) :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal p) (volume : Measure ℝ) := by
  intro h
  have hzero : powerWeightMeasure (2 * 0) = volume := by
    rw [powerWeightMeasure_def]
    simp
  have hrpow : MemLp (fun x : ℝ ↦ (1 + |x|) ^ (0 : ℝ)) (ENNReal.ofReal p)
      (powerWeightMeasure (2 * 0)) := by
    simpa only [Real.rpow_zero, hzero] using h
  have hlt := (memLp_one_add_abs_rpow_second_iff (α := 0) (s := 0) hp).1 hrpow
  norm_num at hlt

/-- The constant function `x ↦ (1 : ℝ)` belongs to `WeightedSobolevSecond ℝ 2 (-2)`. -/
theorem memLp_const_one_second_two_neg_two :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (powerWeightMeasure (2 * (-2))) := by
  have h := (memLp_one_add_abs_rpow_second_iff (p := 2) (α := 0) (s := -2) zero_lt_two).2
    (by norm_num)
  simpa only [Real.rpow_zero] using h

/-- The constant function `1` packaged as an element of `WeightedSobolevSecond ℝ 2 (-2)`. -/
noncomputable def constOneWeightedSobolevSecondTwoNegTwo : WeightedSobolevSecond ℝ 2 (-2) :=
  memLp_const_one_second_two_neg_two.toLp (fun _ : ℝ ↦ (1 : ℝ))

/-- Almost-everywhere evaluation of `constOneWeightedSobolevSecondTwoNegTwo` on `ℝ`. -/
theorem coeFn_constOneWeightedSobolevSecondTwoNegTwo :
    ∀ᵐ x : ℝ, constOneWeightedSobolevSecondTwoNegTwo x = 1 :=
  ae_eq_powerWeightMeasure_iff.1 (MemLp.coeFn_toLp memLp_const_one_second_two_neg_two)

private theorem integral_modelPowerKernel_three_mul_one_second (x : ℝ) :
    ∫ y : ℝ, modelPowerKernel ℝ 3 x y * (1 : ℝ) = (1 + |x|) ^ (-2 : ℝ) := by
  have h := integral_one_add_abs_add_abs_rpow (r := 3) (by norm_num : (1 : ℝ) < 3) x
  calc ∫ y : ℝ, modelPowerKernel ℝ 3 x y * (1 : ℝ)
      = ∫ y : ℝ, (1 + |x| + |y|) ^ (-3 : ℝ) := by simp
    _ = (2 / (3 - 1)) * (1 + |x|) ^ (1 - (3 : ℝ)) := h
    _ = (1 + |x|) ^ (-2 : ℝ) := by norm_num

private theorem ne_zero_of_ae_eq_inv_sq_second {p s : ℝ}
    {g : WeightedSobolevSecond ℝ p s}
    (hg : ∀ᵐ x : ℝ, g x = (1 + |x|) ^ (-2 : ℝ)) : g ≠ 0 := by
  intro h0
  have hae0 : ∀ᵐ x : ℝ, (g : ℝ → ℝ) x = 0 :=
    ae_eq_powerWeightMeasure_iff.1
      (h0 ▸ Lp.coeFn_zero ℝ (ENNReal.ofReal p) (powerWeightMeasure (2 * s)))
  have hae : ∀ᵐ x : ℝ, (1 + |x|) ^ (-2 : ℝ) = 0 := by
    filter_upwards [hg, hae0] with x hx hx0
    exact hx.symm.trans hx0
  obtain ⟨x, hx⟩ := hae.exists
  exact (one_add_abs_rpow_pos (-2) x).ne' hx

/-- Off-diagonal evaluation (`p₁ = 2, q₁ = 2, p₂ = 4, s₁ = -2, s₂ = -2, κ = 3`):
`secondPowerKernelCLM` for `modelPowerKernel ℝ 3` maps `constOneWeightedSobolevSecondTwoNegTwo`
almost everywhere to `x ↦ (1 + |x|) ^ (-2)`. -/
theorem coeFn_secondPowerKernelCLM_modelPowerKernel_three_constOne :
    ∀ᵐ x : ℝ,
      secondPowerKernelCLM (modelPowerKernel ℝ 3) (p₁ := 2) (p₂ := 4) (q₁ := 2)
        (s₁ := -2) (s₂ := -2) (κ := 3)
        (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
        (isPowerBoundedKernel_modelPowerKernel ℝ 3)
        (by norm_num : (-2 : ℝ) < 0)
        (by norm_num : max ((1 : ℝ) / 2 - 2 * (-2) / 2)
          (1 / 4 + 1 / 2 + 2 * (-2) / 4 - 2 * (-2) / 2) < 3)
        constOneWeightedSobolevSecondTwoNegTwo x = (1 + |x|) ^ (-2 : ℝ) := by
  filter_upwards [coeFn_secondPowerKernelCLM (p₁ := 2) (p₂ := 4) (q₁ := 2)
    (s₁ := -2) (s₂ := -2) (κ := 3)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    (isPowerBoundedKernel_modelPowerKernel ℝ 3)
    (by norm_num : (-2 : ℝ) < 0)
    (by norm_num : max ((1 : ℝ) / 2 - 2 * (-2) / 2)
      (1 / 4 + 1 / 2 + 2 * (-2) / 4 - 2 * (-2) / 2) < 3)
    constOneWeightedSobolevSecondTwoNegTwo] with x hx
  rw [hx, ← integral_modelPowerKernel_three_mul_one_second x]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constOneWeightedSobolevSecondTwoNegTwo] with y hy
  rw [hy]

/-- Off-diagonal intended-domain non-vacuity (`p₁ = 2 < p₂ = 4`, `s₁ = s₂ = -2`, `κ = 3`):
`secondPowerKernelCLM` for `modelPowerKernel ℝ 3` maps `constOneWeightedSobolevSecondTwoNegTwo`
(whose underlying constant function `1` is not in unweighted `L²(ℝ)`) to a strictly nonzero element
of `WeightedSobolevSecond ℝ 4 (-2)`. -/
theorem secondPowerKernelCLM_modelPowerKernel_three_constOne_ne_zero :
    secondPowerKernelCLM (modelPowerKernel ℝ 3) (p₁ := 2) (p₂ := 4) (q₁ := 2)
      (s₁ := -2) (s₂ := -2) (κ := 3)
      (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
      (isPowerBoundedKernel_modelPowerKernel ℝ 3)
      (by norm_num : (-2 : ℝ) < 0)
      (by norm_num : max ((1 : ℝ) / 2 - 2 * (-2) / 2)
        (1 / 4 + 1 / 2 + 2 * (-2) / 4 - 2 * (-2) / 2) < 3)
      constOneWeightedSobolevSecondTwoNegTwo ≠ 0 :=
  ne_zero_of_ae_eq_inv_sq_second coeFn_secondPowerKernelCLM_modelPowerKernel_three_constOne

/-- Combined intended-domain off-diagonal (`p₁ = 2 < p₂ = 4`) non-vacuity witness for
`secondPowerKernelCLM`: all standing and repaired exponent hypotheses hold simultaneously for
`modelPowerKernel ℝ 3`, the constant function `1` lies in `WeightedSobolevSecond ℝ 2 (-2)` but not
in unweighted `L²(ℝ)`, and its image in `WeightedSobolevSecond ℝ 4 (-2)` is strictly nonzero. -/
theorem repaired_secondPowerKernel_offDiag_witness :
    (2 : ℝ) < 4 ∧
      (1 : ℝ) < 2 ∧ (1 : ℝ) < 4 ∧ (1 : ℝ) / 2 + 1 / 2 = 1 ∧ (-2 : ℝ) < 0 ∧
      max ((1 : ℝ) / 2 - 2 * (-2) / 2) (1 / 4 + 1 / 2 + 2 * (-2) / 4 - 2 * (-2) / 2) < 3 ∧
      IsPowerEquivKernel (modelPowerKernel ℝ 3) 3 ∧
      ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume : Measure ℝ) ∧
      MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (powerWeightMeasure (2 * (-2))) ∧
      secondPowerKernelCLM (modelPowerKernel ℝ 3) (p₁ := 2) (p₂ := 4) (q₁ := 2)
        (s₁ := -2) (s₂ := -2) (κ := 3)
        (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
        (isPowerBoundedKernel_modelPowerKernel ℝ 3)
        (by norm_num : (-2 : ℝ) < 0)
        (by norm_num : max ((1 : ℝ) / 2 - 2 * (-2) / 2)
          (1 / 4 + 1 / 2 + 2 * (-2) / 4 - 2 * (-2) / 2) < 3)
        constOneWeightedSobolevSecondTwoNegTwo ≠ 0 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isPowerEquivKernel_modelPowerKernel ℝ 3,
    not_memLp_const_one_volume_second zero_lt_two,
    memLp_const_one_second_two_neg_two,
    secondPowerKernelCLM_modelPowerKernel_three_constOne_ne_zero⟩

/-- The constant function `x ↦ (1 : ℝ)` belongs to the non-Hilbert weighted space
`WeightedSobolevSecond ℝ 4 (-2)`. -/
theorem memLp_const_one_second_four_neg_two :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 4) (powerWeightMeasure (2 * (-2))) := by
  have h := (memLp_one_add_abs_rpow_second_iff (p := 4) (α := 0) (s := -2)
    (by norm_num : (0 : ℝ) < 4)).2 (by norm_num)
  simpa only [Real.rpow_zero] using h

/-- The constant function `1` packaged as an element of `WeightedSobolevSecond ℝ 4 (-2)`. -/
noncomputable def constOneWeightedSobolevSecondFourNegTwo : WeightedSobolevSecond ℝ 4 (-2) :=
  memLp_const_one_second_four_neg_two.toLp (fun _ : ℝ ↦ (1 : ℝ))

/-- Almost-everywhere evaluation of `constOneWeightedSobolevSecondFourNegTwo` on `ℝ`. -/
theorem coeFn_constOneWeightedSobolevSecondFourNegTwo :
    ∀ᵐ x : ℝ, constOneWeightedSobolevSecondFourNegTwo x = 1 :=
  ae_eq_powerWeightMeasure_iff.1 (MemLp.coeFn_toLp memLp_const_one_second_four_neg_two)

/-- Non-Hilbert diagonal intended-domain non-vacuity (`p = 4, q = 4 / 3, s = -2, κ = 3`):
`secondPowerKernelEndCLM` for `modelPowerKernel ℝ 3` maps
`constOneWeightedSobolevSecondFourNegTwo` (whose underlying function `1` is not in unweighted
`L⁴(ℝ)`) to a strictly nonzero element of `WeightedSobolevSecond ℝ 4 (-2)`. -/
theorem secondPowerKernelEndCLM_modelPowerKernel_three_constOne_ne_zero :
    secondPowerKernelEndCLM (modelPowerKernel ℝ 3) (p := 4) (q := 4 / 3) (s := -2) (κ := 3)
      (by norm_num : (1 : ℝ) / 4 + 1 / (4 / 3) = 1)
      (isPowerBoundedKernel_modelPowerKernel ℝ 3)
      (by norm_num : (-2 : ℝ) < 0)
      (by norm_num : max ((1 : ℝ) / (4 / 3) - 2 * (-2) / 4) 1 < 3)
      constOneWeightedSobolevSecondFourNegTwo ≠ 0 := by
  refine ne_zero_of_ae_eq_inv_sq_second ?_
  filter_upwards [coeFn_secondPowerKernelEndCLM (p := 4) (q := 4 / 3) (s := -2) (κ := 3)
    (by norm_num : (1 : ℝ) / 4 + 1 / (4 / 3) = 1)
    (isPowerBoundedKernel_modelPowerKernel ℝ 3)
    (by norm_num : (-2 : ℝ) < 0)
    (by norm_num : max ((1 : ℝ) / (4 / 3) - 2 * (-2) / 4) 1 < 3)
    constOneWeightedSobolevSecondFourNegTwo] with x hx
  rw [hx, ← integral_modelPowerKernel_three_mul_one_second x]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constOneWeightedSobolevSecondFourNegTwo] with y hy
  rw [hy]

end Papers.arxiv_2305_08214
