module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Peng Lu, Qian-Qian Zhou,
   Xing-Wang Zhou, "The infimum values of the probability functions for some infinitely
   divisible distributions motivated by Chv\'{a}tal's theorem", arXiv:2308.07678,
   https://arxiv.org/abs/2308.07678. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Cdf
public import TauCeti.Probability.Distributions.InverseGaussian.Moments
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infimum values of inverse Gaussian probability functions

This module formalizes the inverse Gaussian section of Ze-Chun Hu, Peng Lu, Qian-Qian Zhou, and
Xing-Wang Zhou, *"The infimum values of the probability functions for some infinitely divisible
distributions motivated by Chv\'{a}tal's theorem"* (`arXiv:2308.07678`).

For an inverse Gaussian random variable `X` with mean `μ > 0` and shape `lam > 0`, and any
`κ > 0`, the probability `P(X ≤ κ E[X])` reduces to `invGaussProbFn κ √(lam / μ)`, where

`invGaussProbFn κ x = Φ(√(1 / κ) (κ - 1) x) + exp (2 x ^ 2) Φ(-√(1 / κ) (κ + 1) x)`

for `x = √(lam / μ) > 0` and `Φ` the standard normal cumulative distribution function.
Differentiating `invGaussProbFn κ` on `(0, ∞)` introduces the auxiliary function `invGaussAuxFn κ`
and derivative factor `invGaussDerivFactor κ`:

* For `0 < κ ≤ 1`, `invGaussAuxFn κ` is strictly increasing with limit `0` at `+∞`, so
  `invGaussAuxFn κ x < 0` and `invGaussProbFn κ` is strictly decreasing on `(0, ∞)`. Hence the
  infimum over `μ > 0, lam > 0` is `0` when `κ < 1` and `1 / 2` when `κ = 1`.
* For `κ > 1`, `invGaussAuxFn κ` increases strictly on `(0, √(κ / (κ ^ 2 - 1))]` and decreases
  strictly on `[√(κ / (κ ^ 2 - 1)), ∞)` to `0`, possessing a unique positive root
  `invGaussMinPoint κ < √(κ / (κ ^ 2 - 1))`. Consequently `invGaussProbFn κ` decreases strictly on
  `(0, invGaussMinPoint κ]` and increases strictly on `[invGaussMinPoint κ, ∞)`, attaining its
  global minimum over `(0, ∞)` at `invGaussMinPoint κ`, with value strictly greater than `1 / 2`.

## Main declarations

* `Papers.arxiv_2308_07678.invGaussProbFn`, `Papers.arxiv_2308_07678.invGaussAuxFn`,
  `Papers.arxiv_2308_07678.invGaussDerivFactor` — the reduced probability function and its
  derivative factors.
* `Papers.arxiv_2308_07678.inverseGaussian_prob_le_mul_expectation`,
  `Papers.arxiv_2308_07678.hasLaw_inverseGaussian_prob_le_mul_expectation`,
  `Papers.arxiv_2308_07678.sInf_inverseGaussian_prob_eq_sInf_invGaussProbFn` — reduction from
  inverse Gaussian laws to `invGaussProbFn κ` on `(0, ∞)`.
* `Papers.arxiv_2308_07678.hasDerivAt_invGaussProbFn`,
  `Papers.arxiv_2308_07678.hasDerivAt_invGaussAuxFn` — derivative identities on `(0, ∞)`.
* `Papers.arxiv_2308_07678.sInf_inverseGaussian_prob_of_le_one`,
  `Papers.arxiv_2308_07678.sInf_inverseGaussian_prob_of_gt_one`,
  `Papers.arxiv_2308_07678.invGaussMinPoint` — the sharp infimum and phase transition at `κ = 1`.
* `Papers.arxiv_2308_07678.inverseGaussian_prob_gt_one_gt_self`,
  `Papers.arxiv_2308_07678.inverseGaussian_prob_one_gt_half`,
  `Papers.arxiv_2308_07678.invGaussProbFn_min_gt_half` — strict lower bound `1 / 2` for `κ > 1`.

## Source correspondence

* `\label{d1}`: `invGaussProbFn`.
* `\label{2.2}`: `invGaussAuxFn`.
* `\label{d2}`: `invGaussDerivFactor`, `hasDerivAt_invGaussAuxFn`.
* `\label{2.3}`: `hasDerivAt_invGaussProbFn`.
* `\label{pro-4.1}` (Theorem 2.1): `sInf_inverseGaussian_prob_of_le_one`,
  `sInf_inverseGaussian_prob_of_gt_one`, and companion monotonicity/extremum results.
* Remark 2.2(i): `inverseGaussian_prob_gt_one_gt_self`, `inverseGaussian_prob_one_gt_half`,
  `invGaussProbFn_gt_half`, `invGaussProbFn_min_gt_half`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2308_07678

variable {μ lam κ x : ℝ}

/-! ### Core functions and probabilistic reduction -/

/-- The reduced inverse Gaussian probability function
`g_κ(x) = Φ(√(1 / κ) (κ - 1) x) + exp (2 x ^ 2) Φ(-√(1 / κ) (κ + 1) x)`, representing
`P(X ≤ κ E[X])` at `x = √(lam / μ)`. -/
def invGaussProbFn (κ x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (√(1 / κ) * (κ - 1) * x) +
    Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(√(1 / κ) * (κ + 1) * x))

/-- Defining equation for `invGaussProbFn`. -/
theorem invGaussProbFn_def (κ x : ℝ) :
    invGaussProbFn κ x =
      cdf (gaussianReal 0 1) (√(1 / κ) * (κ - 1) * x) +
        Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(√(1 / κ) * (κ + 1) * x)) := rfl

/-- The auxiliary function `h_κ(x)` determining the sign of the derivative of `invGaussProbFn κ`
on `(0, ∞)`. -/
def invGaussAuxFn (κ x : ℝ) : ℝ :=
  2 * (∫ t in Set.Ioi (√(1 / κ) * (κ + 1) * x), Real.exp (-(1 / 2) * t ^ 2)) -
    √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x

/-- Defining equation for `invGaussAuxFn`. -/
theorem invGaussAuxFn_def (κ x : ℝ) :
    invGaussAuxFn κ x =
      2 * (∫ t in Set.Ioi (√(1 / κ) * (κ + 1) * x), Real.exp (-(1 / 2) * t ^ 2)) -
        √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x := rfl

/-- The rational factor `1 / κ - κ + 1 / x ^ 2` governing the sign of the derivative of
`invGaussAuxFn κ` on `(0, ∞)`. -/
def invGaussDerivFactor (κ x : ℝ) : ℝ := 1 / κ - κ + 1 / x ^ 2

/-- Defining equation for `invGaussDerivFactor`. -/
theorem invGaussDerivFactor_def (κ x : ℝ) :
    invGaussDerivFactor κ x = 1 / κ - κ + 1 / x ^ 2 := rfl

/-- For positive parameters `μ`, `lam`, and `κ`, the cumulative distribution function of the
inverse Gaussian law at `κ` times its mean equals `invGaussProbFn κ √(lam / μ)`. -/
theorem inverseGaussian_prob_le_mul_expectation (hμ : 0 < μ) (hlam : 0 < lam) (hκ : 0 < κ) :
    cdf (inverseGaussianMeasure μ lam) (κ * ∫ y, y ∂inverseGaussianMeasure μ lam) =
      invGaussProbFn κ √(lam / μ) := by
  rw [integral_id_inverseGaussianMeasure hμ hlam,
    cdf_inverseGaussianMeasure_of_pos hμ hlam (mul_pos hκ hμ),
    invGaussProbFn_def]
  have hdiv : κ * μ / μ = κ := mul_div_cancel_right₀ κ hμ.ne'
  have hsqrt : √(lam / (κ * μ)) = √(1 / κ) * √(lam / μ) := by
    rw [show lam / (κ * μ) = (1 / κ) * (lam / μ) by ring,
      Real.sqrt_mul (div_nonneg zero_le_one hκ.le)]
  have hexp : 2 * lam / μ = 2 * √(lam / μ) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hlam.le hμ.le)]
    ring
  rw [hdiv, hsqrt, hexp,
    show √(1 / κ) * √(lam / μ) * (κ - 1) = √(1 / κ) * (κ - 1) * √(lam / μ) by ring,
    show √(1 / κ) * √(lam / μ) * (κ + 1) = √(1 / κ) * (κ + 1) * √(lam / μ) by ring]

/-- For any random variable `X` distributed as an inverse Gaussian law with positive parameters
`μ` and `lam`, and any `κ > 0`, `P(X ≤ κ E[X]) = invGaussProbFn κ √(lam / μ)`. -/
theorem hasLaw_inverseGaussian_prob_le_mul_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ lam κ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hκ : 0 < κ)
    (hX : HasLaw X (inverseGaussianMeasure μ lam) P) :
    P.real {ω | X ω ≤ κ * ∫ ω', X ω' ∂P} = invGaussProbFn κ √(lam / μ) := by
  have := isProbabilityMeasure_inverseGaussianMeasure hμ hlam
  rw [hX.integral_eq,
    hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ κ * ∫ y, y ∂inverseGaussianMeasure μ lam)
      measurableSet_Iic,
    Set.Iic_def, ← cdf_eq_real]
  exact inverseGaussian_prob_le_mul_expectation hμ hlam hκ

/-- For any `κ > 0`, the infimum of `P(X ≤ κ E[X])` over all inverse Gaussian laws with positive
parameters equals the infimum of `invGaussProbFn κ` over `(0, ∞)`. -/
theorem sInf_inverseGaussian_prob_eq_sInf_invGaussProbFn (hκ : 0 < κ) :
    sInf {p : ℝ | ∃ μ > 0, ∃ lam > 0,
      p = cdf (inverseGaussianMeasure μ lam) (κ * ∫ y, y ∂inverseGaussianMeasure μ lam)} =
      sInf (invGaussProbFn κ '' Set.Ioi 0) := by
  congr 1
  ext p
  constructor
  · rintro ⟨μ, hμ, lam, hlam, rfl⟩
    refine ⟨√(lam / μ), Real.sqrt_pos.mpr (div_pos hlam hμ), ?_⟩
    exact (inverseGaussian_prob_le_mul_expectation hμ hlam hκ).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨1, one_pos, x ^ 2, sq_pos_of_pos hx, ?_⟩
    rw [inverseGaussian_prob_le_mul_expectation one_pos (sq_pos_of_pos hx) hκ,
      div_one, Real.sqrt_sq hx.le]

/-! ### Tail integral identities and derivatives -/

private theorem integral_Ioi_exp_neg_half_sq (a : ℝ) :
    ∫ t in Set.Ioi a, Real.exp (-(1 / 2) * t ^ 2) =
      √(2 * Real.pi) * cdf (gaussianReal 0 1) (-a) := by
  have h := integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero a
  simp only [NNReal.coe_one, Real.sqrt_one, zero_sub, div_one] at h
  have hdens : ∀ t : ℝ,
      gaussianPDFReal 0 1 t = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2) := fun t ↦ by
    rw [gaussianPDFReal_zero_one]
    congr 2
    ring
  simp_rw [hdens, MeasureTheory.integral_const_mul] at h
  have hpos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [inv_mul_eq_iff_eq_mul₀ hpos.ne'] at h
  exact h

private theorem invGaussAuxFn_eq_cdf (κ x : ℝ) :
    invGaussAuxFn κ x =
      2 * √(2 * Real.pi) * cdf (gaussianReal 0 1) (-(√(1 / κ) * (κ + 1) * x)) -
        √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x := by
  rw [invGaussAuxFn_def, integral_Ioi_exp_neg_half_sq]
  ring

private theorem integral_Ioi_exp_neg_half_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi a, Real.exp (-(1 / 2) * t ^ 2) ≤ Real.exp (-(1 / 2) * a ^ 2) / a := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-(1 / 2) * t ^ 2)
  let f : ℝ → ℝ := fun t ↦ t * Real.exp (-(1 / 2) * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(1 / 2) * u ^ 2) (-t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (-(1 / 2)) using 1
      ring
    convert h1.exp.neg using 1
    ring
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ f t := fun t ht ↦
    mul_nonneg (ha.trans ht).le (Real.exp_pos _).le
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop (by norm_num)
    have hmul : Filter.Tendsto (fun t : ℝ ↦ -(1 / 2) * t ^ 2) Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, neg_mul] using
        tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    simpa [F] using (Real.tendsto_exp_atBot.comp hmul).neg
  have hint_f : IntegrableOn f (Set.Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hderiv t) hnonneg htend
  have hint_eq : ∫ t in Set.Ioi a, f t = Real.exp (-(1 / 2) * a ^ 2) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ hderiv t) hnonneg htend
    simpa [F] using h
  have hint_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2)) (Set.Ioi a) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hmono : ∫ t in Set.Ioi a, Real.exp (-(1 / 2) * t ^ 2) ≤
      ∫ t in Set.Ioi a, a⁻¹ * f t := by
    refine MeasureTheory.setIntegral_mono_on hint_g (hint_f.const_mul a⁻¹) measurableSet_Ioi
      fun t ht ↦ ?_
    have hle : 1 ≤ t / a := (one_le_div ha).mpr ht.le
    calc Real.exp (-(1 / 2) * t ^ 2)
        = 1 * Real.exp (-(1 / 2) * t ^ 2) := (one_mul _).symm
      _ ≤ (t / a) * Real.exp (-(1 / 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = a⁻¹ * f t := by simp only [f]; ring
  rw [MeasureTheory.integral_const_mul, hint_eq] at hmono
  simpa [div_eq_inv_mul] using hmono

/-- For `κ > 0` and `x > 0`, the derivative of `invGaussProbFn κ` at `x` is
`(2 * x * exp (2 * x ^ 2) / √(2 * π)) * invGaussAuxFn κ x`. -/
theorem hasDerivAt_invGaussProbFn (hκ : 0 < κ) (hx : 0 < x) :
    HasDerivAt (invGaussProbFn κ)
      (2 * x * Real.exp (2 * x ^ 2) / √(2 * Real.pi) * invGaussAuxFn κ x) x := by
  let c₁ : ℝ := √(1 / κ) * (κ - 1)
  let c₂ : ℝ := √(1 / κ) * (κ + 1)
  have h1 : HasDerivAt (fun y : ℝ ↦ cdf (gaussianReal 0 1) (c₁ * y))
      (gaussianPDFReal 0 1 (c₁ * x) * c₁) x := by
    simpa [Function.comp_def] using (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c₁ * x)).comp x
      ((hasDerivAt_id x).const_mul c₁)
  have h2_cdf : HasDerivAt (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-(c₂ * y)))
      (gaussianPDFReal 0 1 (-(c₂ * x)) * (-c₂)) x := by
    simpa [Function.comp_def] using (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-(c₂ * x))).comp x
      ((hasDerivAt_id x).const_mul c₂).neg
  have h2_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y ^ 2))
      (Real.exp (2 * x ^ 2) * (4 * x)) x := by
    convert ((hasDerivAt_pow 2 x).const_mul 2).exp using 1
    ring
  have hfn : invGaussProbFn κ =
      (fun y : ℝ ↦ cdf (gaussianReal 0 1) (c₁ * y)) +
        (fun y : ℝ ↦ Real.exp (2 * y ^ 2)) * (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-(c₂ * y))) :=
    funext fun y ↦ invGaussProbFn_def κ y
  have hsum : HasDerivAt (invGaussProbFn κ)
      (gaussianPDFReal 0 1 (c₁ * x) * c₁ +
        (Real.exp (2 * x ^ 2) * (4 * x) * cdf (gaussianReal 0 1) (-(c₂ * x)) +
          Real.exp (2 * x ^ 2) * (gaussianPDFReal 0 1 (-(c₂ * x)) * (-c₂)))) x := by
    rw [hfn]
    exact h1.add (h2_exp.mul h2_cdf)
  refine hsum.congr_deriv ?_
  rw [invGaussAuxFn_eq_cdf]
  simp only [gaussianPDFReal_zero_one]
  have hsq : √(1 / κ) ^ 2 = 1 / κ := Real.sq_sqrt (div_nonneg zero_le_one hκ.le)
  have hexp1 : -((c₁ * x) ^ 2 / 2) = -((κ - 1) ^ 2 / (2 * κ)) * x ^ 2 := by
    simp only [c₁]
    rw [mul_pow, mul_pow, hsq]
    field_simp
  have hexp2 : 2 * x ^ 2 + -((-(c₂ * x)) ^ 2 / 2) = -((κ - 1) ^ 2 / (2 * κ)) * x ^ 2 := by
    simp only [c₂]
    rw [neg_sq, mul_pow, mul_pow, hsq]
    field_simp
    ring
  have hexp3 : 2 * x ^ 2 + -((κ + 1) ^ 2 / (2 * κ)) * x ^ 2 =
      -((κ - 1) ^ 2 / (2 * κ)) * x ^ 2 := by
    field_simp
    ring
  have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-((c₁ * x) ^ 2 / 2)) * c₁ +
        (Real.exp (2 * x ^ 2) * (4 * x) * cdf (gaussianReal 0 1) (-(c₂ * x)) +
          Real.exp (2 * x ^ 2) *
            ((√(2 * Real.pi))⁻¹ * Real.exp (-((-(c₂ * x)) ^ 2 / 2)) * (-c₂)))
      = 4 * x * Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(c₂ * x)) +
          (√(2 * Real.pi))⁻¹ *
            (c₁ * Real.exp (-((c₁ * x) ^ 2 / 2)) -
              c₂ * (Real.exp (2 * x ^ 2) * Real.exp (-((-(c₂ * x)) ^ 2 / 2)))) := by ring
    _ = 4 * x * Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(c₂ * x)) +
          (√(2 * Real.pi))⁻¹ * (c₁ - c₂) * Real.exp (-((κ - 1) ^ 2 / (2 * κ)) * x ^ 2) := by
        rw [← Real.exp_add, hexp1, hexp2]
        ring
    _ = 4 * x * Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(c₂ * x)) -
          2 * x * Real.exp (2 * x ^ 2) / √(2 * Real.pi) *
            (√(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x) := by
        have hc : c₁ - c₂ = -2 * √(1 / κ) := by simp only [c₁, c₂]; ring
        rw [hc]
        have hmul_exp : Real.exp (2 * x ^ 2) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) =
            Real.exp (-((κ - 1) ^ 2 / (2 * κ)) * x ^ 2) := by
          rw [← Real.exp_add, hexp3]
        calc 4 * x * Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(c₂ * x)) +
              (√(2 * Real.pi))⁻¹ * (-2 * √(1 / κ)) *
                Real.exp (-((κ - 1) ^ 2 / (2 * κ)) * x ^ 2)
            = 4 * x * Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(c₂ * x)) -
                2 * √(1 / κ) / √(2 * Real.pi) *
                  (Real.exp (2 * x ^ 2) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2)) := by
              rw [hmul_exp]
              ring
          _ = _ := by
              field_simp
    _ = 2 * x * Real.exp (2 * x ^ 2) / √(2 * Real.pi) *
          (2 * √(2 * Real.pi) * cdf (gaussianReal 0 1) (-(√(1 / κ) * (κ + 1) * x)) -
            √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x) := by
        simp only [c₂]
        field_simp
        ring

/-- For `κ > 0` and `x > 0`, the derivative of `invGaussAuxFn κ` at `x` is
`√(1 / κ) * exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) * invGaussDerivFactor κ x`. -/
theorem hasDerivAt_invGaussAuxFn (hκ : 0 < κ) (hx : 0 < x) :
    HasDerivAt (invGaussAuxFn κ)
      (√(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) * invGaussDerivFactor κ x) x := by
  let c₂ : ℝ := √(1 / κ) * (κ + 1)
  let a : ℝ := (κ + 1) ^ 2 / (2 * κ)
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * √(2 * Real.pi) * cdf (gaussianReal 0 1) (-(c₂ * y)))
      (2 * √(2 * Real.pi) * (gaussianPDFReal 0 1 (-(c₂ * x)) * (-c₂))) x := by
    have hcdf : HasDerivAt (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-(c₂ * y)))
        (gaussianPDFReal 0 1 (-(c₂ * x)) * (-c₂)) x := by
      simpa [Function.comp_def] using (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-(c₂ * x))).comp
        x ((hasDerivAt_id x).const_mul c₂).neg
    simpa [Function.comp_def, mul_assoc] using hcdf.const_mul (2 * √(2 * Real.pi))
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y ^ 2))
      (Real.exp (-a * x ^ 2) * (-2 * a * x)) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-a)).exp using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ √(1 / κ) * Real.exp (-a * y ^ 2) / y)
      (√(1 / κ) * (Real.exp (-a * x ^ 2) * (-2 * a * x) * x⁻¹ +
        Real.exp (-a * x ^ 2) * (-(x ^ 2)⁻¹))) x := by
    simpa only [div_eq_mul_inv, Pi.mul_def, mul_assoc] using
      (hexp.mul (hasDerivAt_inv hx.ne')).const_mul √(1 / κ)
  have hfn : invGaussAuxFn κ =
      (fun y : ℝ ↦ 2 * √(2 * Real.pi) * cdf (gaussianReal 0 1) (-(c₂ * y))) -
        (fun y : ℝ ↦ √(1 / κ) * Real.exp (-a * y ^ 2) / y) :=
    funext fun y ↦ invGaussAuxFn_eq_cdf κ y
  have hsub : HasDerivAt (invGaussAuxFn κ)
      (2 * √(2 * Real.pi) * (gaussianPDFReal 0 1 (-(c₂ * x)) * (-c₂)) -
        √(1 / κ) * (Real.exp (-a * x ^ 2) * (-2 * a * x) * x⁻¹ +
          Real.exp (-a * x ^ 2) * (-(x ^ 2)⁻¹))) x := by
    rw [hfn]
    exact h1.sub h2
  refine hsub.congr_deriv ?_
  simp only [gaussianPDFReal_zero_one, invGaussDerivFactor_def]
  have hsq : √(1 / κ) ^ 2 = 1 / κ := Real.sq_sqrt (div_nonneg zero_le_one hκ.le)
  have hexp_eq : -((-(c₂ * x)) ^ 2 / 2) = -a * x ^ 2 := by
    simp only [c₂, a]
    rw [neg_sq, mul_pow, mul_pow, hsq]
    field_simp
  have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hexp_eq]
  simp only [c₂, a]
  field_simp
  ring

/-! ### Asymptotic behavior at `+∞` -/

private theorem tendsto_exp_mul_cdf_atTop (hκ : 0 < κ) :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(√(1 / κ) * (κ + 1) * x)))
      Filter.atTop (nhds 0) := by
  let c : ℝ := √(1 / κ) * (κ + 1)
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr (div_pos one_pos hκ)) (by positivity)
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hupper : Filter.Tendsto (fun x : ℝ ↦ (√(2 * Real.pi) * c)⁻¹ * x⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (√(2 * Real.pi) * c)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (cdf_nonneg _ _)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcx : 0 < c * x := mul_pos hc hx
  have hcdf : cdf (gaussianReal 0 1) (-(c * x)) =
      (√(2 * Real.pi))⁻¹ * ∫ t in Set.Ioi (c * x), Real.exp (-(1 / 2) * t ^ 2) := by
    rw [integral_Ioi_exp_neg_half_sq, inv_mul_cancel_left₀ hpi.ne']
  have hle1 : cdf (gaussianReal 0 1) (-(c * x)) ≤
      (√(2 * Real.pi))⁻¹ * (Real.exp (-(1 / 2) * (c * x) ^ 2) / (c * x)) := by
    rw [hcdf]
    exact mul_le_mul_of_nonneg_left (integral_Ioi_exp_neg_half_sq_le hcx)
      (inv_nonneg.mpr hpi.le)
  have hexp_prod : Real.exp (2 * x ^ 2) * Real.exp (-(1 / 2) * (c * x) ^ 2) =
      Real.exp (-((κ - 1) ^ 2 / (2 * κ)) * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    have hsq : √(1 / κ) ^ 2 = 1 / κ := Real.sq_sqrt (div_nonneg zero_le_one hκ.le)
    simp only [c]
    rw [mul_pow, mul_pow, hsq]
    field_simp
    ring
  have hexp_le : Real.exp (-((κ - 1) ^ 2 / (2 * κ)) * x ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    positivity
  calc Real.exp (2 * x ^ 2) * cdf (gaussianReal 0 1) (-(c * x))
      ≤ Real.exp (2 * x ^ 2) *
          ((√(2 * Real.pi))⁻¹ * (Real.exp (-(1 / 2) * (c * x) ^ 2) / (c * x))) :=
        mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
    _ = (Real.exp (2 * x ^ 2) * Real.exp (-(1 / 2) * (c * x) ^ 2)) *
          ((√(2 * Real.pi) * c)⁻¹ * x⁻¹) := by
        field_simp
    _ ≤ 1 * ((√(2 * Real.pi) * c)⁻¹ * x⁻¹) := by
        rw [hexp_prod]
        exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = (√(2 * Real.pi) * c)⁻¹ * x⁻¹ := one_mul _

private theorem tendsto_invGaussAuxFn_atTop (hκ : 0 < κ) :
    Filter.Tendsto (invGaussAuxFn κ) Filter.atTop (nhds 0) := by
  let c : ℝ := √(1 / κ) * (κ + 1)
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr (div_pos one_pos hκ)) (by positivity)
  have hbot : Filter.Tendsto (fun x : ℝ ↦ -(c * x)) Filter.atTop Filter.atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
  have h1 : Filter.Tendsto
      (fun x : ℝ ↦ 2 * √(2 * Real.pi) * cdf (gaussianReal 0 1) (-(c * x)))
      Filter.atTop (nhds 0) := by
    simpa using ((ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)).comp hbot).const_mul
      (2 * √(2 * Real.pi))
  have hexp : Filter.Tendsto
      (fun x : ℝ ↦ Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2))
      Filter.atTop (nhds 0) := by
    have ha : 0 < (κ + 1) ^ 2 / (2 * κ) := by positivity
    have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop (by norm_num)
    have hmul : Filter.Tendsto
        (fun x : ℝ ↦ -((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, neg_mul] using
        tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop ha)
    exact Real.tendsto_exp_atBot.comp hmul
  have h2 : Filter.Tendsto
      (fun x : ℝ ↦ √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x)
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (hexp.const_mul √(1 / κ)).mul tendsto_inv_atTop_zero
  simpa only [sub_zero] using (h1.sub h2).congr (fun x ↦ (invGaussAuxFn_eq_cdf κ x).symm)

/-! ### Case `0 < κ ≤ 1` -/

/-- When `0 < κ ≤ 1`, `invGaussProbFn κ` is strictly decreasing on `(0, ∞)`. -/
theorem invGaussProbFn_strictAntiOn_of_le_one (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    StrictAntiOn (invGaussProbFn κ) (Set.Ioi 0) := by
  have hdiff_aux : DifferentiableOn ℝ (invGaussAuxFn κ) (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_invGaussAuxFn hκ₀ hx).differentiableAt.differentiableWithinAt
  have hmono_aux : StrictMonoOn (invGaussAuxFn κ) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff_aux.continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_invGaussAuxFn hκ₀ hx).deriv]
    have hfac : 0 < invGaussDerivFactor κ x := by
      rw [invGaussDerivFactor_def]
      have h1 : κ ≤ 1 / κ := hκ₁.trans (one_le_one_div hκ₀ hκ₁)
      have h2 : 0 < 1 / x ^ 2 := div_pos one_pos (sq_pos_of_pos hx)
      linarith
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (div_pos one_pos hκ₀)) (Real.exp_pos _)) hfac
  have hneg_aux : ∀ x ∈ Set.Ioi 0, invGaussAuxFn κ x < 0 := by
    intro x hx
    have hx1 : x + 1 ∈ Set.Ioi 0 := by
      rw [Set.mem_Ioi] at hx ⊢
      linarith
    have hlt : invGaussAuxFn κ x < invGaussAuxFn κ (x + 1) :=
      hmono_aux hx hx1 (lt_add_one x)
    have hle : invGaussAuxFn κ (x + 1) ≤ 0 := by
      refine ge_of_tendsto (tendsto_invGaussAuxFn_atTop hκ₀) ?_
      filter_upwards [eventually_ge_atTop (x + 1)] with y hy
      have hy0 : y ∈ Set.Ioi 0 := by
        rw [Set.mem_Ioi] at hx1 ⊢
        linarith
      exact hmono_aux.monotoneOn hx1 hy0 hy
    exact hlt.trans_le hle
  have hdiff_prob : DifferentiableOn ℝ (invGaussProbFn κ) (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_invGaussProbFn hκ₀ hx).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hdiff_prob.continuousOn fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := hx
  rw [(hasDerivAt_invGaussProbFn hκ₀ hx0).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (hneg_aux x hx)

/-- When `0 < κ < 1`, `invGaussProbFn κ x` tends to `0` as `x → ∞`. -/
theorem invGaussProbFn_tendsto_atTop_of_lt_one (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    Filter.Tendsto (invGaussProbFn κ) Filter.atTop (nhds 0) := by
  have hpos : 0 < -(√(1 / κ) * (κ - 1)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (div_pos one_pos hκ₀)) (sub_neg.mpr hκ₁))
  have hbot : Filter.Tendsto (fun x : ℝ ↦ √(1 / κ) * (κ - 1) * x) Filter.atTop Filter.atBot := by
    simpa only [Function.comp_def, neg_mul, neg_neg, id_eq] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
  have h1 : Filter.Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) (√(1 / κ) * (κ - 1) * x))
      Filter.atTop (nhds 0) :=
    (ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)).comp hbot
  simpa only [add_zero] using
    (h1.add (tendsto_exp_mul_cdf_atTop hκ₀)).congr (fun x ↦ (invGaussProbFn_def κ x).symm)

/-- When `κ = 1`, `invGaussProbFn 1 x` tends to `1 / 2` as `x → ∞`. -/
theorem invGaussProbFn_tendsto_atTop_one :
    Filter.Tendsto (invGaussProbFn 1) Filter.atTop (nhds (1 / 2)) := by
  have h1 : Filter.Tendsto
      (fun x : ℝ ↦ cdf (gaussianReal 0 1) (√(1 / 1) * (1 - 1) * x))
      Filter.atTop (nhds (1 / 2)) := by
    simp only [sub_self, mul_zero, zero_mul, cdf_gaussianReal_self 0 one_ne_zero]
    exact tendsto_const_nhds
  simpa only [add_zero] using
    (h1.add (tendsto_exp_mul_cdf_atTop one_pos)).congr (fun x ↦ (invGaussProbFn_def 1 x).symm)

/-- When `0 < κ ≤ 1`, `invGaussProbFn κ x` tends to `if κ < 1 then 0 else 1 / 2` as `x → ∞`. -/
theorem invGaussProbFn_tendsto_atTop_of_le_one (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    Filter.Tendsto (invGaussProbFn κ) Filter.atTop (nhds (if κ < 1 then 0 else 1 / 2)) := by
  rcases eq_or_lt_of_le hκ₁ with rfl | hlt
  · simpa using invGaussProbFn_tendsto_atTop_one
  · simpa [hlt] using invGaussProbFn_tendsto_atTop_of_lt_one hκ₀ hlt

private theorem sInf_Ioi_eq_of_strictAntiOn_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hanti : StrictAntiOn f (Set.Ioi 0)) (htend : Filter.Tendsto f Filter.atTop (nhds L)) :
    sInf (f '' Set.Ioi 0) = L := by
  refine IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨f 1, 1, one_pos, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop x] with z hz
    exact hanti.antitoneOn hx (hx.trans_le hz) hz
  · intro b hb
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hb ⟨x, hx, rfl⟩

/-- When `0 < κ < 1`, the infimum of `invGaussProbFn κ` over `(0, ∞)` is `0`. -/
theorem sInf_invGaussProbFn_of_lt_one (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    sInf (invGaussProbFn κ '' Set.Ioi 0) = 0 :=
  sInf_Ioi_eq_of_strictAntiOn_of_tendsto (invGaussProbFn_strictAntiOn_of_le_one hκ₀ hκ₁.le)
    (invGaussProbFn_tendsto_atTop_of_lt_one hκ₀ hκ₁)

/-- When `κ = 1`, the infimum of `invGaussProbFn 1` over `(0, ∞)` is `1 / 2`. -/
theorem sInf_invGaussProbFn_one :
    sInf (invGaussProbFn 1 '' Set.Ioi 0) = 1 / 2 :=
  sInf_Ioi_eq_of_strictAntiOn_of_tendsto (invGaussProbFn_strictAntiOn_of_le_one one_pos le_rfl)
    invGaussProbFn_tendsto_atTop_one

/-- When `0 < κ ≤ 1`, the infimum of `invGaussProbFn κ` over `(0, ∞)` is
`if κ < 1 then 0 else 1 / 2`. -/
theorem sInf_invGaussProbFn_of_le_one (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    sInf (invGaussProbFn κ '' Set.Ioi 0) = if κ < 1 then 0 else 1 / 2 :=
  sInf_Ioi_eq_of_strictAntiOn_of_tendsto (invGaussProbFn_strictAntiOn_of_le_one hκ₀ hκ₁)
    (invGaussProbFn_tendsto_atTop_of_le_one hκ₀ hκ₁)

/-- When `0 < κ ≤ 1`, the infimum of `P(X ≤ κ E[X])` over all inverse Gaussian laws with positive
parameters is `0` if `κ < 1` and `1 / 2` if `κ = 1`. -/
theorem sInf_inverseGaussian_prob_of_le_one (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    sInf {p : ℝ | ∃ μ > 0, ∃ lam > 0,
      p = cdf (inverseGaussianMeasure μ lam) (κ * ∫ y, y ∂inverseGaussianMeasure μ lam)} =
      if κ < 1 then 0 else 1 / 2 := by
  rw [sInf_inverseGaussian_prob_eq_sInf_invGaussProbFn hκ₀,
    sInf_invGaussProbFn_of_le_one hκ₀ hκ₁]

/-! ### Case `κ > 1` -/

private theorem invGaussDerivFactor_eq_of_gt_one {κ x : ℝ} (hκ : 1 < κ) (hx : x ≠ 0) :
    invGaussDerivFactor κ x =
      (√(κ / (κ ^ 2 - 1)) ^ 2 - x ^ 2) / (x ^ 2 * √(κ / (κ ^ 2 - 1)) ^ 2) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ2 : 0 < κ ^ 2 - 1 := by nlinarith
  have hm2 : √(κ / (κ ^ 2 - 1)) ^ 2 = κ / (κ ^ 2 - 1) :=
    Real.sq_sqrt (div_nonneg hκ0.le hκ2.le)
  rw [invGaussDerivFactor_def, hm2]
  field_simp
  ring

private theorem invGaussAuxFn_strictMonoOn_Ioc {κ : ℝ} (hκ : 1 < κ) :
    StrictMonoOn (invGaussAuxFn κ) (Set.Ioc 0 √(κ / (κ ^ 2 - 1))) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ2 : 0 < κ ^ 2 - 1 := by nlinarith
  let m : ℝ := √(κ / (κ ^ 2 - 1))
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hκ0 hκ2)
  have hdiff : DifferentiableOn ℝ (invGaussAuxFn κ) (Set.Ioc 0 m) := fun x hx ↦
    (hasDerivAt_invGaussAuxFn hκ0 hx.1).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 m) hdiff.continuousOn fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_invGaussAuxFn hκ0 hx.1).deriv, invGaussDerivFactor_eq_of_gt_one hκ hx.1.ne']
  have hnum : 0 < m ^ 2 - x ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith [hx.1]) hx.2)
  have hden : 0 < x ^ 2 * m ^ 2 := mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_pos hm)
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (div_pos one_pos hκ0)) (Real.exp_pos _))
    (div_pos hnum hden)

private theorem invGaussAuxFn_strictAntiOn_Ici {κ : ℝ} (hκ : 1 < κ) :
    StrictAntiOn (invGaussAuxFn κ) (Set.Ici √(κ / (κ ^ 2 - 1))) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ2 : 0 < κ ^ 2 - 1 := by nlinarith
  let m : ℝ := √(κ / (κ ^ 2 - 1))
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hκ0 hκ2)
  have hdiff : DifferentiableOn ℝ (invGaussAuxFn κ) (Set.Ici m) := fun x hx ↦
    (hasDerivAt_invGaussAuxFn hκ0 (hm.trans_le hx)).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici m) hdiff.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hm.trans hx
  rw [(hasDerivAt_invGaussAuxFn hκ0 hx0).deriv, invGaussDerivFactor_eq_of_gt_one hκ hx0.ne']
  have hnum : m ^ 2 - x ^ 2 < 0 := sub_neg.mpr (sq_lt_sq' (by linarith) hx)
  have hden : 0 < x ^ 2 * m ^ 2 := mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hm)
  exact mul_neg_of_pos_of_neg
    (mul_pos (Real.sqrt_pos.mpr (div_pos one_pos hκ0)) (Real.exp_pos _))
    (div_neg_of_neg_of_pos hnum hden)

private theorem invGaussAuxFn_pos_of_ge {κ x : ℝ} (hκ : 1 < κ)
    (hx : √(κ / (κ ^ 2 - 1)) ≤ x) : 0 < invGaussAuxFn κ x := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hanti := invGaussAuxFn_strictAntiOn_Ici hκ
  have hx1 : √(κ / (κ ^ 2 - 1)) ≤ x + 1 := hx.trans (lt_add_one x).le
  have hlt : invGaussAuxFn κ (x + 1) < invGaussAuxFn κ x := hanti hx hx1 (lt_add_one x)
  have hle : 0 ≤ invGaussAuxFn κ (x + 1) := by
    refine le_of_tendsto (tendsto_invGaussAuxFn_atTop hκ0) ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hanti.antitoneOn hx1 (hx1.trans hy) hy
  exact hle.trans_lt hlt

private theorem exists_Ioo_invGaussAuxFn_neg {κ : ℝ} (hκ : 1 < κ) :
    ∃ x ∈ Set.Ioo 0 √(κ / (κ ^ 2 - 1)), invGaussAuxFn κ x < 0 := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ2 : 0 < κ ^ 2 - 1 := by nlinarith
  let m : ℝ := √(κ / (κ ^ 2 - 1))
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hκ0 hκ2)
  let c₀ : ℝ := 2 * √(2 * Real.pi)
  have hc₀ : 0 < c₀ := mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))
  let E : ℝ := √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)))
  have hE : 0 < E := mul_pos (Real.sqrt_pos.mpr (div_pos one_pos hκ0)) (Real.exp_pos _)
  let x : ℝ := min 1 (min (m / 2) (E / (2 * c₀)))
  have hx0 : 0 < x := lt_min zero_lt_one (lt_min (half_pos hm) (div_pos hE (mul_pos two_pos hc₀)))
  have hxm : x < m := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hm))
  have hx1 : x ≤ 1 := min_le_left _ _
  have hxc : x ≤ E / (2 * c₀) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x, ⟨hx0, hxm⟩, ?_⟩
  rw [invGaussAuxFn_eq_cdf]
  have hfirst : 2 * √(2 * Real.pi) * cdf (gaussianReal 0 1) (-(√(1 / κ) * (κ + 1) * x)) ≤ c₀ := by
    have hle : cdf (gaussianReal 0 1) (-(√(1 / κ) * (κ + 1) * x)) ≤ 1 :=
      cdf_le_one (gaussianReal 0 1) _
    simpa only [c₀, mul_one] using mul_le_mul_of_nonneg_left hle hc₀.le
  have hexp : Real.exp (-((κ + 1) ^ 2 / (2 * κ))) ≤
      Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) := by
    rw [Real.exp_le_exp]
    have hxsq : x ^ 2 ≤ 1 := by nlinarith
    have ha : 0 ≤ (κ + 1) ^ 2 / (2 * κ) := by positivity
    nlinarith
  have hsecond : 2 * c₀ ≤ √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x := by
    have h1 : 2 * c₀ ≤ E / x := (le_div_iff₀ hx0).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ (mul_pos two_pos hc₀)).mp hxc)
    have h2 : E / x ≤ √(1 / κ) * Real.exp (-((κ + 1) ^ 2 / (2 * κ)) * x ^ 2) / x := by
      refine div_le_div_of_nonneg_right ?_ hx0.le
      exact mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
    exact h1.trans h2
  linarith

/-- For `κ > 1`, `invGaussAuxFn κ` has a unique root in `(0, ∞)`. -/
theorem existsUnique_invGaussAuxFn_zero (hκ : 1 < κ) :
    ∃! x : ℝ, 0 < x ∧ invGaussAuxFn κ x = 0 := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  let m : ℝ := √(κ / (κ ^ 2 - 1))
  obtain ⟨x₁, hx₁, hx₁_neg⟩ := exists_Ioo_invGaussAuxFn_neg hκ
  have hm_pos : 0 < invGaussAuxFn κ m := invGaussAuxFn_pos_of_ge hκ le_rfl
  have hcont : ContinuousOn (invGaussAuxFn κ) (Set.Icc x₁ m) := by
    intro y hy
    exact (hasDerivAt_invGaussAuxFn hκ0 (hx₁.1.trans_le hy.1)).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (invGaussAuxFn κ x₁) (invGaussAuxFn κ m) :=
    ⟨hx₁_neg.le, hm_pos.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hx₁.2.le hcont hmem
  have hx₀_pos : 0 < x₀ := hx₁.1.trans_le hx₀_mem.1
  refine ⟨x₀, ⟨hx₀_pos, hx₀_eq⟩, ?_⟩
  rintro y ⟨hy_pos, hy_eq⟩
  have hy_lt : y < m := by
    by_contra hle
    push Not at hle
    exact (invGaussAuxFn_pos_of_ge hκ hle).ne' hy_eq
  exact (invGaussAuxFn_strictMonoOn_Ioc hκ).injOn ⟨hy_pos, hy_lt.le⟩
    ⟨hx₀_pos, hx₀_mem.2⟩ (hy_eq.trans hx₀_eq.symm)

/-- For `κ > 1`, the unique positive root `x₀(κ)` of `invGaussAuxFn κ`. -/
def invGaussMinPoint (κ : ℝ) : ℝ :=
  Classical.epsilon fun x ↦ 0 < x ∧ invGaussAuxFn κ x = 0

/-- For `κ > 1`, `invGaussMinPoint κ` is strictly positive. -/
theorem invGaussMinPoint_pos (hκ : 1 < κ) : 0 < invGaussMinPoint κ :=
  (Classical.epsilon_spec (existsUnique_invGaussAuxFn_zero hκ).exists).1

/-- For `κ > 1`, `invGaussMinPoint κ` vanishes under `invGaussAuxFn κ`. -/
theorem invGaussAuxFn_invGaussMinPoint (hκ : 1 < κ) :
    invGaussAuxFn κ (invGaussMinPoint κ) = 0 :=
  (Classical.epsilon_spec (existsUnique_invGaussAuxFn_zero hκ).exists).2

/-- For `κ > 1`, `invGaussMinPoint κ < √(κ / (κ ^ 2 - 1))`. -/
theorem invGaussMinPoint_lt (hκ : 1 < κ) :
    invGaussMinPoint κ < √(κ / (κ ^ 2 - 1)) := by
  by_contra hle
  push Not at hle
  exact (invGaussAuxFn_pos_of_ge hκ hle).ne' (invGaussAuxFn_invGaussMinPoint hκ)

/-- Any positive root of `invGaussAuxFn κ` equals `invGaussMinPoint κ`. -/
theorem invGaussMinPoint_unique (hκ : 1 < κ) (hx : 0 < x) (hzero : invGaussAuxFn κ x = 0) :
    x = invGaussMinPoint κ :=
  (existsUnique_invGaussAuxFn_zero hκ).unique ⟨hx, hzero⟩
    ⟨invGaussMinPoint_pos hκ, invGaussAuxFn_invGaussMinPoint hκ⟩

/-- When `κ > 1`, `invGaussProbFn κ` is strictly decreasing on `(0, invGaussMinPoint κ]`. -/
theorem invGaussProbFn_strictAntiOn_Ioc_of_gt_one (hκ : 1 < κ) :
    StrictAntiOn (invGaussProbFn κ) (Set.Ioc 0 (invGaussMinPoint κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  let x₀ : ℝ := invGaussMinPoint κ
  have hx₀_lt : x₀ < √(κ / (κ ^ 2 - 1)) := invGaussMinPoint_lt hκ
  have hdiff : DifferentiableOn ℝ (invGaussProbFn κ) (Set.Ioc 0 x₀) := fun x hx ↦
    (hasDerivAt_invGaussProbFn hκ0 hx.1).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀) hdiff.continuousOn fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hx0 : 0 < x := hx.1
  rw [(hasDerivAt_invGaussProbFn hκ0 hx0).deriv]
  have haux : invGaussAuxFn κ x < 0 := by
    have hlt := invGaussAuxFn_strictMonoOn_Ioc hκ
      ⟨hx.1, hx.2.le.trans hx₀_lt.le⟩
      ⟨invGaussMinPoint_pos hκ, hx₀_lt.le⟩
      hx.2
    rwa [invGaussAuxFn_invGaussMinPoint hκ] at hlt
  exact mul_neg_of_pos_of_neg (by positivity) haux

/-- When `κ > 1`, `invGaussProbFn κ` is strictly increasing on `[invGaussMinPoint κ, ∞)`. -/
theorem invGaussProbFn_strictMonoOn_Ici_of_gt_one (hκ : 1 < κ) :
    StrictMonoOn (invGaussProbFn κ) (Set.Ici (invGaussMinPoint κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  let x₀ : ℝ := invGaussMinPoint κ
  have hx₀_pos : 0 < x₀ := invGaussMinPoint_pos hκ
  have hx₀_lt : x₀ < √(κ / (κ ^ 2 - 1)) := invGaussMinPoint_lt hκ
  have hdiff : DifferentiableOn ℝ (invGaussProbFn κ) (Set.Ici x₀) := fun x hx ↦
    (hasDerivAt_invGaussProbFn hκ0 (hx₀_pos.trans_le hx)).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici x₀) hdiff.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx₀_pos.trans hx
  rw [(hasDerivAt_invGaussProbFn hκ0 hx0).deriv]
  have haux : 0 < invGaussAuxFn κ x := by
    rcases le_or_gt x √(κ / (κ ^ 2 - 1)) with hle | hgt
    · have hlt := invGaussAuxFn_strictMonoOn_Ioc hκ
        ⟨hx₀_pos, hx₀_lt.le⟩ ⟨hx0, hle⟩ hx
      rwa [invGaussAuxFn_invGaussMinPoint hκ] at hlt
    · exact invGaussAuxFn_pos_of_ge hκ hgt.le
  exact mul_pos (by positivity) haux

/-- When `κ > 1`, `invGaussProbFn κ` attains its global minimum on `(0, ∞)` at
`invGaussMinPoint κ`. -/
theorem isMinOn_invGaussProbFn (hκ : 1 < κ) :
    IsMinOn (invGaussProbFn κ) (Set.Ioi 0) (invGaussMinPoint κ) := by
  intro x hx
  rcases lt_trichotomy x (invGaussMinPoint κ) with hlt | rfl | hgt
  · exact (invGaussProbFn_strictAntiOn_Ioc_of_gt_one hκ ⟨hx, hlt.le⟩
      ⟨invGaussMinPoint_pos hκ, le_rfl⟩ hlt).le
  · exact le_rfl
  · exact (invGaussProbFn_strictMonoOn_Ici_of_gt_one hκ le_rfl hgt.le hgt).le

/-- When `κ > 1`, `invGaussMinPoint κ` is the strict global minimum of `invGaussProbFn κ` on
`(0, ∞)`. -/
theorem invGaussProbFn_min_lt (hκ : 1 < κ) (hx : 0 < x) (hne : x ≠ invGaussMinPoint κ) :
    invGaussProbFn κ (invGaussMinPoint κ) < invGaussProbFn κ x := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact invGaussProbFn_strictAntiOn_Ioc_of_gt_one hκ ⟨hx, hlt.le⟩
      ⟨invGaussMinPoint_pos hκ, le_rfl⟩ hlt
  · exact invGaussProbFn_strictMonoOn_Ici_of_gt_one hκ le_rfl hgt.le hgt

/-- When `κ > 1`, the infimum of `invGaussProbFn κ` over `(0, ∞)` is
`invGaussProbFn κ (invGaussMinPoint κ)`. -/
theorem sInf_invGaussProbFn_of_gt_one (hκ : 1 < κ) :
    sInf (invGaussProbFn κ '' Set.Ioi 0) = invGaussProbFn κ (invGaussMinPoint κ) := by
  refine IsLeast.csInf_eq ⟨⟨invGaussMinPoint κ, invGaussMinPoint_pos hκ, rfl⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact isMinOn_invGaussProbFn hκ hx

/-- When `κ > 1`, the infimum of `P(X ≤ κ E[X])` over all inverse Gaussian laws with positive
parameters is `invGaussProbFn κ (invGaussMinPoint κ)`. -/
theorem sInf_inverseGaussian_prob_of_gt_one (hκ : 1 < κ) :
    sInf {p : ℝ | ∃ μ > 0, ∃ lam > 0,
      p = cdf (inverseGaussianMeasure μ lam) (κ * ∫ y, y ∂inverseGaussianMeasure μ lam)} =
      invGaussProbFn κ (invGaussMinPoint κ) := by
  rw [sInf_inverseGaussian_prob_eq_sInf_invGaussProbFn (zero_lt_one.trans hκ),
    sInf_invGaussProbFn_of_gt_one hκ]

/-! ### Lower bound `1 / 2` for `κ ≥ 1` -/

/-- For `κ > 1` and positive parameters `μ`, `lam`, `P(X ≤ E[X]) < P(X ≤ κ E[X])`. -/
theorem inverseGaussian_prob_gt_one_gt_self (hκ : 1 < κ) (hμ : 0 < μ) (hlam : 0 < lam) :
    cdf (inverseGaussianMeasure μ lam) (∫ y, y ∂inverseGaussianMeasure μ lam) <
      cdf (inverseGaussianMeasure μ lam) (κ * ∫ y, y ∂inverseGaussianMeasure μ lam) := by
  rw [integral_id_inverseGaussianMeasure hμ hlam]
  exact strictMonoOn_cdf_inverseGaussianMeasure hμ hlam
    hμ.le (mul_pos (zero_lt_one.trans hκ) hμ).le (lt_mul_of_one_lt_left hμ hκ)

/-- For positive parameters `μ`, `lam`, `1 / 2 < P(X ≤ E[X])`. -/
theorem inverseGaussian_prob_one_gt_half (hμ : 0 < μ) (hlam : 0 < lam) :
    1 / 2 < cdf (inverseGaussianMeasure μ lam) (∫ y, y ∂inverseGaussianMeasure μ lam) := by
  have h1 : cdf (inverseGaussianMeasure μ lam) (∫ y, y ∂inverseGaussianMeasure μ lam) =
      invGaussProbFn 1 √(lam / μ) := by
    simpa only [one_mul] using inverseGaussian_prob_le_mul_expectation hμ hlam one_pos
  rw [h1]
  let x : ℝ := √(lam / μ)
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos hlam hμ)
  have hx1 : 0 < x + 1 := add_pos hx zero_lt_one
  have hanti := invGaussProbFn_strictAntiOn_of_le_one one_pos le_rfl
  have hlt : invGaussProbFn 1 (x + 1) < invGaussProbFn 1 x :=
    hanti hx hx1 (lt_add_one x)
  have hle : 1 / 2 ≤ invGaussProbFn 1 (x + 1) := by
    refine le_of_tendsto invGaussProbFn_tendsto_atTop_one ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hanti.antitoneOn hx1 (hx1.trans_le hy) hy
  exact hle.trans_lt hlt

/-- For `κ > 1` and `x > 0`, `1 / 2 < invGaussProbFn κ x`. -/
theorem invGaussProbFn_gt_half (hκ : 1 < κ) (hx : 0 < x) :
    1 / 2 < invGaussProbFn κ x := by
  have hlam : 0 < x ^ 2 := sq_pos_of_pos hx
  have hred : invGaussProbFn κ x =
      cdf (inverseGaussianMeasure 1 (x ^ 2)) (κ * ∫ y, y ∂inverseGaussianMeasure 1 (x ^ 2)) := by
    rw [inverseGaussian_prob_le_mul_expectation one_pos hlam (zero_lt_one.trans hκ),
      div_one, Real.sqrt_sq hx.le]
  rw [hred]
  exact (inverseGaussian_prob_one_gt_half one_pos hlam).trans
    (inverseGaussian_prob_gt_one_gt_self hκ one_pos hlam)

/-- For `κ > 1`, the minimum value `invGaussProbFn κ (invGaussMinPoint κ)` is strictly greater
than `1 / 2`. -/
theorem invGaussProbFn_min_gt_half (hκ : 1 < κ) :
    1 / 2 < invGaussProbFn κ (invGaussMinPoint κ) :=
  invGaussProbFn_gt_half hκ (invGaussMinPoint_pos hκ)

end Papers.arxiv_2308_07678
