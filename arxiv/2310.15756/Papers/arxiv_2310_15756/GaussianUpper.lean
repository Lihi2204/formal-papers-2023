module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longguang Li, "On the Low-SNR Asymptotic
   Capacity of Two Types of Optical Wireless Channels under Average-Intensity Constraints",
   arXiv:2310.15756 (v1), https://arxiv.org/abs/2310.15756v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15756/README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2310_15756.ChannelModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Duality Upper Bound for the Gaussian Optical Intensity Channel

Formalizes the duality-based capacity upper bound for the Gaussian optical intensity channel
under an average-intensity constraint, establishing capacity finiteness, an explicit non-asymptotic
capacity upper bound, and the low-SNR asymptotic upper bound
$\limsup_{\mathcal{E} \to 0^+}
\frac{\mathsf{C}_{\mathrm{G}}(\mathcal{E})}{\mathcal{E}\sqrt{\log(1/\mathcal{E})}}
\le \frac{1}{\sqrt{2}}$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_15756.gaussianAuxDensity`,
  `Papers.arxiv_2310_15756.gaussianAuxMeasure`,
  `Papers.arxiv_2310_15756.isProbabilityMeasure_gaussianAuxMeasure`: piecewise
  Gaussian–exponential auxiliary output density $r_t$ and probability measure $R_t$ for $t > 0$.
- `Papers.arxiv_2310_15756.integral_Iic_gaussianPDFReal_sub`,
  `Papers.arxiv_2310_15756.integral_Iic_sq_mul_gaussianPDFReal_sub`,
  `Papers.arxiv_2310_15756.integral_Ioi_gaussianPDFReal_sub`,
  `Papers.arxiv_2310_15756.integral_Ioi_sub_mul_gaussianPDFReal_sub`: truncated first and second
  Gaussian moments via the fundamental theorem of calculus on semi-infinite intervals.
- `Papers.arxiv_2310_15756.klDiv_gaussianOpticalKernel_gaussianAuxMeasure_ne_top`,
  `Papers.arxiv_2310_15756.toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure`,
  `Papers.arxiv_2310_15756.toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure_le`: finiteness,
  exact formula, and pointwise linear upper bound in $x \ge 0$ for
  $D(W(\cdot \mid x) \Vert R_t)$.
- `Papers.arxiv_2310_15756.channelMutualInfo_gaussianOpticalKernel_ne_top`,
  `Papers.arxiv_2310_15756.bddAbove_gaussianChannelCapacity`,
  `Papers.arxiv_2310_15756.gaussianChannelCapacity_le_of_pos`,
  `Papers.arxiv_2310_15756.limsup_gaussianChannelCapacity_div_le_of_gt`,
  `Papers.arxiv_2310_15756.limsup_gaussianChannelCapacity_div_le`: finiteness of mutual
  information and capacity, non-asymptotic capacity upper bound, and low-SNR `limsup` capacity upper
  bound.

## Source correspondence

In `TwoOpticalChannels.tex` (`arXiv:2310.15756v1`):

- Section `\label{secteq11}`, auxiliary distribution $R(y)$:
  `gaussianAuxDensity`, `gaussianAuxMeasure`, `isProbabilityMeasure_gaussianAuxMeasure`.
- Section `\label{secteq11}`, truncated Gaussian moments and KL divergence evaluation/bound
  (`eq:firstsecond`–`eq:finaexp`):
  `integral_Iic_gaussianPDFReal_sub`, `integral_Iic_sq_mul_gaussianPDFReal_sub`,
  `integral_Ioi_gaussianPDFReal_sub`, `integral_Ioi_sub_mul_gaussianPDFReal_sub`,
  `klDiv_gaussianOpticalKernel_gaussianAuxMeasure_ne_top`,
  `toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure`,
  `toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure_le`.
- Section `\label{secteq11}`, non-asymptotic capacity upper bound (`eq:finaexp3`) and low-SNR
  asymptotic upper bound (`eq:11`):
  `channelMutualInfo_gaussianOpticalKernel_ne_top`, `bddAbove_gaussianChannelCapacity`,
  `gaussianChannelCapacity_le_of_pos`, `limsup_gaussianChannelCapacity_div_le_of_gt`,
  `limsup_gaussianChannelCapacity_div_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_15756

/-! ### Auxiliary output density and probability measure -/

section AuxiliaryOutputDistribution

/-- Piecewise Gaussian–exponential auxiliary output density `r_t` parameterized by `t > 0`. -/
def gaussianAuxDensity (t y : ℝ) : ℝ :=
  if y ≤ t then
    (1 - Real.exp (-(t ^ 2 / 2))) / gaussianQ (-t) * gaussianPDFReal 0 1 y
  else
    Real.exp (-(t ^ 2 / 2)) * Real.exp (-(y - t))

/-- Definitional unfolding of `gaussianAuxDensity`. -/
theorem gaussianAuxDensity_def (t y : ℝ) :
    gaussianAuxDensity t y =
      if y ≤ t then
        (1 - Real.exp (-(t ^ 2 / 2))) / gaussianQ (-t) * gaussianPDFReal 0 1 y
      else
        Real.exp (-(t ^ 2 / 2)) * Real.exp (-(y - t)) :=
  rfl

/-- Evaluation of `gaussianAuxDensity t y` on the Gaussian branch `y ≤ t`. -/
@[simp, grind =]
theorem gaussianAuxDensity_of_le {t y : ℝ} (hy : y ≤ t) :
    gaussianAuxDensity t y =
      (1 - Real.exp (-(t ^ 2 / 2))) / gaussianQ (-t) * gaussianPDFReal 0 1 y :=
  ite_eq_left hy

/-- Evaluation of `gaussianAuxDensity t y` on the exponential tail branch `t < y`. -/
@[simp, grind =]
theorem gaussianAuxDensity_of_gt {t y : ℝ} (hy : t < y) :
    gaussianAuxDensity t y = Real.exp (-(t ^ 2 / 2)) * Real.exp (-(y - t)) :=
  ite_eq_right (not_le.mpr hy)

/-- For every `t : ℝ`, `gaussianAuxDensity t` is Borel measurable. -/
@[fun_prop]
theorem measurable_gaussianAuxDensity (t : ℝ) : Measurable (gaussianAuxDensity t) := by
  refine Measurable.ite measurableSet_Iic ?_ ?_ <;> fun_prop

/-- For `0 < t`, `gaussianAuxDensity t y` is strictly positive everywhere on `ℝ`. -/
theorem gaussianAuxDensity_pos {t : ℝ} (ht : 0 < t) (y : ℝ) :
    0 < gaussianAuxDensity t y := by
  by_cases hy : y ≤ t
  · rw [gaussianAuxDensity_of_le hy]
    have hbeta : Real.exp (-(t ^ 2 / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
    have hnum : 0 < 1 - Real.exp (-(t ^ 2 / 2)) := sub_pos.mpr hbeta
    have hq : 0 < gaussianQ (-t) := gaussianQ_pos (-t)
    have hphi : 0 < gaussianPDFReal 0 1 y := gaussianPDFReal_pos 0 1 y one_ne_zero
    positivity
  · push Not at hy
    rw [gaussianAuxDensity_of_gt hy]
    positivity

/-- For `0 < t`, `gaussianAuxDensity t y` is nonnegative everywhere on `ℝ`. -/
theorem gaussianAuxDensity_nonneg {t : ℝ} (ht : 0 < t) (y : ℝ) :
    0 ≤ gaussianAuxDensity t y :=
  (gaussianAuxDensity_pos ht y).le

/-- Auxiliary output measure `R_t` on `ℝ` with Lebesgue density `gaussianAuxDensity t`. -/
def gaussianAuxMeasure (t : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianAuxDensity t y))

/-- Definitional unfolding of `gaussianAuxMeasure`. -/
theorem gaussianAuxMeasure_def (t : ℝ) :
    gaussianAuxMeasure t =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianAuxDensity t y)) :=
  rfl

/-- Evaluation of `gaussianAuxMeasure t` on a set `s : Set ℝ`. -/
@[simp, grind =]
theorem gaussianAuxMeasure_apply (t : ℝ) (s : Set ℝ) :
    gaussianAuxMeasure t s = ∫⁻ y in s, ENNReal.ofReal (gaussianAuxDensity t y) := by
  rw [gaussianAuxMeasure_def, withDensity_apply' _ s]

end AuxiliaryOutputDistribution

/-! ### Truncated Gaussian moments and exponential tail integral -/

section TruncatedGaussianMoments

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hpow : Tendsto (fun y : ℝ ↦ y ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have h1 : Tendsto (fun y : ℝ ↦ -(y ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hpow.atTop_div_const zero_lt_two)
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * π))⁻¹
  rw [mul_zero] at h2
  exact h2.congr fun y ↦ (TauCeti.Probability.gaussianPDFReal_zero_one y).symm

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have h := tendsto_gaussianPDFReal_zero_one_atTop.comp tendsto_neg_atBot_atTop
  exact h.congr fun y ↦ TauCeti.Probability.gaussianPDFReal_zero_neg 1 y

/-- Truncated zeroth moment on `(-∞, t]` of a unit-variance Gaussian centered at `x`:
`∫ y in Set.Iic t, gaussianPDFReal 0 1 (y - x) = gaussianQ (x - t)`. -/
theorem integral_Iic_gaussianPDFReal_sub (x t : ℝ) :
    ∫ y in Set.Iic t, gaussianPDFReal 0 1 (y - x) = gaussianQ (x - t) := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ gaussianQ (x - u))
      (gaussianPDFReal 0 1 (y - x)) y := by
    intro y
    have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) y := (hasDerivAt_id y).const_sub x
    refine ((hasDerivAt_gaussianQ (x - y)).comp y hsub).congr_deriv ?_
    have hsym : gaussianPDFReal 0 1 (x - y) = gaussianPDFReal 0 1 (y - x) := by
      simpa [neg_sub] using TauCeti.Probability.gaussianPDFReal_zero_neg 1 (y - x)
    rw [hsym]
    ring
  have hbot_sub : Tendsto (fun u : ℝ ↦ x - u) atBot atTop := by
    simpa [sub_eq_add_neg, add_comm] using
      tendsto_atTop_add_const_right (f := fun u : ℝ ↦ -u) (l := atBot) x tendsto_neg_atBot_atTop
  have htend : Tendsto (fun u : ℝ ↦ gaussianQ (x - u)) atBot (𝓝 0) :=
    tendsto_gaussianQ_atTop.comp hbot_sub
  have hint : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - x)) := by
    simpa [gaussianPDFReal_sub] using integrable_gaussianPDFReal x 1
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := t) (fun y _ ↦ hderiv y)
    hint.integrableOn htend
  simpa only [sub_zero] using hftc

/-- Truncated second moment on `(-∞, t]` of a unit-variance Gaussian centered at `x`:
`∫ y in Set.Iic t, y ^ 2 * gaussianPDFReal 0 1 (y - x) =
  (1 + x ^ 2) * gaussianQ (x - t) - (x + t) * gaussianPDFReal 0 1 (x - t)`. -/
theorem integral_Iic_sq_mul_gaussianPDFReal_sub (x t : ℝ) :
    ∫ y in Set.Iic t, y ^ 2 * gaussianPDFReal 0 1 (y - x) =
      (1 + x ^ 2) * gaussianQ (x - t) - (x + t) * gaussianPDFReal 0 1 (x - t) := by
  let F : ℝ → ℝ := fun u ↦
    (1 + x ^ 2) * gaussianQ (x - u) - (u + x) * gaussianPDFReal 0 1 (u - x)
  have hderiv : ∀ y : ℝ, HasDerivAt F (y ^ 2 * gaussianPDFReal 0 1 (y - x)) y := by
    intro y
    have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) y := (hasDerivAt_id y).const_sub x
    have hsub' : HasDerivAt (fun u : ℝ ↦ u - x) 1 y := (hasDerivAt_id y).sub_const x
    have hq := (HasDerivAt.comp y (hasDerivAt_gaussianQ (x - y)) hsub).const_mul (1 + x ^ 2)
    have hlin : HasDerivAt (fun u : ℝ ↦ u + x) 1 y := (hasDerivAt_id y).add_const x
    have hphi :=
      HasDerivAt.comp y (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (y - x)) hsub'
    refine (hq.sub (hlin.mul hphi)).congr_deriv ?_
    have hsym : gaussianPDFReal 0 1 (x - y) = gaussianPDFReal 0 1 (y - x) := by
      simpa [neg_sub] using TauCeti.Probability.gaussianPDFReal_zero_neg 1 (y - x)
    dsimp only [Function.comp_apply]
    simp only [sub_zero, NNReal.coe_one, div_one, one_mul, mul_one, hsym]
    ring
  have htend : Tendsto F atBot (𝓝 0) := by
    have hbot : Tendsto (fun u : ℝ ↦ u - x) atBot atBot := by
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_right (f := fun u : ℝ ↦ u) (l := atBot) (-x) tendsto_id
    have hbot_sub : Tendsto (fun u : ℝ ↦ x - u) atBot atTop := by
      simpa [sub_eq_add_neg, add_comm] using
        tendsto_atTop_add_const_right (f := fun u : ℝ ↦ -u) (l := atBot) x tendsto_neg_atBot_atTop
    have h1 : Tendsto (fun u : ℝ ↦ (1 + x ^ 2) * gaussianQ (x - u)) atBot (𝓝 0) := by
      simpa using (tendsto_gaussianQ_atTop.comp hbot_sub).const_mul (1 + x ^ 2)
    have hmul_phi : Tendsto (fun u : ℝ ↦ (u - x) * gaussianPDFReal 0 1 (u - x)) atBot (𝓝 0) :=
      (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atBot_le_cocompact).comp hbot
    have hphi_bot : Tendsto (fun u : ℝ ↦ gaussianPDFReal 0 1 (u - x)) atBot (𝓝 0) :=
      tendsto_gaussianPDFReal_zero_one_atBot.comp hbot
    have h2 : Tendsto (fun u : ℝ ↦ (u + x) * gaussianPDFReal 0 1 (u - x)) atBot (𝓝 0) := by
      have hsum := hmul_phi.add (hphi_bot.const_mul (2 * x))
      rw [mul_zero, add_zero] at hsum
      refine hsum.congr fun u ↦ ?_
      ring
    simpa [F] using h1.sub h2
  have hint : Integrable (fun y : ℝ ↦ y ^ 2 * gaussianPDFReal 0 1 (y - x)) := by
    have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal x 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at hsq
    refine hsq.congr (ae_of_all _ fun y ↦ ?_)
    simp [gaussianPDFReal_sub, mul_comm]
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := t) (fun y _ ↦ hderiv y)
    hint.integrableOn htend
  have hsym : gaussianPDFReal 0 1 (t - x) = gaussianPDFReal 0 1 (x - t) := by
    simpa [neg_sub] using TauCeti.Probability.gaussianPDFReal_zero_neg 1 (x - t)
  rw [hftc, sub_zero]
  dsimp only [F]
  rw [hsym]
  ring

/-- Truncated zeroth moment on `(t, ∞)` of a unit-variance Gaussian centered at `x`:
`∫ y in Set.Ioi t, gaussianPDFReal 0 1 (y - x) = gaussianQ (t - x)`. -/
theorem integral_Ioi_gaussianPDFReal_sub (x t : ℝ) :
    ∫ y in Set.Ioi t, gaussianPDFReal 0 1 (y - x) = gaussianQ (t - x) := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ -gaussianQ (u - x))
      (gaussianPDFReal 0 1 (y - x)) y := by
    intro y
    have hsub : HasDerivAt (fun u : ℝ ↦ u - x) 1 y := (hasDerivAt_id y).sub_const x
    refine ((HasDerivAt.comp y (hasDerivAt_gaussianQ (y - x)) hsub).neg).congr_deriv ?_
    ring
  have htop : Tendsto (fun u : ℝ ↦ u - x) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (f := fun u : ℝ ↦ u) (l := atTop) (-x) tendsto_id
  have htend : Tendsto (fun u : ℝ ↦ -gaussianQ (u - x)) atTop (𝓝 0) := by
    simpa using (tendsto_gaussianQ_atTop.comp htop).neg
  have hint : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - x)) := by
    simpa [gaussianPDFReal_sub] using integrable_gaussianPDFReal x 1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun y _ ↦ hderiv y)
    hint.integrableOn htend
  rw [hftc, zero_sub, neg_neg]

/-- Truncated shifted first moment on `(t, ∞)` of a unit-variance Gaussian centered at `x`:
`∫ y in Set.Ioi t, (y - t) * gaussianPDFReal 0 1 (y - x) =
  (x - t) * gaussianQ (t - x) + gaussianPDFReal 0 1 (t - x)`. -/
theorem integral_Ioi_sub_mul_gaussianPDFReal_sub (x t : ℝ) :
    ∫ y in Set.Ioi t, (y - t) * gaussianPDFReal 0 1 (y - x) =
      (x - t) * gaussianQ (t - x) + gaussianPDFReal 0 1 (t - x) := by
  let F : ℝ → ℝ := fun u ↦
    -gaussianPDFReal 0 1 (u - x) - (x - t) * gaussianQ (u - x)
  have hderiv : ∀ y : ℝ, HasDerivAt F ((y - t) * gaussianPDFReal 0 1 (y - x)) y := by
    intro y
    have hsub : HasDerivAt (fun u : ℝ ↦ u - x) 1 y := (hasDerivAt_id y).sub_const x
    have hphi :=
      (HasDerivAt.comp y (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (y - x)) hsub).neg
    have hq := (HasDerivAt.comp y (hasDerivAt_gaussianQ (y - x)) hsub).const_mul (x - t)
    refine (hphi.sub hq).congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one, mul_one]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have htop : Tendsto (fun u : ℝ ↦ u - x) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right (f := fun u : ℝ ↦ u) (l := atTop) (-x) tendsto_id
    have h1 : Tendsto (fun u : ℝ ↦ -gaussianPDFReal 0 1 (u - x)) atTop (𝓝 0) := by
      simpa using (tendsto_gaussianPDFReal_zero_one_atTop.comp htop).neg
    have h2 : Tendsto (fun u : ℝ ↦ (x - t) * gaussianQ (u - x)) atTop (𝓝 0) := by
      simpa using (tendsto_gaussianQ_atTop.comp htop).const_mul (x - t)
    simpa [F] using h1.sub h2
  have hint : Integrable (fun y : ℝ ↦ (y - t) * gaussianPDFReal 0 1 (y - x)) := by
    have hid : Integrable (fun y : ℝ ↦ y - t) (gaussianReal x 1) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const t)
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at hid
    refine hid.congr (ae_of_all _ fun y ↦ ?_)
    simp [gaussianPDFReal_sub, mul_comm]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun y _ ↦ hderiv y)
    hint.integrableOn htend
  rw [hftc, zero_sub]
  dsimp only [F]
  ring

private lemma integrableOn_and_integral_Ioi_exp_neg_sub (t : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(y - t))) (Set.Ioi t) ∧
      ∫ y in Set.Ioi t, Real.exp (-(y - t)) = 1 := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ -Real.exp (-(u - t)))
      (Real.exp (-(y - t))) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u - t)) (-1) y := ((hasDerivAt_id y).sub_const t).neg
    refine (h1.exp).neg.congr_deriv ?_
    ring
  have hnonneg : ∀ y ∈ Set.Ioi t, 0 ≤ Real.exp (-(y - t)) :=
    fun y _ ↦ (Real.exp_pos _).le
  have htend : Tendsto (fun u : ℝ ↦ -Real.exp (-(u - t))) atTop (𝓝 0) := by
    have htop : Tendsto (fun u : ℝ ↦ u - t) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right (f := fun u : ℝ ↦ u) (l := atTop) (-t) tendsto_id
    have h1 : Tendsto (fun u : ℝ ↦ -(u - t)) atTop atBot := tendsto_neg_atTop_atBot.comp htop
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun y _ ↦ hderiv y) hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ ↦ hderiv y) hnonneg htend]
  simp

/-- For every `0 < t`, `gaussianAuxMeasure t` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gaussianAuxMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (gaussianAuxMeasure t) := by
  let c : ℝ := (1 - Real.exp (-(t ^ 2 / 2))) / gaussianQ (-t)
  have hint_Iic : IntegrableOn (gaussianAuxDensity t) (Set.Iic t) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ c * gaussianPDFReal 0 1 y) (Set.Iic t) :=
      ((integrable_gaussianPDFReal 0 1).const_mul c).integrableOn
    exact h1.congr_fun (fun y hy ↦ (gaussianAuxDensity_of_le hy).symm) measurableSet_Iic
  have hval_Iic : ∫ y in Set.Iic t, gaussianAuxDensity t y = 1 - Real.exp (-(t ^ 2 / 2)) := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ gaussianAuxDensity_of_le hy),
      integral_const_mul]
    have hq : ∫ y in Set.Iic t, gaussianPDFReal 0 1 y = gaussianQ (-t) := by
      simpa using integral_Iic_gaussianPDFReal_sub 0 t
    rw [hq]
    exact div_mul_cancel₀ _ (gaussianQ_ne_zero (-t))
  obtain ⟨hexp_int, hexp_val⟩ := integrableOn_and_integral_Ioi_exp_neg_sub t
  have hint_Ioi : IntegrableOn (gaussianAuxDensity t) (Set.Ioi t) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(t ^ 2 / 2)) * Real.exp (-(y - t)))
        (Set.Ioi t) :=
      hexp_int.const_mul (Real.exp (-(t ^ 2 / 2)))
    exact h1.congr_fun (fun y hy ↦ (gaussianAuxDensity_of_gt hy).symm) measurableSet_Ioi
  have hval_Ioi : ∫ y in Set.Ioi t, gaussianAuxDensity t y = Real.exp (-(t ^ 2 / 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ gaussianAuxDensity_of_gt hy),
      integral_const_mul, hexp_val, mul_one]
  have hunion : Set.Iic t ∪ Set.Ioi t = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic t) (Set.Ioi t) := Set.Iic_disjoint_Ioi le_rfl
  have hint : Integrable (gaussianAuxDensity t) := by
    rw [← integrableOn_univ, ← hunion]
    exact hint_Iic.union hint_Ioi
  have hint_eq : ∫ y, gaussianAuxDensity t y = 1 := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi hint_Iic hint_Ioi, hval_Iic, hval_Ioi,
      sub_add_cancel]
  refine ⟨?_⟩
  rw [gaussianAuxMeasure_apply t Set.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (gaussianAuxDensity_nonneg ht)),
    hint_eq, ENNReal.ofReal_one]

end TruncatedGaussianMoments

/-! ### Kullback–Leibler divergence evaluation and pointwise linear bound -/

section KLPointwiseBound

private def gaussianAuxLLR (t x y : ℝ) : ℝ :=
  Real.log (gaussianPDFReal 0 1 (y - x)) - Real.log (gaussianAuxDensity t y)

private lemma gaussianAuxLLR_eq_add (t x y : ℝ) :
    gaussianAuxLLR t x y =
      Real.log (gaussianPDFReal 0 1 (y - x)) + (-Real.log (gaussianAuxDensity t y)) :=
  sub_eq_add_neg _ _

private lemma neg_log_gaussianAuxDensity_of_le {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : y ≤ t) :
    -Real.log (gaussianAuxDensity t y) =
      -Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t))) +
        y ^ 2 / 2 := by
  have hbeta : Real.exp (-(t ^ 2 / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have h1mb : 0 < 1 - Real.exp (-(t ^ 2 / 2)) := sub_pos.mpr hbeta
  have hq : 0 < gaussianQ (-t) := gaussianQ_pos (-t)
  have hsq : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < (1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t)) := by
    positivity
  have hdens : gaussianAuxDensity t y =
      ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t))) *
        Real.exp (-(y ^ 2 / 2)) := by
    rw [gaussianAuxDensity_of_le hy, TauCeti.Probability.gaussianPDFReal_zero_one]
    ring
  rw [hdens, Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma neg_log_gaussianAuxDensity_of_gt {t y : ℝ} (hy : t < y) :
    -Real.log (gaussianAuxDensity t y) = t ^ 2 / 2 + (y - t) := by
  rw [gaussianAuxDensity_of_gt hy, ← Real.exp_add, Real.log_exp]
  ring

private lemma log_gaussianPDFReal_sub_eq (z : ℝ) :
    Real.log (gaussianPDFReal 0 1 z) = -Real.log (Real.sqrt (2 * π)) - z ^ 2 / 2 := by
  have hsq : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.log_mul (inv_pos.mpr hsq).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

private lemma setIntegral_gaussianReal_one (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (g : ℝ → ℝ) :
    ∫ y in s, g y ∂(gaussianReal x 1) =
      ∫ y in s, gaussianPDFReal 0 1 (y - x) * g y := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfn : (fun y : ℝ ↦ gaussianPDFReal x 1 y • s.indicator g y) =
      s.indicator (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - x) * g y) := by
    ext y
    by_cases hy : y ∈ s <;> simp [hy, gaussianPDFReal_sub]
  rw [hfn, integral_indicator hs]

private lemma gaussianReal_one_absolutelyContinuous_gaussianAuxMeasure {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    gaussianReal x 1 ≪ gaussianAuxMeasure t := by
  have hac₂ : volume ≪ gaussianAuxMeasure t :=
    absolutelyContinuous_withDensity_ofReal (measurable_gaussianAuxDensity t).aemeasurable
      (ae_of_all _ (gaussianAuxDensity_pos ht))
  exact (gaussianReal_absolutelyContinuous x one_ne_zero).trans hac₂

private lemma llr_gaussianReal_one_gaussianAuxMeasure_ae {t : ℝ} (ht : 0 < t) (x : ℝ) :
    llr (gaussianReal x 1) (gaussianAuxMeasure t) =ᵐ[gaussianReal x 1]
      gaussianAuxLLR t x := by
  have : IsProbabilityMeasure (gaussianAuxMeasure t) :=
    isProbabilityMeasure_gaussianAuxMeasure ht
  refine (gaussianReal_absolutelyContinuous x one_ne_zero).ae_le ?_
  have hac₂ : volume ≪ gaussianAuxMeasure t :=
    absolutelyContinuous_withDensity_ofReal (measurable_gaussianAuxDensity t).aemeasurable
      (ae_of_all _ (gaussianAuxDensity_pos ht))
  have hdiv : (gaussianReal x 1).rnDeriv (gaussianAuxMeasure t) =ᵐ[volume]
      fun y ↦ (gaussianReal x 1).rnDeriv volume y / (gaussianAuxMeasure t).rnDeriv volume y :=
    hac₂.ae_le (Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous x one_ne_zero)
      (withDensity_absolutelyContinuous _ _))
  have haux : (gaussianAuxMeasure t).rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (gaussianAuxDensity t y) :=
    Measure.rnDeriv_withDensity _ (measurable_gaussianAuxDensity t).ennreal_ofReal
  filter_upwards [hdiv, rnDeriv_gaussianReal x 1, haux] with y hy h1 h2
  have hphi_pos : 0 < gaussianPDFReal 0 1 (y - x) :=
    gaussianPDFReal_pos 0 1 (y - x) one_ne_zero
  have hdens_pos : 0 < gaussianAuxDensity t y := gaussianAuxDensity_pos ht y
  change Real.log ((gaussianReal x 1).rnDeriv (gaussianAuxMeasure t) y).toReal =
    gaussianAuxLLR t x y
  rw [hy, h1, h2, ENNReal.toReal_div, toReal_gaussianPDF,
    ENNReal.toReal_ofReal hdens_pos.le]
  have hsub : gaussianPDFReal x 1 y = gaussianPDFReal 0 1 (y - x) := by
    simpa using (gaussianPDFReal_sub (μ := 0) (v := 1) y x).symm
  rw [hsub, Real.log_div hphi_pos.ne' hdens_pos.ne', gaussianAuxLLR]

private lemma integrable_neg_log_gaussianAuxDensity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ -Real.log (gaussianAuxDensity t y)) (gaussianReal x 1) := by
  let c : ℝ :=
    -Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t)))
  have hIic : IntegrableOn (fun y : ℝ ↦ -Real.log (gaussianAuxDensity t y)) (Set.Iic t)
      (gaussianReal x 1) := by
    have h1 : Integrable (fun y : ℝ ↦ c + y ^ 2 / 2) (gaussianReal x 1) :=
      (integrable_const c).add ((memLp_id_gaussianReal 2).integrable_sq.div_const 2)
    exact h1.integrableOn.congr_fun
      (fun y hy ↦ (neg_log_gaussianAuxDensity_of_le ht hy).symm) measurableSet_Iic
  have hIoi : IntegrableOn (fun y : ℝ ↦ -Real.log (gaussianAuxDensity t y)) (Set.Ioi t)
      (gaussianReal x 1) := by
    have h1 : Integrable (fun y : ℝ ↦ t ^ 2 / 2 + (y - t)) (gaussianReal x 1) :=
      (integrable_const _).add (((memLp_id_gaussianReal 1).integrable le_rfl).sub
        (integrable_const t))
    exact h1.integrableOn.congr_fun
      (fun y hy ↦ (neg_log_gaussianAuxDensity_of_gt hy).symm) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
  exact hIic.union hIoi

private lemma integrable_llr_gaussianReal_one_gaussianAuxMeasure {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (llr (gaussianReal x 1) (gaussianAuxMeasure t)) (gaussianReal x 1) := by
  rw [integrable_congr (llr_gaussianReal_one_gaussianAuxMeasure_ae ht x)]
  have h1 : Integrable (fun y : ℝ ↦ Real.log (gaussianPDFReal 0 1 (y - x))) (gaussianReal x 1) := by
    have hsq : Integrable (fun y : ℝ ↦ (y - x) ^ 2) (gaussianReal x 1) :=
      ((memLp_id_gaussianReal 2).sub (memLp_const x)).integrable_sq
    refine ((integrable_const (-Real.log (Real.sqrt (2 * π)))).sub (hsq.div_const 2)).congr
      (ae_of_all _ fun y ↦ ?_)
    exact (log_gaussianPDFReal_sub_eq (y - x)).symm
  have h2 := integrable_neg_log_gaussianAuxDensity ht x
  have hsum : Integrable
      (fun y : ℝ ↦ Real.log (gaussianPDFReal 0 1 (y - x)) + (-Real.log (gaussianAuxDensity t y)))
      (gaussianReal x 1) :=
    h1.add h2
  exact hsum.congr (ae_of_all _ fun y ↦ (gaussianAuxLLR_eq_add t x y).symm)

/-- For every `0 < t` and `x : ℝ`, the Kullback–Leibler divergence
`klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t)` is finite. -/
theorem klDiv_gaussianOpticalKernel_gaussianAuxMeasure_ne_top {t : ℝ} (ht : 0 < t) (x : ℝ) :
    klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t) ≠ ⊤ := by
  rw [gaussianOpticalKernel_apply]
  exact klDiv_ne_top (gaussianReal_one_absolutelyContinuous_gaussianAuxMeasure ht x)
    (integrable_llr_gaussianReal_one_gaussianAuxMeasure ht x)

/-- Exact closed-form formula for `(klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t)).toReal`
when `0 < t`. -/
theorem toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t)).toReal =
      -gaussianQ (x - t) *
          Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t))) +
        (1 / 2) * gaussianQ (x - t) +
        (x ^ 2 / 2) * gaussianQ (x - t) -
        ((x + t) / 2) * gaussianPDFReal 0 1 (x - t) +
        (t ^ 2 / 2) * gaussianQ (t - x) +
        (x - t) * gaussianQ (t - x) +
        gaussianPDFReal 0 1 (t - x) -
        (1 / 2) * Real.log (2 * π * Real.exp 1) := by
  have hprob : IsProbabilityMeasure (gaussianAuxMeasure t) :=
    isProbabilityMeasure_gaussianAuxMeasure ht
  have hac := gaussianReal_one_absolutelyContinuous_gaussianAuxMeasure ht x
  have huniv : (gaussianReal x 1) Set.univ = (gaussianAuxMeasure t) Set.univ := by simp
  rw [gaussianOpticalKernel_apply, toReal_klDiv_of_measure_eq hac huniv,
    integral_congr_ae (llr_gaussianReal_one_gaussianAuxMeasure_ae ht x)]
  have h1_int : Integrable (fun y : ℝ ↦ Real.log (gaussianPDFReal 0 1 (y - x)))
      (gaussianReal x 1) := by
    have hsq : Integrable (fun y : ℝ ↦ (y - x) ^ 2) (gaussianReal x 1) :=
      ((memLp_id_gaussianReal 2).sub (memLp_const x)).integrable_sq
    refine ((integrable_const (-Real.log (Real.sqrt (2 * π)))).sub (hsq.div_const 2)).congr
      (ae_of_all _ fun y ↦ ?_)
    exact (log_gaussianPDFReal_sub_eq (y - x)).symm
  have h2_int := integrable_neg_log_gaussianAuxDensity ht x
  have hint_sum : ∫ y : ℝ, gaussianAuxLLR t x y ∂(gaussianReal x 1) =
      (∫ y : ℝ, Real.log (gaussianPDFReal 0 1 (y - x)) ∂(gaussianReal x 1)) +
        ∫ y : ℝ, -Real.log (gaussianAuxDensity t y) ∂(gaussianReal x 1) := by
    simpa [gaussianAuxLLR_eq_add] using integral_add h1_int h2_int
  have hterm0 : ∫ y : ℝ, Real.log (gaussianPDFReal 0 1 (y - x)) ∂(gaussianReal x 1) =
      -(1 / 2) * Real.log (2 * π * Real.exp 1) := by
    have hsq : Integrable (fun y : ℝ ↦ (y - x) ^ 2) (gaussianReal x 1) :=
      ((memLp_id_gaussianReal 2).sub (memLp_const x)).integrable_sq
    have hmom : ∫ y : ℝ, (y - x) ^ 2 ∂(gaussianReal x 1) = 1 := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal x 1 1
    calc
      ∫ y : ℝ, Real.log (gaussianPDFReal 0 1 (y - x)) ∂(gaussianReal x 1)
        = ∫ y : ℝ, (-Real.log (Real.sqrt (2 * π)) - (y - x) ^ 2 / 2) ∂(gaussianReal x 1) :=
            integral_congr_ae (ae_of_all _ fun y ↦ log_gaussianPDFReal_sub_eq (y - x))
      _ = (∫ _ : ℝ, -Real.log (Real.sqrt (2 * π)) ∂(gaussianReal x 1)) -
            ∫ y : ℝ, (y - x) ^ 2 / 2 ∂(gaussianReal x 1) :=
            integral_sub (integrable_const _) (hsq.div_const 2)
      _ = -Real.log (Real.sqrt (2 * π)) - 1 / 2 := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, hmom]
      _ = -(1 / 2) * Real.log (2 * π * Real.exp 1) := by
            rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) (Real.exp_pos 1).ne',
              Real.log_exp]
            ring
  let c : ℝ :=
    -Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t)))
  have hIic : ∫ y in Set.Iic t, -Real.log (gaussianAuxDensity t y) ∂(gaussianReal x 1) =
      -gaussianQ (x - t) *
          Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t))) +
        (1 / 2) * gaussianQ (x - t) +
        (x ^ 2 / 2) * gaussianQ (x - t) -
        ((x + t) / 2) * gaussianPDFReal 0 1 (x - t) := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ neg_log_gaussianAuxDensity_of_le ht hy),
      setIntegral_gaussianReal_one x measurableSet_Iic]
    have hi0 : IntegrableOn (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - x)) (Set.Iic t) := by
      simpa [gaussianPDFReal_sub] using (integrable_gaussianPDFReal x 1).integrableOn
    have hi2 : IntegrableOn (fun y : ℝ ↦ y ^ 2 * gaussianPDFReal 0 1 (y - x)) (Set.Iic t) := by
      have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal x 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at hsq
      exact (hsq.congr (ae_of_all _ fun y ↦ by simp [gaussianPDFReal_sub, mul_comm])).integrableOn
    have hsplit : (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - x) * (c + y ^ 2 / 2)) =
        (fun y : ℝ ↦ c * gaussianPDFReal 0 1 (y - x) +
          (1 / 2) * (y ^ 2 * gaussianPDFReal 0 1 (y - x))) := by
      ext y; ring
    rw [hsplit, integral_add (hi0.const_mul c) (hi2.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, integral_Iic_gaussianPDFReal_sub,
      integral_Iic_sq_mul_gaussianPDFReal_sub]
    dsimp only [c]
    ring
  have hIoi : ∫ y in Set.Ioi t, -Real.log (gaussianAuxDensity t y) ∂(gaussianReal x 1) =
      (t ^ 2 / 2) * gaussianQ (t - x) +
        (x - t) * gaussianQ (t - x) +
        gaussianPDFReal 0 1 (t - x) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ neg_log_gaussianAuxDensity_of_gt hy),
      setIntegral_gaussianReal_one x measurableSet_Ioi]
    have hi0 : IntegrableOn (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - x)) (Set.Ioi t) := by
      simpa [gaussianPDFReal_sub] using (integrable_gaussianPDFReal x 1).integrableOn
    have hi1 : IntegrableOn (fun y : ℝ ↦ (y - t) * gaussianPDFReal 0 1 (y - x)) (Set.Ioi t) := by
      have hid : Integrable (fun y : ℝ ↦ y - t) (gaussianReal x 1) :=
        ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const t)
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at hid
      exact (hid.congr (ae_of_all _ fun y ↦ by simp [gaussianPDFReal_sub, mul_comm])).integrableOn
    have hsplit : (fun y : ℝ ↦ gaussianPDFReal 0 1 (y - x) * (t ^ 2 / 2 + (y - t))) =
        (fun y : ℝ ↦ (t ^ 2 / 2) * gaussianPDFReal 0 1 (y - x) +
          (y - t) * gaussianPDFReal 0 1 (y - x)) := by
      ext y; ring
    rw [hsplit, integral_add (hi0.const_mul (t ^ 2 / 2)) hi1, integral_const_mul,
      integral_Ioi_gaussianPDFReal_sub, integral_Ioi_sub_mul_gaussianPDFReal_sub]
    ring
  have h2_split : ∫ y : ℝ, -Real.log (gaussianAuxDensity t y) ∂(gaussianReal x 1) =
      (∫ y in Set.Iic t, -Real.log (gaussianAuxDensity t y) ∂(gaussianReal x 1)) +
        ∫ y in Set.Ioi t, -Real.log (gaussianAuxDensity t y) ∂(gaussianReal x 1) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        h2_int.integrableOn h2_int.integrableOn]
  rw [hint_sum, hterm0, h2_split, hIic, hIoi]
  ring

private lemma sq_mul_gaussianQ_add_sq_mul_gaussianQ_le {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    x ^ 2 * gaussianQ (x - t) + t ^ 2 * gaussianQ (t - x) ≤
      x * t + (t + x) * gaussianPDFReal 0 1 (t - x) := by
  have htx_nn : 0 ≤ t + x := by linarith
  rcases le_or_gt x t with hxt | htx
  · have hq : gaussianQ (x - t) = 1 - gaussianQ (t - x) := by
      rw [← gaussianQ_neg (t - x), neg_sub]
    have hg : (t - x) * gaussianQ (t - x) ≤ gaussianPDFReal 0 1 (t - x) :=
      (mul_gaussianQ_lt_gaussianPDFReal (t - x)).le
    have h1 : x ^ 2 ≤ x * t := by nlinarith
    have h2 : (t + x) * ((t - x) * gaussianQ (t - x)) ≤
        (t + x) * gaussianPDFReal 0 1 (t - x) :=
      mul_le_mul_of_nonneg_left hg htx_nn
    have hid : x ^ 2 * gaussianQ (x - t) + t ^ 2 * gaussianQ (t - x) =
        x ^ 2 + (t + x) * ((t - x) * gaussianQ (t - x)) := by
      rw [hq]; ring
    linarith
  · have hq : gaussianQ (t - x) = 1 - gaussianQ (x - t) := by
      rw [← gaussianQ_neg (x - t), neg_sub]
    have hsym : gaussianPDFReal 0 1 (x - t) = gaussianPDFReal 0 1 (t - x) := by
      simpa [neg_sub] using TauCeti.Probability.gaussianPDFReal_zero_neg 1 (t - x)
    have hg : (x - t) * gaussianQ (x - t) ≤ gaussianPDFReal 0 1 (t - x) := by
      rw [← hsym]
      exact (mul_gaussianQ_lt_gaussianPDFReal (x - t)).le
    have h1 : t ^ 2 ≤ x * t := by nlinarith
    have h2 : (t + x) * ((x - t) * gaussianQ (x - t)) ≤
        (t + x) * gaussianPDFReal 0 1 (t - x) :=
      mul_le_mul_of_nonneg_left hg htx_nn
    have hid : x ^ 2 * gaussianQ (x - t) + t ^ 2 * gaussianQ (t - x) =
        t ^ 2 + (t + x) * ((x - t) * gaussianQ (x - t)) := by
      rw [hq]; ring
    linarith

private lemma gaussianPDFReal_zero_one_le_inv_sqrt (z : ℝ) :
    gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * π))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma log_term_le_exp_div_one_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    -gaussianQ (x - t) *
        Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t))) +
      (1 / 2) * gaussianQ (x - t) -
      (1 / 2) * Real.log (2 * π * Real.exp 1) ≤
      Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) := by
  set β : ℝ := Real.exp (-(t ^ 2 / 2))
  set q : ℝ := gaussianQ (-t)
  set p : ℝ := gaussianQ (x - t)
  have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_lt1 : β < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ_lt1
  have h1mβ_lt1 : 1 - β < 1 := sub_lt_self 1 hβ_pos
  have hq_pos : 0 < q := gaussianQ_pos (-t)
  have hq_lt1 : q < 1 := gaussianQ_lt_one (-t)
  have hp_pos : 0 < p := gaussianQ_pos (x - t)
  have hp_lt1 : p < 1 := gaussianQ_lt_one (x - t)
  have hsq_pos : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have h1_lt_sq : 1 < Real.sqrt (2 * π) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hlog_div : Real.log ((1 - β) / (Real.sqrt (2 * π) * q)) =
      Real.log (1 - β) - (Real.log (Real.sqrt (2 * π)) + Real.log q) := by
    rw [Real.log_div h1mβ_pos.ne' (mul_pos hsq_pos hq_pos).ne',
      Real.log_mul hsq_pos.ne' hq_pos.ne']
  have hlog_2pie : (1 / 2) * Real.log (2 * π * Real.exp 1) =
      Real.log (Real.sqrt (2 * π)) + 1 / 2 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_sqrt (by positivity)]
    ring
  have hid : -p * Real.log ((1 - β) / (Real.sqrt (2 * π) * q)) + (1 / 2) * p -
      (1 / 2) * Real.log (2 * π * Real.exp 1) =
      p * (-Real.log (1 - β)) + p * Real.log q +
        (p - 1) * (Real.log (Real.sqrt (2 * π)) + 1 / 2) := by
    rw [hlog_div, hlog_2pie]
    ring
  have hneg_log_pos : 0 < -Real.log (1 - β) :=
    neg_pos.mpr (Real.log_neg h1mβ_pos h1mβ_lt1)
  have hterm1 : p * (-Real.log (1 - β)) ≤ β / (1 - β) := by
    have h1 : p * (-Real.log (1 - β)) ≤ 1 * (-Real.log (1 - β)) :=
      mul_le_mul_of_nonneg_right hp_lt1.le hneg_log_pos.le
    have h2 : -Real.log (1 - β) ≤ (1 - β)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mβ_pos)
    have h3 : (1 - β)⁻¹ - 1 = β / (1 - β) := by
      field_simp [h1mβ_pos.ne']
      ring
    linarith
  have hterm2 : p * Real.log q ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp_pos.le (Real.log_neg hq_pos hq_lt1).le
  have hterm3 : (p - 1) * (Real.log (Real.sqrt (2 * π)) + 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp_lt1.le)
      (by linarith [Real.log_pos h1_lt_sq])
  linarith

/-- Pointwise linear upper bound on
`(klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t)).toReal`
for all `0 < t` and `0 ≤ x`, without requiring finite second moment of the input distribution. -/
theorem toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure_le
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    (klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t)).toReal ≤
      Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
        (t / 2 + 1) * gaussianPDFReal 0 1 t +
        (2 / t + 2 + 1 / (2 * Real.sqrt (2 * π)) + t / 2) * x := by
  rw [toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure ht x]
  set L : ℝ :=
    -gaussianQ (x - t) *
        Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t))) +
      (1 / 2) * gaussianQ (x - t) -
      (1 / 2) * Real.log (2 * π * Real.exp 1)
  have hlog : L ≤ Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) :=
    log_term_le_exp_div_one_sub ht x
  have hnonpos : 0 ≤ ((x + t) / 2) * gaussianPDFReal 0 1 (x - t) :=
    mul_nonneg (by linarith) (gaussianPDFReal_nonneg 0 1 (x - t))
  have hxt_nonpos : 0 ≤ t * gaussianQ (t - x) :=
    mul_nonneg ht.le (gaussianQ_nonneg (t - x))
  have hxQ : x * gaussianQ (t - x) ≤ x :=
    mul_le_of_le_one_right hx (gaussianQ_lt_one (t - x)).le
  have hshift : gaussianPDFReal 0 1 (t - x) ≤ gaussianPDFReal 0 1 t + 2 * x / t :=
    gaussianPDFReal_sub_le ht hx
  have hquad : x ^ 2 * gaussianQ (x - t) + t ^ 2 * gaussianQ (t - x) ≤
      x * t + (t + x) * gaussianPDFReal 0 1 (t - x) :=
    sq_mul_gaussianQ_add_sq_mul_gaussianQ_le ht hx
  have hsup : gaussianPDFReal 0 1 (t - x) ≤ (Real.sqrt (2 * π))⁻¹ :=
    gaussianPDFReal_zero_one_le_inv_sqrt (t - x)
  have htx_phi : (t + x) * gaussianPDFReal 0 1 (t - x) ≤
      t * gaussianPDFReal 0 1 t + 2 * x + x * (Real.sqrt (2 * π))⁻¹ := by
    have ht1 : t * gaussianPDFReal 0 1 (t - x) ≤ t * (gaussianPDFReal 0 1 t + 2 * x / t) :=
      mul_le_mul_of_nonneg_left hshift ht.le
    have ht2 : t * (gaussianPDFReal 0 1 t + 2 * x / t) = t * gaussianPDFReal 0 1 t + 2 * x := by
      field_simp [ht.ne']
    have hx1 : x * gaussianPDFReal 0 1 (t - x) ≤ x * (Real.sqrt (2 * π))⁻¹ :=
      mul_le_mul_of_nonneg_left hsup hx
    linarith
  have hquad_half : (x ^ 2 / 2) * gaussianQ (x - t) + (t ^ 2 / 2) * gaussianQ (t - x) ≤
      (1 / 2) * x * t + (t / 2) * gaussianPDFReal 0 1 t + x +
        (1 / (2 * Real.sqrt (2 * π))) * x := by
    have h1 : (x ^ 2 / 2) * gaussianQ (x - t) + (t ^ 2 / 2) * gaussianQ (t - x) =
        (x ^ 2 * gaussianQ (x - t) + t ^ 2 * gaussianQ (t - x)) / 2 := by
      ring
    have h2 : (x * t + (t * gaussianPDFReal 0 1 t + 2 * x + x * (Real.sqrt (2 * π))⁻¹)) / 2 =
        (1 / 2) * x * t + (t / 2) * gaussianPDFReal 0 1 t + x +
          (1 / (2 * Real.sqrt (2 * π))) * x := by
      ring
    linarith
  have hmain_eq :
      -gaussianQ (x - t) *
          Real.log ((1 - Real.exp (-(t ^ 2 / 2))) / (Real.sqrt (2 * π) * gaussianQ (-t))) +
        (1 / 2) * gaussianQ (x - t) +
        (x ^ 2 / 2) * gaussianQ (x - t) -
        ((x + t) / 2) * gaussianPDFReal 0 1 (x - t) +
        (t ^ 2 / 2) * gaussianQ (t - x) +
        (x - t) * gaussianQ (t - x) +
        gaussianPDFReal 0 1 (t - x) -
        (1 / 2) * Real.log (2 * π * Real.exp 1) =
      L + ((x ^ 2 / 2) * gaussianQ (x - t) + (t ^ 2 / 2) * gaussianQ (t - x)) -
        ((x + t) / 2) * gaussianPDFReal 0 1 (x - t) +
        x * gaussianQ (t - x) - t * gaussianQ (t - x) +
        gaussianPDFReal 0 1 (t - x) := by
    dsimp only [L]
    ring
  have hrhs_eq :
      Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
        (t / 2 + 1) * gaussianPDFReal 0 1 t +
        (2 / t + 2 + 1 / (2 * Real.sqrt (2 * π)) + t / 2) * x =
      Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
        ((1 / 2) * x * t + (t / 2) * gaussianPDFReal 0 1 t + x +
          (1 / (2 * Real.sqrt (2 * π))) * x) +
        x + (gaussianPDFReal 0 1 t + 2 * x / t) := by
    ring
  rw [hmain_eq, hrhs_eq]
  linarith

end KLPointwiseBound

/-! ### Capacity finiteness, non-asymptotic bound, and low-SNR asymptotics -/

section CapacityUpperBounds

private lemma channelMutualInfo_gaussianOpticalKernel_le_of_pos
    {E t : ℝ} (ht : 0 < t) {μ : Measure ℝ} (hμ : IsAdmissibleInput E μ) :
    channelMutualInfo μ gaussianOpticalKernel ≠ ⊤ ∧
      (channelMutualInfo μ gaussianOpticalKernel).toReal ≤
        Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
          (t / 2 + 1) * gaussianPDFReal 0 1 t +
          (2 / t + 2 + 1 / (2 * Real.sqrt (2 * π)) + t / 2) * E := by
  have hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hprob_R : IsProbabilityMeasure (gaussianAuxMeasure t) :=
    isProbabilityMeasure_gaussianAuxMeasure ht
  set A : ℝ :=
    Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
      (t / 2 + 1) * gaussianPDFReal 0 1 t
  set B : ℝ := 2 / t + 2 + 1 / (2 * Real.sqrt (2 * π)) + t / 2
  have hβ_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
  have hβ_lt1 : Real.exp (-(t ^ 2 / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have h1mβ_pos : 0 < 1 - Real.exp (-(t ^ 2 / 2)) := sub_pos.mpr hβ_lt1
  have hA_nonneg : 0 ≤ A := by
    have hphi : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
    positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hE_nonneg : 0 ≤ E := hμ.integral_nonneg.trans hμ.integral_le
  have hle_mi : channelMutualInfo μ gaussianOpticalKernel ≤
      ∫⁻ x, klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t) ∂μ :=
    channelMutualInfo_le_lintegral_klDiv μ gaussianOpticalKernel (gaussianAuxMeasure t)
  have hae_kl : ∀ᵐ x ∂μ,
      klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t) ≤ ENNReal.ofReal (A + B * x) := by
    filter_upwards [hμ.ae_nonneg] with x hx
    rw [← ENNReal.ofReal_toReal (klDiv_gaussianOpticalKernel_gaussianAuxMeasure_ne_top ht x)]
    exact ENNReal.ofReal_le_ofReal (toReal_klDiv_gaussianOpticalKernel_gaussianAuxMeasure_le ht hx)
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable
  have hint_lin : Integrable (fun x : ℝ ↦ A + B * x) μ :=
    (integrable_const A).add (hint_id.const_mul B)
  have hae_nonneg : 0 ≤ᵐ[μ] fun x : ℝ ↦ A + B * x := by
    filter_upwards [hμ.ae_nonneg] with x hx
    exact add_nonneg hA_nonneg (mul_nonneg hB_nonneg hx)
  have hlint_le : ∫⁻ x, klDiv (gaussianOpticalKernel x) (gaussianAuxMeasure t) ∂μ ≤
      ENNReal.ofReal (∫ x : ℝ, (A + B * x) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lin hae_nonneg]
    exact lintegral_mono_ae hae_kl
  have hmi_enn_le : channelMutualInfo μ gaussianOpticalKernel ≤
      ENNReal.ofReal (∫ x : ℝ, (A + B * x) ∂μ) :=
    hle_mi.trans hlint_le
  have hfin : channelMutualInfo μ gaussianOpticalKernel ≠ ⊤ :=
    (lt_of_le_of_lt hmi_enn_le ENNReal.ofReal_lt_top).ne
  refine ⟨hfin, ?_⟩
  have hint_eq : ∫ x : ℝ, (A + B * x) ∂μ = A + B * ∫ x : ℝ, x ∂μ := by
    rw [integral_add (integrable_const A) (hint_id.const_mul B), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hrhs_le : A + B * ∫ x : ℝ, x ∂μ ≤ A + B * E := by
    gcongr
    exact hμ.integral_le
  have hAB_nonneg : 0 ≤ A + B * E := add_nonneg hA_nonneg (mul_nonneg hB_nonneg hE_nonneg)
  have hmi_le_E : channelMutualInfo μ gaussianOpticalKernel ≤ ENNReal.ofReal (A + B * E) :=
    hmi_enn_le.trans (ENNReal.ofReal_le_ofReal (hint_eq ▸ hrhs_le))
  exact ENNReal.toReal_le_of_le_ofReal hAB_nonneg hmi_le_E

/-- For any admissible input distribution `μ` under average-intensity constraint `E`, the channel
mutual information `channelMutualInfo μ gaussianOpticalKernel` is finite. -/
theorem channelMutualInfo_gaussianOpticalKernel_ne_top {E : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleInput E μ) :
    channelMutualInfo μ gaussianOpticalKernel ≠ ⊤ :=
  (channelMutualInfo_gaussianOpticalKernel_le_of_pos zero_lt_one hμ).1

/-- For every `E : ℝ`, the set of achievable mutual informations over admissible input distributions
for `gaussianOpticalKernel` is bounded above. -/
theorem bddAbove_gaussianChannelCapacity (E : ℝ) :
    BddAbove ((fun μ ↦ (channelMutualInfo μ gaussianOpticalKernel).toReal) ''
      {μ : Measure ℝ | IsAdmissibleInput E μ}) := by
  refine ⟨Real.exp (-((1 : ℝ) ^ 2 / 2)) / (1 - Real.exp (-((1 : ℝ) ^ 2 / 2))) +
      ((1 : ℝ) / 2 + 1) * gaussianPDFReal 0 1 1 +
      (2 / (1 : ℝ) + 2 + 1 / (2 * Real.sqrt (2 * π)) + (1 : ℝ) / 2) * E, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (channelMutualInfo_gaussianOpticalKernel_le_of_pos zero_lt_one hμ).2

/-- Non-asymptotic duality upper bound on `gaussianChannelCapacity E` for every `E ≥ 0` and
`t > 0`. -/
theorem gaussianChannelCapacity_le_of_pos {E t : ℝ} (hE : 0 ≤ E) (ht : 0 < t) :
    gaussianChannelCapacity E ≤
      Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
        (t / 2 + 1) * gaussianPDFReal 0 1 t +
        2 * E / t +
        (2 + 1 / (2 * Real.sqrt (2 * π))) * E +
        E * t / 2 := by
  refine gaussianChannelCapacity_le hE fun μ hμ ↦ ?_
  have hle := (channelMutualInfo_gaussianOpticalKernel_le_of_pos ht hμ).2
  have hid :
      Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
          (t / 2 + 1) * gaussianPDFReal 0 1 t +
          (2 / t + 2 + 1 / (2 * Real.sqrt (2 * π)) + t / 2) * E =
        Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
          (t / 2 + 1) * gaussianPDFReal 0 1 t +
          2 * E / t +
          (2 + 1 / (2 * Real.sqrt (2 * π))) * E +
          E * t / 2 := by
    ring
  exact hid ▸ hle

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousWithinAt (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) 0 :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt
  change Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) at h
  rwa [Real.zero_rpow hp.ne'] at h

private lemma tendsto_sqrt_log_inv_nhdsGT_zero :
    Tendsto (fun E : ℝ ↦ Real.sqrt (Real.log (1 / E))) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun E : ℝ ↦ 1 / E) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun E : ℝ ↦ Real.log (1 / E)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [← Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  exact hsqrt.comp hlog

/-- For every `aG > √2`, the low-SNR `limsup` of
`gaussianChannelCapacity E / (E * √(log (1 / E)))` as `E → 0⁺` is at most `aG / 2`. -/
theorem limsup_gaussianChannelCapacity_div_le_of_gt {aG : ℝ} (haG : Real.sqrt 2 < aG) :
    Filter.limsup
      (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))))
      (𝓝[>] 0) ≤ aG / 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have haG_pos : 0 < aG := hsqrt2_pos.trans haG
  have haG_sq : 2 < aG ^ 2 := by nlinarith [Real.sq_sqrt zero_le_two]
  let p : ℝ := aG ^ 2 / 2
  let q : ℝ := aG ^ 2 / 2 - 1
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hq_pos : 0 < q := by dsimp only [q, p]; linarith
  let g : ℝ → ℝ := fun E ↦
    (E ^ q / (1 - E ^ p)) * (Real.sqrt (Real.log (1 / E)))⁻¹ +
      (Real.sqrt (2 * π))⁻¹ * (aG / 2 + (Real.sqrt (Real.log (1 / E)))⁻¹) * E ^ q +
      2 / (aG * Real.log (1 / E)) +
      (2 + 1 / (2 * Real.sqrt (2 * π))) / Real.sqrt (Real.log (1 / E)) +
      aG / 2
  have hinv : Tendsto (fun E : ℝ ↦ 1 / E) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun E : ℝ ↦ Real.log (1 / E)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hsqrt_top : Tendsto (fun E : ℝ ↦ Real.sqrt (Real.log (1 / E))) (𝓝[>] 0) atTop :=
    tendsto_sqrt_log_inv_nhdsGT_zero
  have hsqrt_inv : Tendsto (fun E : ℝ ↦ (Real.sqrt (Real.log (1 / E)))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hp_tend : Tendsto (fun E : ℝ ↦ E ^ p) (𝓝[>] 0) (𝓝 0) := tendsto_rpow_nhdsGT_zero hp_pos
  have hq_tend : Tendsto (fun E : ℝ ↦ E ^ q) (𝓝[>] 0) (𝓝 0) := tendsto_rpow_nhdsGT_zero hq_pos
  have h1 : Tendsto (fun E : ℝ ↦ (E ^ q / (1 - E ^ p)) * (Real.sqrt (Real.log (1 / E)))⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using
      (hq_tend.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_tend)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)).mul hsqrt_inv
  have h2 : Tendsto
      (fun E : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * (aG / 2 + (Real.sqrt (Real.log (1 / E)))⁻¹) * E ^ q)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (Real.sqrt (2 * π))⁻¹)).mul
      ((tendsto_const_nhds (x := aG / 2)).add hsqrt_inv)).mul hq_tend
  have h3 : Tendsto (fun E : ℝ ↦ 2 / (aG * Real.log (1 / E))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlog_top.const_mul_atTop haG_pos)
  have h4 : Tendsto
      (fun E : ℝ ↦ (2 + 1 / (2 * Real.sqrt (2 * π))) / Real.sqrt (Real.log (1 / E)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 (aG / 2)) := by
    simpa [g] using (((h1.add h2).add h3).add h4).add tendsto_const_nhds
  have hle_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ),
      gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))) ≤ g E := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with E hE0 hE1
    have hE0' : 0 < E := hE0
    have hE1' : E < 1 := hE1
    set s : ℝ := Real.sqrt (Real.log (1 / E))
    set t : ℝ := aG * s
    have hlog_pos : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0').mpr hE1')
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hlog_pos
    have ht_pos : 0 < t := mul_pos haG_pos hs_pos
    have hs_sq : s ^ 2 = Real.log (1 / E) := Real.sq_sqrt hlog_pos.le
    have hexp_eq : Real.exp (-(t ^ 2 / 2)) = E ^ p := by
      have harg : -(t ^ 2 / 2) = Real.log E * p := by
        dsimp only [t, p]
        rw [mul_pow, hs_sq, one_div, Real.log_inv]
        ring
      rw [harg, ← Real.rpow_def_of_pos hE0' p]
    have hphi_eq : gaussianPDFReal 0 1 t = (Real.sqrt (2 * π))⁻¹ * E ^ p := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, hexp_eq]
    have hEp_lt1 : E ^ p < 1 := Real.rpow_lt_one hE0'.le hE1' hp_pos
    have h1mEp_pos : 0 < 1 - E ^ p := sub_pos.mpr hEp_lt1
    have hEp_div : E ^ p / E = E ^ q := by
      change E ^ p / E = E ^ (p - 1)
      exact (Real.rpow_sub_one hE0'.ne' p).symm
    have hcap := gaussianChannelCapacity_le_of_pos hE0'.le ht_pos
    have hdiv_le : gaussianChannelCapacity E / (E * s) ≤
        (Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
          (t / 2 + 1) * gaussianPDFReal 0 1 t +
          2 * E / t +
          (2 + 1 / (2 * Real.sqrt (2 * π))) * E +
          E * t / 2) / (E * s) :=
      div_le_div_of_nonneg_right hcap (mul_pos hE0' hs_pos).le
    have hrhs_eq :
        (Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) +
          (t / 2 + 1) * gaussianPDFReal 0 1 t +
          2 * E / t +
          (2 + 1 / (2 * Real.sqrt (2 * π))) * E +
          E * t / 2) / (E * s) = g E := by
      rw [hexp_eq, hphi_eq]
      have hp1 : (E ^ p / (1 - E ^ p)) / (E * s) = (E ^ q / (1 - E ^ p)) * s⁻¹ := by
        rw [← hEp_div]
        field_simp [hE0'.ne', hs_pos.ne', h1mEp_pos.ne']
      have hp2 : ((t / 2 + 1) * ((Real.sqrt (2 * π))⁻¹ * E ^ p)) / (E * s) =
          (Real.sqrt (2 * π))⁻¹ * (aG / 2 + s⁻¹) * E ^ q := by
        rw [← hEp_div]
        dsimp only [t]
        field_simp [hE0'.ne', hs_pos.ne']
      have hp3 : (2 * E / t) / (E * s) = 2 / (aG * Real.log (1 / E)) := by
        dsimp only [t]
        rw [← hs_sq]
        field_simp [hE0'.ne', hs_pos.ne', haG_pos.ne']
      have hp4 : ((2 + 1 / (2 * Real.sqrt (2 * π))) * E) / (E * s) =
          (2 + 1 / (2 * Real.sqrt (2 * π))) / s := by
        field_simp [hE0'.ne', hs_pos.ne']
      have hp5 : (E * t / 2) / (E * s) = aG / 2 := by
        dsimp only [t]
        field_simp [hE0'.ne', hs_pos.ne']
      rw [add_div, add_div, add_div, add_div, hp1, hp2, hp3, hp4, hp5]
    exact hdiv_le.trans_eq hrhs_eq
  have hnonneg_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ),
      0 ≤ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))) := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with E hE0 hE1
    have hE0' : 0 < E := hE0
    have hE1' : E < 1 := hE1
    have hlog_pos : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0').mpr hE1')
    exact div_nonneg (gaussianChannelCapacity_nonneg E)
      (mul_nonneg hE0'.le (Real.sqrt_nonneg _))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[>] 0)
      (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E)))) :=
    Filter.IsCoboundedUnder.of_frequently_ge hnonneg_ev.frequently
  have hlimsup := Filter.limsup_le_limsup hle_ev hcob hg_tend.isBoundedUnder_le
  rwa [hg_tend.limsup_eq] at hlimsup

/-- **Low-SNR asymptotic capacity upper bound for the Gaussian optical intensity channel**:
`limsup_{E → 0⁺} gaussianChannelCapacity E / (E * √(log (1 / E))) ≤ 1 / √2`. -/
theorem limsup_gaussianChannelCapacity_div_le :
    Filter.limsup
      (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))))
      (𝓝[>] 0) ≤ 1 / Real.sqrt 2 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hgt : Real.sqrt 2 < Real.sqrt 2 + 2 * ε := by linarith
  have hle := limsup_gaussianChannelCapacity_div_le_of_gt hgt
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff two_ne_zero hs2, one_mul]
    exact Real.mul_self_sqrt zero_le_two
  have hid : (Real.sqrt 2 + 2 * ε) / 2 = 1 / Real.sqrt 2 + ε := by
    rw [add_div, mul_div_cancel_left₀ ε two_ne_zero, hsq2]
  rwa [hid] at hle

end CapacityUpperBounds

end Papers.arxiv_2310_15756

end
