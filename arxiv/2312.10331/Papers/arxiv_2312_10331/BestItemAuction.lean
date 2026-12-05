module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_10331.BestItemChoosing

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Profit or Loss at Auction under Unknown Item Valuations

This module formalizes Section 7.2 (`\label{sec:Gumbel}`, lines 759–784) of David J. Aldous and
F. Thomas Bruss, *Gambling under unknown probabilities as a proxy for real world decisions under
uncertainty* (`arXiv:2312.10331`), and also connects the winning-bidder functional on a bivariate
Poisson random measure directly to both auction protocols and the Section 7.1 best-item regret.

In the Gumbel–Poisson auction model, bidders have true item values `(x_i)` forming an
inhomogeneous Poisson point process of intensity `λ(x) = e^{-x}`, and each bidder submits their
perceived value `y_i = x_i + ξ_i` where `ξ_i ~ N(0, σ²)` (`σ > 0`) are i.i.d. perception errors.
The winner is the bidder `i*` with the highest bid `Y_{(1)} = y_{i*}`:
* In a traditional sealed-bid (first-price) auction, the winner pays `Y_{(1)}` and realizes profit
  `X_{i*} - Y_{(1)} = -ξ_{i*}`, with expected profit `-σ²` for all `σ > 0` (winner's curse),
  converging to `0` as `σ → 0⁺`.
* In a Vickrey (second-price) auction, the winner pays the second-highest bid `Y_{(2)}` and
  realizes profit `X_{i*} - Y_{(2)} = (X_{i*} - Y_{(1)}) + (Y_{(1)} - Y_{(2)})`, with expected
  profit `1 - σ²` for all `σ > 0`, converging to `1` as `σ → 0⁺` (matching the exact-knowledge
  Vickrey profit `E[X_{(1)} - X_{(2)}] = 1`).
* Both results are established both via direct evaluation of the joint probability density
  integrals of `(X_{i*}, Y_{(1)})` and `(X_{i*}, Y_{(1)}, Y_{(2)})` and directly on any Poisson
  random measure `N₂` with intensity `gumbelPerceivedIntensity σ` via the Mecke formula.
* In particular, both protocols exhibit quadratic `O(σ²)` loss in `σ`, and the difference in
  expected profit between the Vickrey and first-price auctions is identically `1` for every `σ > 0`
  (lines 781–783).

## Main declarations

* `Papers.«arxiv-2312.10331».firstPriceAuctionGain` and
  `Papers.«arxiv-2312.10331».firstPriceAuctionGain_add_noise` — sealed-bid winner profit
  `x - y = -ξ` (lines 766–767).
* `Papers.«arxiv-2312.10331».vickreyAuctionGain` and
  `Papers.«arxiv-2312.10331».vickreyAuctionGain_sub_firstPriceAuctionGain` — Vickrey winner profit
  `x - y_{(2)}` and pathwise protocol difference `y_{(1)} - y_{(2)}` (lines 768–769).
* `Papers.«arxiv-2312.10331».firstPriceAuctionDensityAt`,
  `Papers.«arxiv-2312.10331».integral_firstPriceAuctionDensityAt_eq_one`,
  `Papers.«arxiv-2312.10331».firstPriceAuctionMeanGainIntegral`, and
  `Papers.«arxiv-2312.10331».firstPriceAuctionMeanGainIntegral_eq` — joint density of
  `(X_{i*}, Y_{(1)})` and exact expected first-price profit `-σ²` for all `σ > 0`.
* `Papers.«arxiv-2312.10331».vickreyAuctionDensityAt`,
  `Papers.«arxiv-2312.10331».integral_Iio_vickreyAuctionDensityAt`,
  `Papers.«arxiv-2312.10331».integral_vickreyAuctionDensityAt_eq_one`,
  `Papers.«arxiv-2312.10331».vickreyAuctionMeanGainIntegral`,
  `Papers.«arxiv-2312.10331».vickreyAuctionMeanGainIntegral_eq`, and
  `Papers.«arxiv-2312.10331».vickreyAuctionMeanGainIntegral_sub_firstPrice` — joint density of
  `(X_{i*}, Y_{(1)}, Y_{(2)})` on `{y₂ < y₁}`, exact expected Vickrey profit `1 - σ²`, and
  constant protocol gap `1` for all `σ > 0` (lines 781–783).
* `Papers.«arxiv-2312.10331».winnerRegion`,
  `Papers.«arxiv-2312.10331».winnerFirstPriceGain`,
  `Papers.«arxiv-2312.10331».winnerVickreyGain`,
  `Papers.«arxiv-2312.10331».winnerTrueUtility`,
  `Papers.«arxiv-2312.10331».lintegral_winnerRegion_eq`,
  `Papers.«arxiv-2312.10331».integral_winnerFirstPriceGain_eq`,
  `Papers.«arxiv-2312.10331».integral_winnerVickreyGain_eq`,
  `Papers.«arxiv-2312.10331».integral_winnerVickreyGain_sub_firstPrice`, and
  `Papers.«arxiv-2312.10331».integral_bestItemRegret_eq` — direct Mecke derivation on any
  `IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)` giving `E[X_{i*} - Y_{(1)}] = -σ²`,
  `E[X_{i*} - Y_{(2)}] = 1 - σ²`, and `E[X_{(1)} - X_{i*}] = σ² / 2`.
* `Papers.«arxiv-2312.10331».integral_vickreyAuctionGain_exactKnowledge`,
  `Papers.«arxiv-2312.10331».tendsto_firstPriceAuctionMeanGainIntegral_right`, and
  `Papers.«arxiv-2312.10331».tendsto_vickreyAuctionMeanGainIntegral_right` — exact-knowledge
  (`σ = 0`) auction gains and small-noise limits as `σ → 0⁺`.

## Source correspondence

* Section 7.2 (`\label{sec:Gumbel}`), lines 759–784 (and Section 7.1 regret link, lines 693–747)
  of `paper_Nov.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_10331

/-! ### Pathwise payoffs in first-price and Vickrey auctions (lines 764–769) -/

/-- Winner's profit `x - y` in a traditional sealed-bid (first-price) auction when the winner's
true item value is `x` and their submitted bid is `y`. -/
def firstPriceAuctionGain (x y : ℝ) : ℝ := x - y

theorem firstPriceAuctionGain_def (x y : ℝ) :
    firstPriceAuctionGain x y = x - y := rfl

/-- When the winning bidder bids their perceived value `y = x + ξ`, their sealed-bid auction
profit equals `-ξ` (line 767). -/
@[simp]
theorem firstPriceAuctionGain_add_noise (x ξ : ℝ) :
    firstPriceAuctionGain x (x + ξ) = -ξ := by
  rw [firstPriceAuctionGain_def]
  ring

/-- Winner's profit `x - y₂` in a Vickrey (second-price) auction when the winner's true item value
is `x` and the second-highest bid is `y₂` (line 769). -/
def vickreyAuctionGain (x y₂ : ℝ) : ℝ := x - y₂

theorem vickreyAuctionGain_def (x y₂ : ℝ) :
    vickreyAuctionGain x y₂ = x - y₂ := rfl

/-- Pathwise identity comparing Vickrey and first-price auction gains: for any true value `x`,
winning bid `y₁`, and second-highest bid `y₂`,
`vickreyAuctionGain x y₂ - firstPriceAuctionGain x y₁ = y₁ - y₂`. -/
theorem vickreyAuctionGain_sub_firstPriceAuctionGain (x y₁ y₂ : ℝ) :
    vickreyAuctionGain x y₂ - firstPriceAuctionGain x y₁ = y₁ - y₂ := by
  rw [vickreyAuctionGain_def, firstPriceAuctionGain_def]
  ring

/-! ### Joint winner density and expected first-price auction gain -/

/-- Joint density `e^{-x} φ_σ(y - x) exp(-e^{-y + σ² / 2})` of `(X_{i*}, Y_{(1)})` for the
winning bidder `i*` maximizing `Y_i = X_i + ξ_i` in the Gumbel–Poisson auction model. -/
def firstPriceAuctionDensityAt (σ x y : ℝ) : ℝ :=
  Real.exp (-x) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y - x) *
    Real.exp (-Real.exp (-y + σ ^ 2 / 2))

theorem firstPriceAuctionDensityAt_def (σ x y : ℝ) :
    firstPriceAuctionDensityAt σ x y =
      Real.exp (-x) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y - x) *
        Real.exp (-Real.exp (-y + σ ^ 2 / 2)) :=
  rfl

lemma firstPriceAuctionDensityAt_nonneg (σ x y : ℝ) :
    0 ≤ firstPriceAuctionDensityAt σ x y :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)) (Real.exp_pos _).le

/-- Connection between the void factor `exp(-e^{-y + σ² / 2})` in `firstPriceAuctionDensityAt` and
the global no-higher-bid probability `P(N₂(ℝ × [y, ∞)) = 0)` of the bivariate Poisson process. -/
theorem voidProb_univ_prod_Ici_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) (y : ℝ) :
    P.real {ω | N₂ ω (Set.univ ×ˢ Set.Ici y) = 0} =
      Real.exp (-Real.exp (-y + σ ^ 2 / 2)) := by
  rw [measureReal_void_prod_Ici hσ hN₂ MeasurableSet.univ y]
  have hint_eq : ∫ u in (Set.univ : Set ℝ), Real.exp (-u) *
      (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u)) =
      Real.exp (-y + σ ^ 2 / 2) := by
    have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ici y = Prod.snd ⁻¹' Set.Ici y := by
      ext
      simp
    have h1 := gumbelPerceivedIntensity_prod_Ici hσ MeasurableSet.univ y
    rw [hpre, ← Measure.map_apply measurable_snd measurableSet_Ici,
      map_snd_gumbelPerceivedIntensity hσ, smul_apply, smul_eq_mul, gumbelIntensity_Ici,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at h1
    have hnonneg1 : 0 ≤ Real.exp (σ ^ 2 / 2 + -y) := (Real.exp_pos _).le
    have hnonneg2 : 0 ≤ ∫ u in (Set.univ : Set ℝ), Real.exp (-u) *
        (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u)) :=
      setIntegral_nonneg MeasurableSet.univ fun u _ ↦
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one _ _))
    have hreal := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal hnonneg1, ENNReal.toReal_ofReal hnonneg2,
      show σ ^ 2 / 2 + -y = -y + σ ^ 2 / 2 by ring] at hreal
    exact hreal.symm
  rw [hint_eq]

private lemma voidProb_univ_prod_Ioi_ennreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) (y : ℝ) :
    P {ω | N₂ ω (Set.univ ×ˢ Set.Ioi y) = 0} =
      ENNReal.ofReal (Real.exp (-Real.exp (-y + σ ^ 2 / 2))) := by
  have hvoid := hN₂.voidProb_eq (A := Set.univ ×ˢ Set.Ioi y)
    (MeasurableSet.univ.prod measurableSet_Ioi)
  rw [Measure.voidProb_def] at hvoid
  have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ioi y = Prod.snd ⁻¹' Set.Ioi y := by
    ext; simp
  rw [hpre, ← Measure.map_apply measurable_snd measurableSet_Ioi,
    map_snd_gumbelPerceivedIntensity hσ, smul_apply, smul_eq_mul, gumbelIntensity_Ioi,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show σ ^ 2 / 2 + -y = -y + σ ^ 2 / 2 by ring] at hvoid
  have hcoe : ENNReal.ofReal (Real.exp (-y + σ ^ 2 / 2)) =
      (Real.toNNReal (Real.exp (-y + σ ^ 2 / 2)) : ℝ≥0∞) := by
    simp [ENNReal.ofReal]
  rw [hpre, hvoid, hcoe, ENNReal.expNeg_coe, ENNReal.ofReal,
    Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- Expected profit `E[X_{i*} - Y_{(1)}]` of the winning bidder in a sealed-bid first-price
auction under `N(0, σ²)` valuation errors (`σ > 0`). -/
def firstPriceAuctionMeanGainIntegral (σ : ℝ) : ℝ :=
  ∫ y : ℝ, ∫ x : ℝ, firstPriceAuctionGain x y * firstPriceAuctionDensityAt σ x y

theorem firstPriceAuctionMeanGainIntegral_def (σ : ℝ) :
    firstPriceAuctionMeanGainIntegral σ =
      ∫ y : ℝ, ∫ x : ℝ, firstPriceAuctionGain x y * firstPriceAuctionDensityAt σ x y :=
  rfl

private lemma integral_sub_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (m y : ℝ) :
    Integrable (fun x : ℝ ↦ (x - y) * gaussianPDFReal m v x) ∧
      ∫ x : ℝ, (x - y) * gaussianPDFReal m v x = m - y := by
  have hid_mem : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal (μ := 0) (v := v) 2
  have hid_int_meas : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
    hid_mem.integrable one_le_two
  have hid_int_pdf : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 v z * z) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := v) hv).1 hid_int_meas
  have hid_val : ∫ z : ℝ, gaussianPDFReal 0 v z * z = 0 := by
    have h := integral_gaussianReal_eq_integral_smul (f := fun z : ℝ ↦ z) (μ := 0) hv
    rw [integral_id_gaussianReal] at h
    simpa [smul_eq_mul] using h.symm
  have hshift_eq (z : ℝ) :
      ((z + m) - y) * gaussianPDFReal m v (z + m) =
        gaussianPDFReal 0 v z * z + (m - y) * gaussianPDFReal 0 v z := by
    have hpdf : gaussianPDFReal m v (z + m) = gaussianPDFReal 0 v z := by
      simp [gaussianPDFReal]
    rw [hpdf]
    ring
  have hint_z : Integrable (fun z : ℝ ↦ ((z + m) - y) * gaussianPDFReal m v (z + m)) volume := by
    refine (hid_int_pdf.add ((integrable_gaussianPDFReal 0 v).const_mul (m - y))).congr ?_
    exact ae_of_all _ fun z ↦ (hshift_eq z).symm
  have hint : Integrable (fun x : ℝ ↦ (x - y) * gaussianPDFReal m v x) volume := by
    simpa [sub_add_cancel] using hint_z.comp_sub_right m
  refine ⟨hint, ?_⟩
  rw [← integral_add_right_eq_self (fun x : ℝ ↦ (x - y) * gaussianPDFReal m v x) m]
  simp_rw [hshift_eq]
  rw [integral_add hid_int_pdf ((integrable_gaussianPDFReal 0 v).const_mul (m - y)),
    integral_const_mul, hid_val, integral_gaussianPDFReal_eq_one 0 hv]
  ring

private lemma hasDerivAt_shifted_gumbelCDF (c y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.exp (-t + c)))
      (Real.exp (-y + c) * Real.exp (-Real.exp (-y + c))) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t + c)) (Real.exp (-y + c)) y := by
    convert (((hasDerivAt_neg y).add_const c).exp).neg using 1
    ring
  convert h1.exp using 1
  ring

private lemma tendsto_shifted_gumbelCDF_atTop (c : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.exp (-Real.exp (-y + c))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun y : ℝ ↦ -Real.exp (-y + c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -y + c) atTop atBot :=
      tendsto_atBot_add_const_right atTop c tendsto_neg_atTop_atBot
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp hexp
  rw [Real.exp_zero] at hlim
  exact hlim

private lemma tendsto_shifted_gumbelCDF_atBot (c : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.exp (-Real.exp (-y + c))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ -y + c) atBot atTop :=
    tendsto_atTop_add_const_right atBot c tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun y : ℝ ↦ -Real.exp (-y + c)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
  exact Real.tendsto_exp_atBot.comp h2

private lemma integral_Iic_shifted_gumbelPDFReal (c b : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y + c) * Real.exp (-Real.exp (-y + c))) (Set.Iic b) ∧
      ∫ y in Set.Iic b, Real.exp (-y + c) * Real.exp (-Real.exp (-y + c)) =
        Real.exp (-Real.exp (-b + c)) := by
  let F : ℝ → ℝ := fun y ↦ Real.exp (-Real.exp (-y + c))
  let F' : ℝ → ℝ := fun y ↦ Real.exp (-y + c) * Real.exp (-Real.exp (-y + c))
  have hderiv : ∀ y : ℝ, HasDerivAt F (F' y) y := hasDerivAt_shifted_gumbelCDF c
  have hnonneg : ∀ y : ℝ, 0 ≤ F' y := fun y ↦
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hcont : Continuous F := by
    unfold F
    fun_prop
  have hbot : Tendsto F atBot (𝓝 0) := tendsto_shifted_gumbelCDF_atBot c
  have hfi : ∀ a : ℝ, IntegrableOn F' (Set.Ioc a b) volume := fun a ↦ by
    rcases le_or_gt a b with hab | hba
    · exact intervalIntegral.integrableOn_deriv_of_nonneg
        (hcont.continuousOn.mono Icc_subset_Iic_self)
        (fun y _ ↦ hderiv y) (fun y _ ↦ hnonneg y)
    · rw [Ioc_eq_empty_of_le hba.le]
      exact integrableOn_empty
  have ht : Tendsto (fun a : ℝ ↦ ∫ y in a..b, ‖F' y‖) atBot (𝓝 (F b - 0)) := by
    refine ((tendsto_const_nhds (x := F b)).sub hbot).congr' ?_
    filter_upwards [Iic_mem_atBot b] with a (hab : a ≤ b)
    have hnorm : ∫ y in a..b, ‖F' y‖ = ∫ y in a..b, F' y := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ Real.norm_of_nonneg (hnonneg y)
    rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hcont.continuousOn.mono Icc_subset_Iic_self) (fun y _ ↦ hderiv y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hfi a))]
  have hint := integrableOn_Iic_of_intervalIntegral_norm_tendsto (F b - 0) b hfi tendsto_id ht
  have hval := integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦ hderiv y) hint hbot
  exact ⟨hint, by simpa only [F, sub_zero] using hval⟩

private lemma integral_shifted_gumbelPDFReal_eq_one (c : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-y + c) * Real.exp (-Real.exp (-y + c))) volume ∧
      ∫ y : ℝ, Real.exp (-y + c) * Real.exp (-Real.exp (-y + c)) = 1 := by
  let F' : ℝ → ℝ := fun y ↦ Real.exp (-y + c) * Real.exp (-Real.exp (-y + c))
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.exp (-Real.exp (-t + c))) (F' y) y :=
    hasDerivAt_shifted_gumbelCDF c
  have hnonneg : ∀ y : ℝ, 0 ≤ F' y := fun y ↦
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hint_pos := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun y _ ↦ hderiv y)
    (fun y _ ↦ hnonneg y) (tendsto_shifted_gumbelCDF_atTop c)
  have hval_pos := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun y _ ↦ hderiv y)
    (fun y _ ↦ hnonneg y) (tendsto_shifted_gumbelCDF_atTop c)
  obtain ⟨hint_neg, hval_neg⟩ := integral_Iic_shifted_gumbelPDFReal c 0
  have hint : Integrable F' volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_neg.union hint_pos
  have hval : ∫ y : ℝ, F' y = 1 := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos,
      hval_neg, hval_pos]
    ring
  exact ⟨hint, hval⟩

/-- `firstPriceAuctionDensityAt σ` is a genuine probability density on `ℝ × ℝ` for every `σ > 0`. -/
theorem integral_firstPriceAuctionDensityAt_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ y : ℝ, ∫ x : ℝ, firstPriceAuctionDensityAt σ x y = 1 := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have hinner (y : ℝ) :
      ∫ x : ℝ, firstPriceAuctionDensityAt σ x y =
        Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2)) := by
    have hcongr : (fun x : ℝ ↦ firstPriceAuctionDensityAt σ x y) =
        fun x : ℝ ↦ (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2))) *
          gaussianPDFReal (y - σ ^ 2) v x := by
      ext x
      rw [firstPriceAuctionDensityAt_def, exp_neg_mul_gaussianPDFReal_eq hσ x y]
      ring
    rw [hcongr, integral_const_mul, integral_gaussianPDFReal_eq_one (y - σ ^ 2) hv, mul_one]
  simp_rw [hinner]
  exact (integral_shifted_gumbelPDFReal_eq_one (σ ^ 2 / 2)).2

/-- Exact expected profit of the winner in a sealed-bid first-price auction under `N(0, σ²)`
valuation errors (lines 766–767, 781–782): for every `σ > 0`,
`firstPriceAuctionMeanGainIntegral σ = -σ²`. -/
theorem firstPriceAuctionMeanGainIntegral_eq {σ : ℝ} (hσ_pos : 0 < σ) :
    firstPriceAuctionMeanGainIntegral σ = -(σ ^ 2) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ_pos
  have hinner (y : ℝ) :
      ∫ x : ℝ, firstPriceAuctionGain x y * firstPriceAuctionDensityAt σ x y =
        -(σ ^ 2) * (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2))) := by
    have hcongr : (fun x : ℝ ↦ firstPriceAuctionGain x y * firstPriceAuctionDensityAt σ x y) =
        fun x : ℝ ↦ (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2))) *
          ((x - y) * gaussianPDFReal (y - σ ^ 2) v x) := by
      ext x
      rw [firstPriceAuctionGain_def, firstPriceAuctionDensityAt_def,
        exp_neg_mul_gaussianPDFReal_eq hσ_pos x y]
      ring
    simp_rw [hcongr]
    rw [integral_const_mul, (integral_sub_mul_gaussianPDFReal hv (y - σ ^ 2) y).2]
    ring
  rw [firstPriceAuctionMeanGainIntegral_def]
  simp_rw [hinner]
  rw [integral_const_mul, (integral_shifted_gumbelPDFReal_eq_one (σ ^ 2 / 2)).2, mul_one]

/-- Small-noise limit for the sealed-bid first-price auction expected profit: as `σ → 0⁺`,
`firstPriceAuctionMeanGainIntegral σ → 0`. -/
theorem tendsto_firstPriceAuctionMeanGainIntegral_right :
    Tendsto firstPriceAuctionMeanGainIntegral (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun σ : ℝ ↦ -(σ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun σ : ℝ ↦ -(σ ^ 2)) (𝓝 0) (𝓝 (-((0 : ℝ) ^ 2))) :=
      (continuous_pow 2).neg.continuousAt.tendsto
    norm_num at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact (firstPriceAuctionMeanGainIntegral_eq hσ).symm

/-! ### Joint density and expected Vickrey auction gain (lines 768–783) -/

/-- Joint density `e^{-x} φ_σ(y₁ - x) e^{-y₂ + σ² / 2} exp(-e^{-y₂ + σ² / 2})` of
`(X_{i*}, Y_{(1)}, Y_{(2)})` on `{y₂ < y₁}` for the winning bidder `(X_{i*}, Y_{(1)})` and the
second-highest bid `Y_{(2)}` in the Gumbel–Poisson auction model. -/
def vickreyAuctionDensityAt (σ x y₁ y₂ : ℝ) : ℝ :=
  Real.exp (-x) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y₁ - x) *
    (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2)))

theorem vickreyAuctionDensityAt_def (σ x y₁ y₂ : ℝ) :
    vickreyAuctionDensityAt σ x y₁ y₂ =
      Real.exp (-x) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y₁ - x) *
        (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2))) :=
  rfl

/-- Marginalizing `vickreyAuctionDensityAt` over the second-highest bid `y₂ < y₁` recovers the
joint winning-bidder density `firstPriceAuctionDensityAt σ x y₁`. -/
theorem integral_Iio_vickreyAuctionDensityAt (σ x y₁ : ℝ) :
    ∫ y₂ in Set.Iio y₁, vickreyAuctionDensityAt σ x y₁ y₂ =
      firstPriceAuctionDensityAt σ x y₁ := by
  simp_rw [vickreyAuctionDensityAt_def]
  rw [integral_const_mul, setIntegral_congr_set Iio_ae_eq_Iic,
    (integral_Iic_shifted_gumbelPDFReal (σ ^ 2 / 2) y₁).2, firstPriceAuctionDensityAt_def]

/-- `vickreyAuctionDensityAt σ` is a genuine probability density on `{(x, y₁, y₂) | y₂ < y₁}` for
every `σ > 0`. -/
theorem integral_vickreyAuctionDensityAt_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ y₁ : ℝ, ∫ y₂ in Set.Iio y₁, ∫ x : ℝ, vickreyAuctionDensityAt σ x y₁ y₂ = 1 := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have hinner (y₁ y₂ : ℝ) :
      ∫ x : ℝ, vickreyAuctionDensityAt σ x y₁ y₂ =
        Real.exp (-y₁ + σ ^ 2 / 2) *
          (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2))) := by
    have hcongr : (fun x : ℝ ↦ vickreyAuctionDensityAt σ x y₁ y₂) =
        fun x : ℝ ↦ (Real.exp (-y₁ + σ ^ 2 / 2) *
          (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2)))) *
          gaussianPDFReal (y₁ - σ ^ 2) v x := by
      ext x
      rw [vickreyAuctionDensityAt_def, exp_neg_mul_gaussianPDFReal_eq hσ x y₁]
      ring
    rw [hcongr, integral_const_mul, integral_gaussianPDFReal_eq_one (y₁ - σ ^ 2) hv, mul_one]
  simp_rw [hinner]
  have hmid (y₁ : ℝ) :
      ∫ y₂ in Set.Iio y₁, Real.exp (-y₁ + σ ^ 2 / 2) *
        (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2))) =
      Real.exp (-y₁ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₁ + σ ^ 2 / 2)) := by
    rw [integral_const_mul, setIntegral_congr_set Iio_ae_eq_Iic,
      (integral_Iic_shifted_gumbelPDFReal (σ ^ 2 / 2) y₁).2]
  simp_rw [hmid]
  exact (integral_shifted_gumbelPDFReal_eq_one (σ ^ 2 / 2)).2

/-- Expected profit `E[X_{i*} - Y_{(2)}]` of the winning bidder in a Vickrey (second-price)
auction under `N(0, σ²)` valuation errors (`σ > 0`), defined directly from `vickreyAuctionGain`
and the joint density `vickreyAuctionDensityAt` of `(X_{i*}, Y_{(1)}, Y_{(2)})`. -/
def vickreyAuctionMeanGainIntegral (σ : ℝ) : ℝ :=
  ∫ y₁ : ℝ, ∫ y₂ in Set.Iio y₁, ∫ x : ℝ,
    vickreyAuctionGain x y₂ * vickreyAuctionDensityAt σ x y₁ y₂

theorem vickreyAuctionMeanGainIntegral_def (σ : ℝ) :
    vickreyAuctionMeanGainIntegral σ =
      ∫ y₁ : ℝ, ∫ y₂ in Set.Iio y₁, ∫ x : ℝ,
        vickreyAuctionGain x y₂ * vickreyAuctionDensityAt σ x y₁ y₂ :=
  rfl

private lemma integral_Ioi_sub_mul_exp (c y₂ : ℝ) :
    IntegrableOn (fun y₁ : ℝ ↦ (y₁ - y₂) * Real.exp (-y₁ + c)) (Set.Ioi y₂) ∧
      ∫ y₁ in Set.Ioi y₂, (y₁ - y₂) * Real.exp (-y₁ + c) = Real.exp (-y₂ + c) := by
  let F : ℝ → ℝ := fun t ↦ -((t - y₂ + 1) * Real.exp (-t + c))
  let F' : ℝ → ℝ := fun t ↦ (t - y₂) * Real.exp (-t + c)
  have hderiv : ∀ t ∈ Set.Ici y₂, HasDerivAt F (F' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - y₂ + 1) 1 t :=
      ((hasDerivAt_id t).sub_const y₂).add_const 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s + c)) (-Real.exp (-t + c)) t :=
      hasDerivAt_exp_neg_add_const c t
    convert (h1.mul h2).neg using 1
    dsimp only [F']
    ring
  have hnonneg : ∀ t ∈ Set.Ioi y₂, 0 ≤ F' t := fun t ht ↦
    mul_nonneg (sub_nonneg.mpr ht.le) (Real.exp_pos _).le
  have htop : Tendsto F atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (1 - y₂))
    simp only [pow_one, pow_zero, one_mul, mul_zero, add_zero] at h1
    have h2 := (h1.const_mul (Real.exp c)).neg
    rw [mul_zero, neg_zero] at h2
    refine h2.congr fun t ↦ ?_
    dsimp only [F]
    rw [show -t + c = c + -t by ring, Real.exp_add]
    ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htop
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htop
  exact ⟨hint, by simpa only [F, sub_self, zero_add, one_mul, sub_neg_eq_add, zero_add] using hval⟩

private lemma integral_exp_sq_mul_gumbel_eq_one (c : ℝ) :
    Integrable (fun y : ℝ ↦ (Real.exp (-y + c)) ^ 2 * Real.exp (-Real.exp (-y + c))) volume ∧
      ∫ y : ℝ, (Real.exp (-y + c)) ^ 2 * Real.exp (-Real.exp (-y + c)) = 1 := by
  let F : ℝ → ℝ := fun y ↦ (Real.exp (-y + c) + 1) * Real.exp (-Real.exp (-y + c))
  let F' : ℝ → ℝ := fun y ↦ (Real.exp (-y + c)) ^ 2 * Real.exp (-Real.exp (-y + c))
  have hderiv : ∀ y : ℝ, HasDerivAt F (F' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-t + c) + 1) (-Real.exp (-y + c)) y :=
      (hasDerivAt_exp_neg_add_const c y).add_const 1
    have h2 := hasDerivAt_shifted_gumbelCDF c y
    convert h1.mul h2 using 1
    dsimp only [F']
    ring
  have hnonneg : ∀ y : ℝ, 0 ≤ F' y := fun y ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have htop : Tendsto F atTop (𝓝 1) := by
    have h_exp : Tendsto (fun y : ℝ ↦ Real.exp (-y + c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop c tendsto_neg_atTop_atBot)
    have hlim := (h_exp.add_const 1).mul (tendsto_shifted_gumbelCDF_atTop c)
    simpa only [F, zero_add, one_mul] using hlim
  have hbot : Tendsto F atBot (𝓝 0) := by
    have hu : Tendsto (fun y : ℝ ↦ Real.exp (-y + c)) atBot atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atBot c tendsto_neg_atBot_atTop)
    have h1 : Tendsto (fun u : ℝ ↦ (u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
      have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
      simp only [pow_one, pow_zero, one_mul, add_zero] at hp
      exact hp.congr fun u ↦ by ring
    exact (h1.comp hu).congr fun y ↦ rfl
  have hint_pos := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun y _ ↦ hderiv y)
    (fun y _ ↦ hnonneg y) htop
  have hval_pos := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun y _ ↦ hderiv y)
    (fun y _ ↦ hnonneg y) htop
  have hcont : Continuous F := by
    unfold F
    fun_prop
  have hfi : ∀ a : ℝ, IntegrableOn F' (Set.Ioc a 0) volume := fun a ↦ by
    rcases le_or_gt a 0 with ha | ha
    · exact intervalIntegral.integrableOn_deriv_of_nonneg
        (hcont.continuousOn.mono Icc_subset_Iic_self)
        (fun y _ ↦ hderiv y) (fun y _ ↦ hnonneg y)
    · rw [Ioc_eq_empty_of_le ha.le]
      exact integrableOn_empty
  have ht : Tendsto (fun a : ℝ ↦ ∫ y in a..(0 : ℝ), ‖F' y‖) atBot (𝓝 (F 0 - 0)) := by
    refine ((tendsto_const_nhds (x := F 0)).sub hbot).congr' ?_
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with a (ha : a ≤ 0)
    have hnorm : ∫ y in a..(0 : ℝ), ‖F' y‖ = ∫ y in a..(0 : ℝ), F' y := by
      rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
      exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ Real.norm_of_nonneg (hnonneg y)
    rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
      (hcont.continuousOn.mono Icc_subset_Iic_self) (fun y _ ↦ hderiv y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (hfi a))]
  have hint_neg := integrableOn_Iic_of_intervalIntegral_norm_tendsto (F 0 - 0) 0 hfi tendsto_id ht
  have hval_neg := integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦ hderiv y) hint_neg hbot
  have hint : Integrable F' volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_neg.union hint_pos
  have hval : ∫ y : ℝ, F' y = 1 := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos,
      hval_neg, hval_pos]
    ring
  exact ⟨hint, hval⟩

private lemma integral_vickrey_bidGap_double (c : ℝ) :
    (∀ᵐ y₁ : ℝ, IntegrableOn (fun y₂ : ℝ ↦ (y₁ - y₂) * Real.exp (-y₁ + c) *
      (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c)))) (Set.Iio y₁)) ∧
    Integrable (fun y₁ : ℝ ↦ ∫ y₂ in Set.Iio y₁, (y₁ - y₂) * Real.exp (-y₁ + c) *
      (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c)))) volume ∧
    ∫ y₁ : ℝ, ∫ y₂ in Set.Iio y₁, (y₁ - y₂) * Real.exp (-y₁ + c) *
      (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c))) = 1 := by
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then
      (p.1 - p.2) * Real.exp (-p.1 + c) *
        (Real.exp (-p.2 + c) * Real.exp (-Real.exp (-p.2 + c)))
    else 0
  have hK_nonneg (p : ℝ × ℝ) : 0 ≤ K p := by
    dsimp only [K]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    · exact le_rfl
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    fun_prop
  have htonelli : ∫⁻ y₁ : ℝ, ∫⁻ y₂ : ℝ, ENNReal.ofReal (K (y₁, y₂)) = 1 := by
    rw [lintegral_lintegral_swap hK_meas.ennreal_ofReal.aemeasurable]
    have hinner (y₂ : ℝ) :
        ∫⁻ y₁ : ℝ, ENNReal.ofReal (K (y₁, y₂)) =
          ENNReal.ofReal ((Real.exp (-y₂ + c)) ^ 2 * Real.exp (-Real.exp (-y₂ + c))) := by
      let w : ℝ := Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c))
      have hw : 0 ≤ w := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hcongr : (fun y₁ : ℝ ↦ ENNReal.ofReal (K (y₁, y₂))) =
          (Set.Ioi y₂).indicator (fun y₁ : ℝ ↦
            ENNReal.ofReal ((y₁ - y₂) * Real.exp (-y₁ + c)) * ENNReal.ofReal w) := by
        ext y₁
        by_cases h : y₂ < y₁
        · simp only [K, h, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem, w,
            ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h.le) (Real.exp_pos _).le)]
        · simp only [K, h, ↓reduceIte, Set.mem_Ioi, not_false_eq_true, Set.indicator_of_notMem,
            ENNReal.ofReal_zero]
      have hint_y₁ := integral_Ioi_sub_mul_exp c y₂
      rw [hcongr, lintegral_indicator measurableSet_Ioi,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint_y₁.1
          (ae_restrict_of_forall_mem measurableSet_Ioi fun y₁ hy₁ ↦
            mul_nonneg (sub_nonneg.mpr hy₁.le) (Real.exp_pos _).le),
        hint_y₁.2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      dsimp only [w]
      ring
    simp_rw [hinner]
    have houter := integral_exp_sq_mul_gumbel_eq_one c
    rw [← ofReal_integral_eq_lintegral_ofReal houter.1
      (ae_of_all _ fun y₂ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      houter.2, ENNReal.ofReal_one]
  let T : ℝ → ℝ≥0∞ := fun y₁ ↦ ∫⁻ y₂ : ℝ, ENNReal.ofReal (K (y₁, y₂))
  have hT_meas : Measurable T := hK_meas.ennreal_ofReal.lintegral_prod_right'
  have hT_lt : ∀ᵐ y₁ : ℝ, T y₁ < ⊤ :=
    MeasureTheory.ae_lt_top hT_meas (by rw [show (∫⁻ y₁, T y₁) = 1 from htonelli]; simp)
  have hinner_eq (y₁ : ℝ) :
      T y₁ = ∫⁻ y₂ in Set.Iio y₁, ENNReal.ofReal ((y₁ - y₂) * Real.exp (-y₁ + c) *
        (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c)))) := by
    rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun y₂ ↦ ?_
    by_cases h : y₂ < y₁ <;> simp [K, h]
  have hint_ae : ∀ᵐ y₁ : ℝ, IntegrableOn (fun y₂ : ℝ ↦ (y₁ - y₂) * Real.exp (-y₁ + c) *
      (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c)))) (Set.Iio y₁) := by
    filter_upwards [hT_lt] with y₁ hy₁
    have hm : Measurable (fun y₂ : ℝ ↦ (y₁ - y₂) * Real.exp (-y₁ + c) *
        (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c)))) := by fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Iio fun y₂ hy₂ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hy₂.le) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)), ← hinner_eq y₁]
    exact hy₁
  have hcongr_y₁ : (fun y₁ : ℝ ↦ ∫ y₂ in Set.Iio y₁, (y₁ - y₂) * Real.exp (-y₁ + c) *
      (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c)))) =ᵐ[volume] fun y₁ ↦ (T y₁).toReal := by
    filter_upwards [hT_lt] with y₁ _
    have hm : Measurable (fun y₂ : ℝ ↦ (y₁ - y₂) * Real.exp (-y₁ + c) *
        (Real.exp (-y₂ + c) * Real.exp (-Real.exp (-y₂ + c)))) := by fun_prop
    rw [hinner_eq y₁]
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Iio fun y₂ hy₂ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hy₂.le) (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      hm.aestronglyMeasurable
  have hint_T : Integrable (fun y₁ : ℝ ↦ (T y₁).toReal) volume := by
    refine integrable_toReal_of_lintegral_ne_top hT_meas.aemeasurable ?_
    rw [show (∫⁻ y₁, T y₁) = 1 from htonelli]
    simp
  refine ⟨hint_ae, hint_T.congr hcongr_y₁.symm, ?_⟩
  rw [integral_congr_ae hcongr_y₁, integral_toReal hT_meas.aemeasurable hT_lt, htonelli,
    ENNReal.toReal_one]

/-- Exact expected profit of the winner in a Vickrey auction under `N(0, σ²)` valuation errors
(lines 768–769, 781–782): for every `σ > 0`, `vickreyAuctionMeanGainIntegral σ = 1 - σ²`. -/
theorem vickreyAuctionMeanGainIntegral_eq {σ : ℝ} (hσ : 0 < σ) :
    vickreyAuctionMeanGainIntegral σ = 1 - σ ^ 2 := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have hinner (y₁ y₂ : ℝ) :
      ∫ x : ℝ, vickreyAuctionGain x y₂ * vickreyAuctionDensityAt σ x y₁ y₂ =
        (-(σ ^ 2) * Real.exp (-y₁ + σ ^ 2 / 2)) *
          (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2))) +
        (y₁ - y₂) * Real.exp (-y₁ + σ ^ 2 / 2) *
          (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2))) := by
    have hcongr : (fun x : ℝ ↦ vickreyAuctionGain x y₂ * vickreyAuctionDensityAt σ x y₁ y₂) =
        fun x : ℝ ↦ (Real.exp (-y₁ + σ ^ 2 / 2) *
          (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2)))) *
          ((x - y₂) * gaussianPDFReal (y₁ - σ ^ 2) v x) := by
      ext x
      rw [vickreyAuctionGain_def, vickreyAuctionDensityAt_def,
        exp_neg_mul_gaussianPDFReal_eq hσ x y₁]
      ring
    rw [hcongr, integral_const_mul, (integral_sub_mul_gaussianPDFReal hv (y₁ - σ ^ 2) y₂).2]
    ring
  rw [vickreyAuctionMeanGainIntegral_def]
  simp_rw [hinner]
  obtain ⟨hgap_ae, hgap_int, hgap_val⟩ := integral_vickrey_bidGap_double (σ ^ 2 / 2)
  have hterm1_int : Integrable (fun y₁ : ℝ ↦ -(σ ^ 2) *
      (Real.exp (-y₁ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₁ + σ ^ 2 / 2)))) volume :=
    (integral_shifted_gumbelPDFReal_eq_one (σ ^ 2 / 2)).1.const_mul (-(σ ^ 2))
  have hae_mid : (fun y₁ : ℝ ↦ ∫ y₂ in Set.Iio y₁,
      (-(σ ^ 2) * Real.exp (-y₁ + σ ^ 2 / 2)) *
        (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2))) +
      (y₁ - y₂) * Real.exp (-y₁ + σ ^ 2 / 2) *
        (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2)))) =ᵐ[volume]
      fun y₁ : ℝ ↦ -(σ ^ 2) *
        (Real.exp (-y₁ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₁ + σ ^ 2 / 2))) +
        ∫ y₂ in Set.Iio y₁, (y₁ - y₂) * Real.exp (-y₁ + σ ^ 2 / 2) *
          (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2))) := by
    filter_upwards [hgap_ae] with y₁ hy₁
    have h1_int : IntegrableOn (fun y₂ : ℝ ↦ (-(σ ^ 2) * Real.exp (-y₁ + σ ^ 2 / 2)) *
        (Real.exp (-y₂ + σ ^ 2 / 2) * Real.exp (-Real.exp (-y₂ + σ ^ 2 / 2)))) (Set.Iio y₁) := by
      rw [integrableOn_congr_set_ae Iio_ae_eq_Iic]
      exact (integral_Iic_shifted_gumbelPDFReal (σ ^ 2 / 2) y₁).1.const_mul _
    rw [integral_add h1_int hy₁, integral_const_mul, setIntegral_congr_set Iio_ae_eq_Iic,
      (integral_Iic_shifted_gumbelPDFReal (σ ^ 2 / 2) y₁).2]
    ring
  rw [integral_congr_ae hae_mid, integral_add hterm1_int hgap_int, integral_const_mul,
    (integral_shifted_gumbelPDFReal_eq_one (σ ^ 2 / 2)).2, hgap_val]
  ring

/-- The difference in expected profit between the Vickrey and sealed-bid first-price auction
protocols equals `1` identically across all error scales `σ > 0` (line 783). -/
theorem vickreyAuctionMeanGainIntegral_sub_firstPrice {σ : ℝ} (hσ : 0 < σ) :
    vickreyAuctionMeanGainIntegral σ - firstPriceAuctionMeanGainIntegral σ = 1 := by
  rw [vickreyAuctionMeanGainIntegral_eq hσ, firstPriceAuctionMeanGainIntegral_eq hσ]
  ring

/-- Small-noise limit for the Vickrey auction expected profit: as `σ → 0⁺`,
`vickreyAuctionMeanGainIntegral σ → 1`. -/
theorem tendsto_vickreyAuctionMeanGainIntegral_right :
    Tendsto vickreyAuctionMeanGainIntegral (𝓝[>] 0) (𝓝 1) := by
  have hsq : Tendsto (fun σ : ℝ ↦ 1 - σ ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun σ : ℝ ↦ 1 - σ ^ 2) (𝓝 0) (𝓝 (1 - (0 : ℝ) ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt.tendsto
    norm_num at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact (vickreyAuctionMeanGainIntegral_eq hσ).symm

/-- Exact-knowledge (`σ = 0`) auction expected profits on a Gumbel-Poisson random measure `N`:
the first-price auction yields profit `0` while the Vickrey auction yields expected profit `1`. -/
theorem integral_vickreyAuctionGain_exactKnowledge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ}
    (hN : IsPoissonRandomMeasure P N gumbelIntensity) :
    P[fun ω ↦ firstPriceAuctionGain (gumbelOrderStat (N ω) 0) (gumbelOrderStat (N ω) 0)] = 0 ∧
      P[fun ω ↦ vickreyAuctionGain (gumbelOrderStat (N ω) 0) (gumbelOrderStat (N ω) 1)] = 1 := by
  refine ⟨by simp [firstPriceAuctionGain_def], ?_⟩
  simpa only [vickreyAuctionGain_def] using (integral_gumbelOrderStat_zero_sub_one_eq hN).2.2.2

/-! ### Direct Mecke derivation on a bivariate Poisson random measure `N₂` -/

/-- The top-bid region `{q | μ (ℝ × (q.2, ∞)) = 0}` isolating the winning bidder in a bivariate
point measure `μ` on `(true utility, perceived bid)`. -/
def winnerRegion (μ : Measure (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | μ (Set.univ ×ˢ Set.Ioi q.2) = 0}

theorem winnerRegion_def (μ : Measure (ℝ × ℝ)) :
    winnerRegion μ = {q : ℝ × ℝ | μ (Set.univ ×ˢ Set.Ioi q.2) = 0} :=
  rfl

/-- Winner's true utility extracted from a bivariate point measure `μ` by integrating `p.1` over
`winnerRegion μ`. -/
def winnerTrueUtility (μ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p in winnerRegion μ, p.1 ∂μ

theorem winnerTrueUtility_def (μ : Measure (ℝ × ℝ)) :
    winnerTrueUtility μ = ∫ p in winnerRegion μ, p.1 ∂μ :=
  rfl

/-- Winner's sealed-bid first-price profit extracted from a bivariate point measure `μ` by
integrating `firstPriceAuctionGain p.1 p.2` over `winnerRegion μ`. -/
def winnerFirstPriceGain (μ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p in winnerRegion μ, firstPriceAuctionGain p.1 p.2 ∂μ

theorem winnerFirstPriceGain_def (μ : Measure (ℝ × ℝ)) :
    winnerFirstPriceGain μ = ∫ p in winnerRegion μ, firstPriceAuctionGain p.1 p.2 ∂μ :=
  rfl

/-- Winner's Vickrey (second-price) profit extracted from a bivariate point measure `μ` by
integrating `vickreyAuctionGain p.1 Y_{(2)}` over `winnerRegion μ`. -/
def winnerVickreyGain (μ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p in winnerRegion μ, vickreyAuctionGain p.1 (gumbelOrderStat (μ.map Prod.snd) 1) ∂μ

theorem winnerVickreyGain_def (μ : Measure (ℝ × ℝ)) :
    winnerVickreyGain μ =
      ∫ p in winnerRegion μ, vickreyAuctionGain p.1 (gumbelOrderStat (μ.map Prod.snd) 1) ∂μ :=
  rfl

private lemma measurableSet_winnerRegion_prod :
    MeasurableSet {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.2 (Set.univ ×ˢ Set.Ioi q.1.2) = 0} := by
  have heq : {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.2 (Set.univ ×ˢ Set.Ioi q.1.2) = 0} =
      ⋂ r : ℚ,
        ({q : (ℝ × ℝ) × Measure (ℝ × ℝ) | (r : ℝ) ≤ q.1.2} ∪
          {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.2 (Set.univ ×ˢ Set.Ioi (r : ℝ)) = 0}) := by
    ext ⟨⟨x, y⟩, μ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
    constructor
    · intro h0 r
      rcases le_or_gt (r : ℝ) y with hle | hlt
      · exact Or.inl hle
      · exact Or.inr (measure_mono_null (Set.prod_mono_right (Set.Ioi_subset_Ioi hlt.le)) h0)
    · intro hr
      have hcov : (Set.univ : Set ℝ) ×ˢ Set.Ioi y =
          ⋃ (r : ℚ) (_ : y < (r : ℝ)), (Set.univ : Set ℝ) ×ˢ Set.Ioi (r : ℝ) := by
        ext ⟨u, v⟩
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi, Set.mem_iUnion]
        exact ⟨fun hv ↦ let ⟨r, h1, h2⟩ := exists_rat_btwn hv; ⟨r, h1, h2⟩,
          fun ⟨r, h1, h2⟩ ↦ h1.trans h2⟩
      rw [hcov]
      refine measure_iUnion_null fun r ↦ measure_iUnion_null fun hyr ↦ ?_
      exact (hr r).resolve_left (not_le.mpr hyr)
  rw [heq]
  refine MeasurableSet.iInter fun r ↦ (measurableSet_le measurable_const
    (measurable_snd.comp measurable_fst)).union ?_
  exact measurableSet_eq_fun
    ((Measure.measurable_coe (MeasurableSet.univ.prod measurableSet_Ioi)).comp measurable_snd)
    measurable_const

private lemma measurableSet_winnerRegion (μ : Measure (ℝ × ℝ)) :
    MeasurableSet (winnerRegion μ) :=
  measurableSet_winnerRegion_prod.preimage (measurable_id.prodMk measurable_const)

/-- Mecke formula for the winning bidder `(X_{i*}, Y_{(1)})` of a bivariate Gumbel–Poisson random
measure `N₂` with intensity `gumbelPerceivedIntensity σ` (`σ > 0`): integrating any measurable
nonnegative function `f : ℝ × ℝ → ℝ≥0∞` over `winnerRegion (N₂ ω)` and taking expectation yields
the Lebesgue integral of `f` against `firstPriceAuctionDensityAt σ`. -/
theorem lintegral_winnerRegion_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ))
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ p in winnerRegion (N₂ ω), f p ∂(N₂ ω) ∂P =
      ∫⁻ p : ℝ × ℝ, f p * ENNReal.ofReal (firstPriceAuctionDensityAt σ p.1 p.2)
        ∂(volume.prod volume) := by
  let W : Set ((ℝ × ℝ) × Measure (ℝ × ℝ)) :=
    {q | q.2 (Set.univ ×ˢ Set.Ioi q.1.2) = 0}
  let g : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := W.indicator (fun q ↦ f q.1)
  have hg : Measurable g := (hf.comp measurable_fst).indicator measurableSet_winnerRegion_prod
  have hmecke := hN₂.lintegral_mecke hg
  have hlhs : (∫⁻ ω, ∫⁻ p, g (p, N₂ ω) ∂(N₂ ω) ∂P) =
      ∫⁻ ω, ∫⁻ p in winnerRegion (N₂ ω), f p ∂(N₂ ω) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_indicator (measurableSet_winnerRegion (N₂ ω))]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ winnerRegion (N₂ ω)
    · have hpW : (p, N₂ ω) ∈ W := hp
      simp only [g, Set.indicator_of_mem hpW, Set.indicator_of_mem hp]
    · have hpW : (p, N₂ ω) ∉ W := hp
      simp only [g, Set.indicator_of_notMem hpW, Set.indicator_of_notMem hp]
  have hrhs_inner (p : ℝ × ℝ) :
      ∫⁻ ω, g (p, N₂ ω + Measure.dirac p) ∂P =
        f p * ENNReal.ofReal (Real.exp (-Real.exp (-p.2 + σ ^ 2 / 2))) := by
    have hind : (fun ω ↦ g (p, N₂ ω + Measure.dirac p)) =
        ({ω | N₂ ω (Set.univ ×ˢ Set.Ioi p.2) = 0}).indicator (fun _ ↦ f p) := by
      ext ω
      have hdir : Measure.dirac p (Set.univ ×ˢ Set.Ioi p.2) = 0 := by
        rw [Measure.dirac_apply' _ (MeasurableSet.univ.prod measurableSet_Ioi)]
        simp
      have hiff : (p, N₂ ω + Measure.dirac p) ∈ W ↔ N₂ ω (Set.univ ×ˢ Set.Ioi p.2) = 0 := by
        simp [W, hdir]
      by_cases hω : N₂ ω (Set.univ ×ˢ Set.Ioi p.2) = 0
      · have hω' : ω ∈ {ω | N₂ ω (Set.univ ×ˢ Set.Ioi p.2) = 0} := hω
        simp only [g, Set.indicator_of_mem (hiff.mpr hω), Set.indicator_of_mem hω']
      · have hω' : ω ∉ {ω | N₂ ω (Set.univ ×ˢ Set.Ioi p.2) = 0} := hω
        simp only [g, Set.indicator_of_notMem (mt hiff.mp hω), Set.indicator_of_notMem hω']
    have hm_ev : MeasurableSet {ω | N₂ ω (Set.univ ×ˢ Set.Ioi p.2) = 0} :=
      measurableSet_eq_fun
        ((Measure.measurable_coe (MeasurableSet.univ.prod measurableSet_Ioi)).comp hN₂.measurable)
        measurable_const
    rw [hind, lintegral_indicator_const hm_ev, voidProb_univ_prod_Ioi_ennreal hσ hN₂ p.2]
  rw [← hlhs, hmecke]
  simp_rw [hrhs_inner]
  have hd_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (p.2 - p.1)) := by
    fun_prop
  have hg_meas : Measurable fun p : ℝ × ℝ ↦
      f p * ENNReal.ofReal (Real.exp (-Real.exp (-p.2 + σ ^ 2 / 2))) :=
    hf.mul (by fun_prop)
  rw [gumbelPerceivedIntensity_def, lintegral_withDensity_eq_lintegral_mul _ hd_meas hg_meas]
  refine lintegral_congr fun p ↦ ?_
  dsimp only [Pi.mul_apply]
  have hnn : 0 ≤ Real.exp (-p.1) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (p.2 - p.1) :=
    mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  rw [firstPriceAuctionDensityAt_def, ENNReal.ofReal_mul hnn]
  ring

private lemma aemeasurable_lintegral_winnerRegion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ))
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun ω ↦ ∫⁻ p in winnerRegion (N₂ ω), f p ∂(N₂ ω)) P := by
  let W : Set ((ℝ × ℝ) × Measure (ℝ × ℝ)) := {q | q.2 (Set.univ ×ˢ Set.Ioi q.1.2) = 0}
  let g : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := W.indicator (fun q ↦ f q.1)
  have hg : Measurable g := (hf.comp measurable_fst).indicator measurableSet_winnerRegion_prod
  let B : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.univ ×ˢ Set.Ici (-(n : ℝ))
  have hB_meas (n : ℕ) : MeasurableSet (B n) := MeasurableSet.univ.prod measurableSet_Ici
  let T : ℕ → Measure (ℝ × ℝ) → ℝ≥0∞ := fun n μ ↦
    {μ : Measure (ℝ × ℝ) | μ (B n) < ∞}.indicator (fun μ ↦ ∫⁻ p in B n, g (p, μ) ∂μ) μ
  have hT_meas (n : ℕ) : Measurable (T n) :=
    Measure.measurable_indicator_lt_top_setLIntegral (hB_meas n) hg
  have hsup_meas : Measurable (fun ω ↦ ⨆ n : ℕ, T n (N₂ ω)) :=
    Measurable.iSup fun n ↦ (hT_meas n).comp hN₂.measurable
  have hfin_all : ∀ᵐ ω ∂P, ∀ n : ℕ, N₂ ω (B n) < ∞ := by
    rw [ae_all_iff]
    intro n
    have hlint : ∫⁻ ω, N₂ ω (B n) ∂P = gumbelPerceivedIntensity σ (B n) := by
      have h := hN₂.lintegral_lintegral_eq (f := (B n).indicator 1)
        (measurable_const.indicator (hB_meas n))
      simpa only [lintegral_indicator_one (hB_meas n)] using h
    have hfin_int : gumbelPerceivedIntensity σ (B n) < ∞ := by
      have hpre : B n = Prod.snd ⁻¹' Set.Ici (-(n : ℝ)) := by ext; simp [B]
      rw [hpre, ← Measure.map_apply measurable_snd measurableSet_Ici,
        map_snd_gumbelPerceivedIntensity hσ, smul_apply, smul_eq_mul, gumbelIntensity_Ici]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact MeasureTheory.ae_lt_top
      ((Measure.measurable_coe (hB_meas n)).comp hN₂.measurable) (hlint ▸ hfin_int.ne)
  have htop := ae_gumbelOrderStat_top_iff (Real.exp_pos (σ ^ 2 / 2))
    (isPoissonRandomMeasure_snd_gumbelIntensity hσ hN₂)
  refine hsup_meas.aemeasurable.congr ?_
  filter_upwards [hfin_all, htop] with ω hω_fin hω_top
  have hreg_eq :
      winnerRegion (N₂ ω) = Set.univ ×ˢ Set.Ici (gumbelOrderStat ((N₂ ω).map Prod.snd) 0) := by
    ext ⟨x, y⟩
    have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ioi y = Prod.snd ⁻¹' Set.Ioi y := by ext; simp
    rw [winnerRegion_def, Set.mem_ofPred_eq, hpre,
      ← Measure.map_apply measurable_snd measurableSet_Ioi, hω_top.2.2.2.1 y]
    simp
  have hfull (n : ℕ) : T n (N₂ ω) ≤ ∫⁻ p in winnerRegion (N₂ ω), f p ∂(N₂ ω) := by
    dsimp only [T]
    rw [Set.indicator_of_mem (hω_fin n), ← lintegral_indicator (measurableSet_winnerRegion (N₂ ω))]
    refine (setLIntegral_le_lintegral (B n) _).trans_eq (lintegral_congr fun p ↦ ?_)
    by_cases hp : p ∈ winnerRegion (N₂ ω)
    · have hpW : (p, N₂ ω) ∈ W := hp
      simp only [g, Set.indicator_of_mem hpW, Set.indicator_of_mem hp]
    · have hpW : (p, N₂ ω) ∉ W := hp
      simp only [g, Set.indicator_of_notMem hpW, Set.indicator_of_notMem hp]
  refine le_antisymm (iSup_le hfull) ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-gumbelOrderStat ((N₂ ω).map Prod.snd) 0)
  have hsub : winnerRegion (N₂ ω) ⊆ B n := by
    rw [hreg_eq]
    exact Set.prod_mono_right (Set.Ici_subset_Ici.mpr (by linarith))
  refine le_iSup_of_le n ?_
  dsimp only [T]
  rw [Set.indicator_of_mem (hω_fin n), ← lintegral_indicator (hB_meas n),
    ← lintegral_indicator (measurableSet_winnerRegion (N₂ ω))]
  refine lintegral_mono fun p ↦ ?_
  by_cases hp : p ∈ winnerRegion (N₂ ω)
  · have hpW : (p, N₂ ω) ∈ W := hp
    simp only [g, Set.indicator_of_mem hp, Set.indicator_of_mem (hsub hp), Set.indicator_of_mem hpW,
      le_rfl]
  · simp [hp]

private lemma integrable_abs_firstPrice_prod {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (|p.1 - p.2| * firstPriceAuctionDensityAt σ p.1 p.2)
      ∂(volume.prod volume) < ∞ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have hm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (|p.1 - p.2| * firstPriceAuctionDensityAt σ p.1 p.2) := by
    unfold firstPriceAuctionDensityAt
    fun_prop
  rw [lintegral_prod_symm _ hm.aemeasurable]
  have hid_mem : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal (μ := 0) (v := v) 2
  have habs_int : Integrable (fun z : ℝ ↦ |z| * gaussianPDFReal 0 v z) volume := by
    have h1 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := v) hv).1 (hid_mem.integrable one_le_two).abs
    exact h1.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])
  set C : ℝ := (∫ z : ℝ, |z| * gaussianPDFReal 0 v z) + σ ^ 2
  have hC0 : 0 ≤ C := add_nonneg
    (integral_nonneg fun z ↦ mul_nonneg (abs_nonneg z) (gaussianPDFReal_nonneg _ _ _)) (sq_nonneg σ)
  have hinner_le (y : ℝ) :
      ∫⁻ x : ℝ, ENNReal.ofReal (|x - y| * firstPriceAuctionDensityAt σ x y) ≤
        ENNReal.ofReal
          (C * (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2)))) := by
    have hbound (x : ℝ) :
        |x - y| * firstPriceAuctionDensityAt σ x y ≤
          (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2))) *
            (|x - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v x +
              σ ^ 2 * gaussianPDFReal (y - σ ^ 2) v x) := by
      rw [firstPriceAuctionDensityAt_def, exp_neg_mul_gaussianPDFReal_eq hσ x y]
      have htri : |x - y| ≤ |x - (y - σ ^ 2)| + σ ^ 2 := by
        have hsub : x - y = (x - (y - σ ^ 2)) + -(σ ^ 2) := by ring
        calc |x - y| = |(x - (y - σ ^ 2)) + -(σ ^ 2)| := by rw [hsub]
          _ ≤ |x - (y - σ ^ 2)| + |-(σ ^ 2)| := abs_add_le _ _
          _ = |x - (y - σ ^ 2)| + σ ^ 2 := by rw [abs_neg, abs_of_nonneg (sq_nonneg σ)]
      have hpos : 0 ≤ Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2)) *
          gaussianPDFReal (y - σ ^ 2) v x :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (gaussianPDFReal_nonneg _ _ _)
      nlinarith
    have hshift_abs : Integrable (fun x : ℝ ↦ |x - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v x)
        volume ∧
        ∫ x : ℝ, |x - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v x =
          ∫ z : ℝ, |z| * gaussianPDFReal 0 v z := by
      have hcongr (z : ℝ) :
          |(z + (y - σ ^ 2)) - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v (z + (y - σ ^ 2)) =
            |z| * gaussianPDFReal 0 v z := by
        have hpdf : gaussianPDFReal (y - σ ^ 2) v (z + (y - σ ^ 2)) = gaussianPDFReal 0 v z := by
          simp [gaussianPDFReal]
        rw [add_sub_cancel_right, hpdf]
      have hcomp := habs_int.comp_sub_right (y - σ ^ 2)
      have hint_x : Integrable (fun x : ℝ ↦ |x - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v x)
          volume := by
        refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
        have hpdf : gaussianPDFReal 0 v (x - (y - σ ^ 2)) = gaussianPDFReal (y - σ ^ 2) v x := by
          simp [gaussianPDFReal]
        dsimp only
        rw [hpdf]
      refine ⟨hint_x, ?_⟩
      rw [← integral_add_right_eq_self _ (y - σ ^ 2)]
      simp_rw [hcongr]
    have hsum_int : Integrable (fun x : ℝ ↦
        (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2))) *
          (|x - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v x +
            σ ^ 2 * gaussianPDFReal (y - σ ^ 2) v x)) volume :=
      (hshift_abs.1.add ((integrable_gaussianPDFReal (y - σ ^ 2) v).const_mul (σ ^ 2))).const_mul _
    calc ∫⁻ x : ℝ, ENNReal.ofReal (|x - y| * firstPriceAuctionDensityAt σ x y)
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal
            ((Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2))) *
              (|x - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v x +
                σ ^ 2 * gaussianPDFReal (y - σ ^ 2) v x)) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hbound x)
      _ = ENNReal.ofReal (∫ x : ℝ,
            (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2))) *
              (|x - (y - σ ^ 2)| * gaussianPDFReal (y - σ ^ 2) v x +
                σ ^ 2 * gaussianPDFReal (y - σ ^ 2) v x)) :=
          (ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ fun x ↦
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (add_nonneg (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg _ _ _))
                (mul_nonneg (sq_nonneg σ) (gaussianPDFReal_nonneg _ _ _))))).symm
      _ = ENNReal.ofReal (C * (Real.exp (-y + σ ^ 2 / 2) *
            Real.exp (-Real.exp (-y + σ ^ 2 / 2)))) := by
          rw [integral_const_mul, integral_add hshift_abs.1
            ((integrable_gaussianPDFReal (y - σ ^ 2) v).const_mul (σ ^ 2)),
            hshift_abs.2, integral_const_mul,
            integral_gaussianPDFReal_eq_one (y - σ ^ 2) hv, mul_one]
          congr 1
          dsimp only [C]
          ring
  have houter := integral_shifted_gumbelPDFReal_eq_one (σ ^ 2 / 2)
  calc ∫⁻ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (|x - y| * firstPriceAuctionDensityAt σ x y)
      ≤ ∫⁻ y : ℝ, ENNReal.ofReal
          (C * (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2)))) :=
        lintegral_mono hinner_le
    _ = ENNReal.ofReal (∫ y : ℝ,
          C * (Real.exp (-y + σ ^ 2 / 2) * Real.exp (-Real.exp (-y + σ ^ 2 / 2)))) :=
        (ofReal_integral_eq_lintegral_ofReal (houter.1.const_mul C)
          (ae_of_all _ fun y ↦ mul_nonneg hC0
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Direct Mecke theorem for the sealed-bid first-price auction on a bivariate Gumbel–Poisson
random measure `N₂` with intensity `gumbelPerceivedIntensity σ` (`σ > 0`): the winning bidder's
profit `winnerFirstPriceGain (N₂ ω)` is integrable and has exact expectation `-σ²`. -/
theorem integral_winnerFirstPriceGain_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    Integrable (fun ω ↦ winnerFirstPriceGain (N₂ ω)) P ∧
      P[fun ω ↦ winnerFirstPriceGain (N₂ ω)] = -(σ ^ 2) := by
  let fPos : ℝ × ℝ → ℝ := fun p ↦ max 0 (p.1 - p.2)
  let fNeg : ℝ × ℝ → ℝ := fun p ↦ max 0 (p.2 - p.1)
  have hfPos_m : Measurable fPos := measurable_const.max (measurable_fst.sub measurable_snd)
  have hfNeg_m : Measurable fNeg := measurable_const.max (measurable_snd.sub measurable_fst)
  have hfPos_le (p : ℝ × ℝ) : fPos p ≤ |p.1 - p.2| := max_le (abs_nonneg _) (le_abs_self _)
  have hfNeg_le (p : ℝ × ℝ) : fNeg p ≤ |p.1 - p.2| := by
    rw [abs_sub_comm]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hmecke_pos := lintegral_winnerRegion_eq hσ hN₂ hfPos_m.ennreal_ofReal
  have hmecke_neg := lintegral_winnerRegion_eq hσ hN₂ hfNeg_m.ennreal_ofReal
  have hfin_abs := integrable_abs_firstPrice_prod hσ
  have hfin_pos :
      ∫⁻ ω, ∫⁻ p in winnerRegion (N₂ ω), ENNReal.ofReal (fPos p) ∂(N₂ ω) ∂P < ∞ := by
    rw [hmecke_pos]
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hfin_abs
    rw [← ENNReal.ofReal_mul (le_max_left 0 _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hfPos_le p) (firstPriceAuctionDensityAt_nonneg σ p.1 p.2))
  have hfin_neg :
      ∫⁻ ω, ∫⁻ p in winnerRegion (N₂ ω), ENNReal.ofReal (fNeg p) ∂(N₂ ω) ∂P < ∞ := by
    rw [hmecke_neg]
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hfin_abs
    rw [← ENNReal.ofReal_mul (le_max_left 0 _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hfNeg_le p) (firstPriceAuctionDensityAt_nonneg σ p.1 p.2))
  let TPos : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ p in winnerRegion (N₂ ω), ENNReal.ofReal (fPos p) ∂(N₂ ω)
  let TNeg : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ p in winnerRegion (N₂ ω), ENNReal.ofReal (fNeg p) ∂(N₂ ω)
  have hTPos_am : AEMeasurable TPos P :=
    aemeasurable_lintegral_winnerRegion hσ hN₂ hfPos_m.ennreal_ofReal
  have hTNeg_am : AEMeasurable TNeg P :=
    aemeasurable_lintegral_winnerRegion hσ hN₂ hfNeg_m.ennreal_ofReal
  have hTPos_lt : ∀ᵐ ω ∂P, TPos ω < ∞ := ae_lt_top' hTPos_am hfin_pos.ne
  have hTNeg_lt : ∀ᵐ ω ∂P, TNeg ω < ∞ := ae_lt_top' hTNeg_am hfin_neg.ne
  have hTPos_int : Integrable (fun ω ↦ (TPos ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hTPos_am hfin_pos.ne
  have hTNeg_int : Integrable (fun ω ↦ (TNeg ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hTNeg_am hfin_neg.ne
  have hcongr_gain :
      (fun ω ↦ winnerFirstPriceGain (N₂ ω)) =ᵐ[P] fun ω ↦ (TPos ω).toReal - (TNeg ω).toReal := by
    filter_upwards [hTPos_lt, hTNeg_lt] with ω hpos hneg
    have hint_p : IntegrableOn fPos (winnerRegion (N₂ ω)) (N₂ ω) :=
      ⟨hfPos_m.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ le_max_left 0 _)).mpr hpos⟩
    have hint_n : IntegrableOn fNeg (winnerRegion (N₂ ω)) (N₂ ω) :=
      ⟨hfNeg_m.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ le_max_left 0 _)).mpr hneg⟩
    have hsplit : (fun p : ℝ × ℝ ↦ firstPriceAuctionGain p.1 p.2) = fun p ↦ fPos p - fNeg p := by
      ext p
      rw [firstPriceAuctionGain_def]
      dsimp only [fPos, fNeg]
      rcases le_total p.1 p.2 with h | h
      · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
    rw [winnerFirstPriceGain_def, hsplit, integral_sub hint_p hint_n,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ le_max_left 0 _)
        hfPos_m.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ le_max_left 0 _)
        hfNeg_m.aestronglyMeasurable]
  refine ⟨(hTPos_int.sub hTNeg_int).congr hcongr_gain.symm, ?_⟩
  rw [integral_congr_ae hcongr_gain, integral_sub hTPos_int hTNeg_int,
    integral_toReal hTPos_am hTPos_lt, integral_toReal hTNeg_am hTNeg_lt]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ firstPriceAuctionGain p.1 p.2 * firstPriceAuctionDensityAt σ p.1 p.2)
      (volume.prod volume) := by
    have hm : Measurable fun p : ℝ × ℝ ↦
        firstPriceAuctionGain p.1 p.2 * firstPriceAuctionDensityAt σ p.1 p.2 := by
      unfold firstPriceAuctionGain firstPriceAuctionDensityAt
      fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun p : ℝ × ℝ ↦
        ‖firstPriceAuctionGain p.1 p.2 * firstPriceAuctionDensityAt σ p.1 p.2‖ₑ) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1 - p.2| * firstPriceAuctionDensityAt σ p.1 p.2) := by
      ext p
      rw [firstPriceAuctionGain_def, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (firstPriceAuctionDensityAt_nonneg σ p.1 p.2)]
    rw [hnorm]
    exact hfin_abs
  have hprod_pos : Integrable
      (fun p : ℝ × ℝ ↦ fPos p * firstPriceAuctionDensityAt σ p.1 p.2) (volume.prod volume) := by
    have hm : Measurable fun p : ℝ × ℝ ↦ fPos p * firstPriceAuctionDensityAt σ p.1 p.2 := by
      unfold firstPriceAuctionDensityAt; exact hfPos_m.mul (by fun_prop)
    refine hprod_int.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left 0 _),
      abs_of_nonneg (firstPriceAuctionDensityAt_nonneg σ p.1 p.2),
      Real.norm_eq_abs, abs_mul, firstPriceAuctionGain_def,
      abs_of_nonneg (firstPriceAuctionDensityAt_nonneg σ p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (hfPos_le p) (firstPriceAuctionDensityAt_nonneg σ p.1 p.2)
  have hprod_neg : Integrable
      (fun p : ℝ × ℝ ↦ fNeg p * firstPriceAuctionDensityAt σ p.1 p.2) (volume.prod volume) := by
    have hm : Measurable fun p : ℝ × ℝ ↦ fNeg p * firstPriceAuctionDensityAt σ p.1 p.2 := by
      unfold firstPriceAuctionDensityAt; exact hfNeg_m.mul (by fun_prop)
    refine hprod_int.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left 0 _),
      abs_of_nonneg (firstPriceAuctionDensityAt_nonneg σ p.1 p.2),
      Real.norm_eq_abs, abs_mul, firstPriceAuctionGain_def,
      abs_of_nonneg (firstPriceAuctionDensityAt_nonneg σ p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (hfNeg_le p) (firstPriceAuctionDensityAt_nonneg σ p.1 p.2)
  have hpos_val : (∫⁻ ω, TPos ω ∂P).toReal =
      ∫ p : ℝ × ℝ, fPos p * firstPriceAuctionDensityAt σ p.1 p.2 ∂(volume.prod volume) := by
    dsimp only [TPos]
    have hfPos_nn : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        0 ≤ fPos p * firstPriceAuctionDensityAt σ p.1 p.2 :=
      ae_of_all _ fun p ↦ mul_nonneg (le_max_left 0 _) (firstPriceAuctionDensityAt_nonneg σ p.1 p.2)
    rw [hmecke_pos, integral_eq_lintegral_of_nonneg_ae hfPos_nn hprod_pos.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun p ↦ (ENNReal.ofReal_mul (le_max_left 0 _)).symm
  have hneg_val : (∫⁻ ω, TNeg ω ∂P).toReal =
      ∫ p : ℝ × ℝ, fNeg p * firstPriceAuctionDensityAt σ p.1 p.2 ∂(volume.prod volume) := by
    dsimp only [TNeg]
    have hfNeg_nn : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        0 ≤ fNeg p * firstPriceAuctionDensityAt σ p.1 p.2 :=
      ae_of_all _ fun p ↦ mul_nonneg (le_max_left 0 _) (firstPriceAuctionDensityAt_nonneg σ p.1 p.2)
    rw [hmecke_neg, integral_eq_lintegral_of_nonneg_ae hfNeg_nn hprod_neg.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun p ↦ (ENNReal.ofReal_mul (le_max_left 0 _)).symm
  have hsub_prod :
      (fun p : ℝ × ℝ ↦ fPos p * firstPriceAuctionDensityAt σ p.1 p.2 -
        fNeg p * firstPriceAuctionDensityAt σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ firstPriceAuctionGain p.1 p.2 * firstPriceAuctionDensityAt σ p.1 p.2 := by
    ext p
    rw [firstPriceAuctionGain_def]
    dsimp only [fPos, fNeg]
    rcases le_total p.1 p.2 with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
  rw [hpos_val, hneg_val, ← integral_sub hprod_pos hprod_neg, hsub_prod,
    integral_prod_symm _ hprod_int, ← firstPriceAuctionMeanGainIntegral_def,
    firstPriceAuctionMeanGainIntegral_eq hσ]

private lemma ae_winner_identities {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    ∀ᵐ ω ∂P,
      winnerVickreyGain (N₂ ω) =
        winnerFirstPriceGain (N₂ ω) +
          (gumbelOrderStat ((N₂ ω).map Prod.snd) 0 - gumbelOrderStat ((N₂ ω).map Prod.snd) 1) ∧
      winnerTrueUtility (N₂ ω) =
        winnerFirstPriceGain (N₂ ω) + gumbelOrderStat ((N₂ ω).map Prod.snd) 0 := by
  have htop := ae_gumbelOrderStat_top_iff (Real.exp_pos (σ ^ 2 / 2))
    (isPoissonRandomMeasure_snd_gumbelIntensity hσ hN₂)
  have hmecke_abs := lintegral_winnerRegion_eq hσ hN₂
    (f := fun p ↦ ENNReal.ofReal |p.1 - p.2|) (by fun_prop)
  have hfin_abs : ∫⁻ ω, ∫⁻ p in winnerRegion (N₂ ω), ENNReal.ofReal |p.1 - p.2| ∂(N₂ ω) ∂P < ∞ := by
    rw [hmecke_abs]
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) (integrable_abs_firstPrice_prod hσ)
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  have hlt_abs : ∀ᵐ ω ∂P,
      ∫⁻ p in winnerRegion (N₂ ω), ENNReal.ofReal |p.1 - p.2| ∂(N₂ ω) < ∞ :=
    ae_lt_top' (aemeasurable_lintegral_winnerRegion hσ hN₂ (by fun_prop)) hfin_abs.ne
  filter_upwards [htop, hlt_abs] with ω hω_top hω_abs
  set Y₁ : ℝ := gumbelOrderStat ((N₂ ω).map Prod.snd) 0
  set Y₂ : ℝ := gumbelOrderStat ((N₂ ω).map Prod.snd) 1
  have hreg_eq : winnerRegion (N₂ ω) = Set.univ ×ˢ Set.Ici Y₁ := by
    ext ⟨x, y⟩
    have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ioi y = Prod.snd ⁻¹' Set.Ioi y := by ext; simp
    rw [winnerRegion_def, Set.mem_ofPred_eq, hpre,
      ← Measure.map_apply measurable_snd measurableSet_Ioi, hω_top.2.2.2.1 y]
    simp [Y₁]
  have hreg_one : N₂ ω (winnerRegion (N₂ ω)) = 1 := by
    have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ici Y₁ = Prod.snd ⁻¹' Set.Ici Y₁ := by ext; simp
    rw [hreg_eq, hpre, ← Measure.map_apply measurable_snd measurableSet_Ici]
    exact hω_top.2.1
  have hreg_real : (N₂ ω).real (winnerRegion (N₂ ω)) = 1 := by
    rw [measureReal_def, hreg_one, ENNReal.toReal_one]
  have hIoi_zero : N₂ ω (Set.univ ×ˢ Set.Ioi Y₁) = 0 := by
    have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ioi Y₁ = Prod.snd ⁻¹' Set.Ioi Y₁ := by ext; simp
    rw [hpre, ← Measure.map_apply measurable_snd measurableSet_Ioi]
    exact hω_top.2.2.1
  have hae_snd : ∀ᵐ p ∂((N₂ ω).restrict (winnerRegion (N₂ ω))), p.2 = Y₁ := by
    rw [ae_restrict_iff' (measurableSet_winnerRegion (N₂ ω)), ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hIoi_zero
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hp
    rw [hreg_eq] at hp
    exact ⟨Set.mem_univ _, lt_of_le_of_ne hp.1.2 (Ne.symm hp.2)⟩
  have hfp_int : IntegrableOn (fun p : ℝ × ℝ ↦ firstPriceAuctionGain p.1 p.2)
      (winnerRegion (N₂ ω)) (N₂ ω) := by
    refine ⟨(measurable_fst.sub measurable_snd).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun p : ℝ × ℝ ↦ ‖firstPriceAuctionGain p.1 p.2‖ₑ) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.1 - p.2| := by
      ext p; rw [firstPriceAuctionGain_def, Real.eNorm_eq_ofReal_abs]
    rw [hnorm]
    exact hω_abs
  have hfin_reg : IsFiniteMeasure ((N₂ ω).restrict (winnerRegion (N₂ ω))) :=
    ⟨by rw [Measure.restrict_apply_univ, hreg_one]; simp⟩
  have hvick_ae :
      (fun p : ℝ × ℝ ↦ vickreyAuctionGain p.1 Y₂) =ᵐ[(N₂ ω).restrict (winnerRegion (N₂ ω))]
      fun p : ℝ × ℝ ↦ firstPriceAuctionGain p.1 p.2 + (Y₁ - Y₂) := by
    filter_upwards [hae_snd] with p hp
    rw [vickreyAuctionGain_def, firstPriceAuctionGain_def, hp]
    ring
  have htrue_ae : (fun p : ℝ × ℝ ↦ p.1) =ᵐ[(N₂ ω).restrict (winnerRegion (N₂ ω))]
      fun p : ℝ × ℝ ↦ firstPriceAuctionGain p.1 p.2 + Y₁ := by
    filter_upwards [hae_snd] with p hp
    rw [firstPriceAuctionGain_def, hp]
    ring
  refine ⟨?_, ?_⟩
  · rw [winnerVickreyGain_def, integral_congr_ae hvick_ae,
      integral_add hfp_int (integrable_const _), setIntegral_const, hreg_real, smul_eq_mul,
      one_mul, winnerFirstPriceGain_def]
  · rw [winnerTrueUtility_def, integral_congr_ae htrue_ae,
      integral_add hfp_int (integrable_const _), setIntegral_const, hreg_real, smul_eq_mul,
      one_mul, winnerFirstPriceGain_def]

/-- Direct Mecke theorem for the Vickrey (second-price) auction on a bivariate Gumbel–Poisson
random measure `N₂` with intensity `gumbelPerceivedIntensity σ` (`σ > 0`): the winning bidder's
Vickrey profit `winnerVickreyGain (N₂ ω)` is integrable and has exact expectation `1 - σ²`. -/
theorem integral_winnerVickreyGain_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    Integrable (fun ω ↦ winnerVickreyGain (N₂ ω)) P ∧
      P[fun ω ↦ winnerVickreyGain (N₂ ω)] = 1 - σ ^ 2 := by
  have hfp := integral_winnerFirstPriceGain_eq hσ hN₂
  have hgap := integral_perceivedMax_sub_second_eq_one hσ hN₂
  have hae : (fun ω ↦ winnerVickreyGain (N₂ ω)) =ᵐ[P] fun ω ↦
      winnerFirstPriceGain (N₂ ω) +
        (gumbelOrderStat ((N₂ ω).map Prod.snd) 0 - gumbelOrderStat ((N₂ ω).map Prod.snd) 1) :=
    (ae_winner_identities hσ hN₂).mono fun _ h ↦ h.1
  refine ⟨(hfp.1.add hgap.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hfp.1 hgap.1, hfp.2, hgap.2]
  ring

/-- Direct protocol comparison on any bivariate Gumbel–Poisson random measure `N₂` (`σ > 0`):
the difference between expected Vickrey profit and expected sealed-bid first-price profit is
identically `1` (line 783). -/
theorem integral_winnerVickreyGain_sub_firstPrice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    P[fun ω ↦ winnerVickreyGain (N₂ ω)] - P[fun ω ↦ winnerFirstPriceGain (N₂ ω)] = 1 := by
  rw [(integral_winnerVickreyGain_eq hσ hN₂).2, (integral_winnerFirstPriceGain_eq hσ hN₂).2]
  ring

/-- Direct Mecke derivation of the Section 7.1 choosing-the-best-item expected regret on a
bivariate Gumbel–Poisson random measure `N₂` (`σ > 0`):
`E[X_{(1)} - X_{i*}] = σ² / 2`, matching `bestItemMeanCostIntegral σ`. -/
theorem integral_bestItemRegret_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    Integrable (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.fst) 0 - winnerTrueUtility (N₂ ω)) P ∧
      P[fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.fst) 0 - winnerTrueUtility (N₂ ω)] =
        σ ^ 2 / 2 := by
  have hX₁_law : HasLaw (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.fst) 0) (gumbelMeasure 0 1) P :=
    hasLaw_gumbelOrderStat_zero (isPoissonRandomMeasure_fst_gumbelIntensity hσ hN₂)
  have hX₁_int : Integrable (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.fst) 0) P :=
    (integrable_map_measure aestronglyMeasurable_id hX₁_law.aemeasurable).mp
      (hX₁_law.map_eq.symm ▸ memLp_one_iff_integrable.mp (memLp_id_gumbelMeasure 0 1 1))
  have hX₁_mean : P[fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.fst) 0] =
      Real.eulerMascheroniConstant := by
    rw [hX₁_law.integral_eq, integral_id_gumbelMeasure one_pos]
    simp
  have hY₁ := hasLaw_perceivedMax_gumbelMeasure hσ hN₂
  have hY₁_int : Integrable (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.snd) 0) P :=
    (integrable_map_measure aestronglyMeasurable_id hY₁.1.aemeasurable).mp
      (hY₁.1.map_eq.symm ▸ memLp_one_iff_integrable.mp (memLp_id_gumbelMeasure (σ ^ 2 / 2) 1 1))
  have hfp := integral_winnerFirstPriceGain_eq hσ hN₂
  have hae : (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.fst) 0 - winnerTrueUtility (N₂ ω)) =ᵐ[P]
      fun ω ↦ (gumbelOrderStat ((N₂ ω).map Prod.fst) 0 -
        gumbelOrderStat ((N₂ ω).map Prod.snd) 0) - winnerFirstPriceGain (N₂ ω) := by
    filter_upwards [(ae_winner_identities hσ hN₂).mono fun _ h ↦ h.2] with ω hω
    rw [hω]
    ring
  have hsub_int : Integrable (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.fst) 0 -
      gumbelOrderStat ((N₂ ω).map Prod.snd) 0) P := hX₁_int.sub hY₁_int
  refine ⟨(hsub_int.sub hfp.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub hsub_int hfp.1, integral_sub hX₁_int hY₁_int,
    hX₁_mean, hY₁.2, hfp.2]
  ring

/-- Concrete benchmark values at `σ = 1 / 2` (first-price profit `-1 / 4`, Vickrey profit `3 / 4`)
and `σ = 1` (first-price profit `-1`, Vickrey profit `0`). -/
theorem auctionMeanGain_benchmark_values :
    firstPriceAuctionMeanGainIntegral (1 / 2) = -(1 / 4) ∧
      vickreyAuctionMeanGainIntegral (1 / 2) = 3 / 4 ∧
      firstPriceAuctionMeanGainIntegral 1 = -1 ∧
      vickreyAuctionMeanGainIntegral 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [firstPriceAuctionMeanGainIntegral_eq (by norm_num)]; norm_num
  · rw [vickreyAuctionMeanGainIntegral_eq (by norm_num)]; norm_num
  · rw [firstPriceAuctionMeanGainIntegral_eq zero_lt_one]; norm_num
  · rw [vickreyAuctionMeanGainIntegral_eq zero_lt_one]; norm_num

end Papers.arxiv_2312_10331
