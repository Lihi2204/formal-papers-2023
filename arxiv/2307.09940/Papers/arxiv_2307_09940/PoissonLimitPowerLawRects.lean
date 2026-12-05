module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09940.PoissonLimitBridge
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Power-Law Expected Rectangle Counts and Finite-Dimensional Laplace Limits

This module establishes the Beta representation of the power-law marker density
$f(x) = (1 - \alpha) x^{-\alpha}$ on $(0, 1)$ (`betaMeasure (1 - α) 1` for $0 < \alpha < 1$),
expected rectangle count convergence (`tendsto_powerLaw_rect_expected_count`), joint multi-location
finite-dimensional rectangle Laplace transform convergence (`tendsto_jointPowerLaw_laplace_rects`),
and compact intensity and slice bounds for the power-law regime of Theorem 5 in Fontes, Machado,
and Schinazi (`arXiv:2307.09940`, `main.tex`).

## Main declarations

* `Papers.arxiv_2307_09940.beta_one_sub_one`,
  `Papers.arxiv_2307_09940.betaPDFReal_one_sub_one`,
  `Papers.arxiv_2307_09940.betaMeasure_one_sub_one_Ioo`,
  `Papers.arxiv_2307_09940.not_integrable_inv_betaMeasure_one_sub_one`: identification of the
  power-law marker distribution $f(x) = (1 - \alpha) x^{-\alpha}$ on $(0, 1)$ with
  `ProbabilityTheory.betaMeasure (1 - α) 1` and divergence of $\mathbb{E}[1 / C]$.
* `Papers.arxiv_2307_09940.tendsto_powerLaw_rect_expected_count`: expected rectangle count
  convergence around a location $a > 0$ under the repaired scaling exponent $\beta = 1 + \alpha$.
* `Papers.arxiv_2307_09940.tendsto_jointPowerLaw_laplace_rects`: joint Laplace transform
  convergence across distinct positive locations $a_0, \dots, a_{n-1}$.
* `Papers.arxiv_2307_09940.powerLawIntensityMeasure_slice_eq_zero`,
  `Papers.arxiv_2307_09940.powerLawIntensityMeasure_strip_le`,
  `Papers.arxiv_2307_09940.jointPowerLawIntensityMeasure_slice_eq_zero`,
  `Papers.arxiv_2307_09940.jointPowerLawIntensityMeasure_box_le`,
  `Papers.arxiv_2307_09940.powerLawRescaledPointMeasure_strip_lintegral_le`,
  `Papers.arxiv_2307_09940.powerLawRescaledPointMeasure_slice_lintegral_zero`,
  `Papers.arxiv_2307_09940.jointPowerLawRescaledPointMeasure_box_lintegral_le`,
  `Papers.arxiv_2307_09940.jointPowerLawRescaledPointMeasure_slice_lintegral_zero`: slice nullity
  and compact box intensity bounds for the marginal and stacked power-law point processes.

## Source correspondence

* Section 4.2 (`main.tex` lines 301–316): power-law expected rectangle counts and joint Laplace
  transform limits across multiple positive locations.

## Formalization Notes

* In `main.tex` line 306, the power-law spatial scaling exponent is written as
  $\beta = 1 / (1 - \alpha)$ rather than $\beta = 1 + \alpha$. Under $\beta = 1 / (1 - \alpha) >
  1 + \alpha$ for $0 < \alpha < 1$, the expected rectangle count shrinks by
  $L^{1 + \alpha - \beta} = L^{-\alpha^2 / (1 - \alpha)} \to 0$, whereas under the repaired
  exponent $\beta = 1 + \alpha$ it converges to the stated intensity integral
  $\int_{b_k^i}^{d_k^i} \int_{w_j}^{z_j} \frac{1 - \alpha}{a_i^\alpha} e^{-a_i s} \, ds \, dy$.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2307_09940

/-! ### 1. Beta(1 - α, 1) density and power-law marker distribution -/

/-- Exact value `beta (1 - α) 1 = 1 / (1 - α)` for `α < 1`. -/
theorem beta_one_sub_one {α : ℝ} (hα1 : α < 1) :
    beta (1 - α) 1 = 1 / (1 - α) := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα1
  rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hpos.ne',
    div_mul_cancel_right₀ (Real.Gamma_pos_of_pos hpos).ne', one_div]

/-- For `α < 1`, the real probability density `betaPDFReal (1 - α) 1 x` coincides with
`(1 - α) * x ^ (-α)` on `(0, 1)` and `0` elsewhere. -/
theorem betaPDFReal_one_sub_one {α : ℝ} (hα1 : α < 1) (x : ℝ) :
    betaPDFReal (1 - α) 1 x =
      (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α)) x := by
  rw [betaPDFReal]
  by_cases hx : 0 < x ∧ x < 1
  · rw [ite_eq_left hx, Set.indicator_of_mem (Set.mem_Ioo.mpr hx), beta_one_sub_one hα1,
      one_div_one_div, sub_self, Real.rpow_zero, mul_one, sub_sub_cancel_left]
  · rw [ite_eq_right (fun h ↦ hx h), Set.indicator_of_notMem (fun h ↦ hx (Set.mem_Ioo.mp h))]

/-- For `α < 1`, `betaMeasure (1 - α) 1` is concentrated on `(0, 1)`. -/
theorem betaMeasure_one_sub_one_Ioo {α : ℝ} (hα1 : α < 1) :
    betaMeasure (1 - α) 1 (Set.Ioo (0 : ℝ) 1) = 1 := by
  let _ : IsProbabilityMeasure (betaMeasure (1 - α) 1) :=
    isProbabilityMeasureBeta (sub_pos.mpr hα1) zero_lt_one
  have hcompl : betaMeasure (1 - α) 1 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 - α) 1)
  have huniv := measure_add_measure_compl (s := Set.Ioo (0 : ℝ) 1)
    measurableSet_Ioo (μ := betaMeasure (1 - α) 1)
  rw [hcompl, add_zero, measure_univ] at huniv
  exact huniv

/-- For `0 < α < 1`, `1 / x` is not integrable with respect to `betaMeasure (1 - α) 1`
(i.e. $\mathbb{E}[1 / C] = +\infty$). -/
theorem not_integrable_inv_betaMeasure_one_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ Integrable (fun x : ℝ ↦ 1 / x) (betaMeasure (1 - α) 1) := by
  intro hint
  have hcongr : (fun x : ℝ ↦ (1 : ℝ) / x) =ᵐ[betaMeasure (1 - α) 1]
      fun x : ℝ ↦ x ^ (-1 : ℝ) * (1 - x) ^ (0 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 - α) 1] with x _
    rw [Real.rpow_neg_one, Real.rpow_zero, mul_one, one_div]
  have hint' := (integrable_congr hcongr).mp hint
  rw [TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
    (sub_pos.mpr hα1) zero_lt_one] at hint'
  linarith

private lemma betaMeasure_one_sub_one_eq_withDensity {α : ℝ} (hα1 : α < 1) :
    betaMeasure (1 - α) 1 =
      volume.withDensity (fun x : ℝ ↦
        ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α)) x)) := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  simp_rw [betaPDFReal_one_sub_one hα1]

private lemma integral_exp_neg_mul_eq {w z a : ℝ} (ha : 0 < a) :
    (∫ s in w..z, Real.exp (-(s * a))) =
      (Real.exp (-(w * a)) - Real.exp (-(z * a))) / a := by
  have hderiv : ∀ s ∈ Set.uIcc w z,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t * a)) / a) (Real.exp (-(s * a))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ (-a) * t) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp ((-a) * t) / a)
        (-((Real.exp ((-a) * s)) * (-a)) / a) s := (h1.exp.neg).div_const a
    convert h2 using 1
    · ext t; simp [mul_comm]
    · field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).intervalIntegrable w z)]
  ring

/-! ### 2. Expected rectangle count convergence in the power-law regime -/

/-- Expected rectangle count convergence in the power-law regime (`main.tex` lines 307–311):
when $C \sim \mathrm{Beta}(1 - \alpha, 1)$ ($0 < \alpha < 1$, density $(1 - \alpha) x^{-\alpha}$ on
$(0, 1)$), for $0 < w < z$, $a > 0$, and $b \le d$,
$$\lim_{L \to \infty} \sum_{L w \le \ell \le L z}
  \mathbb{P}\!\left(G_\ell \ge \ell,\, c_\ell \in \left(\frac{a}{L} + \frac{b}{L^{1 + \alpha}},
  \frac{a}{L} + \frac{d}{L^{1 + \alpha}}\right)\right)
= \int_b^d \int_w^z \frac{1 - \alpha}{a^\alpha} e^{-s a} \, ds \, dy.$$ -/
theorem tendsto_powerLaw_rect_expected_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {w z a b d : ℝ} (hw : 0 < w) (hwz : w < z) (ha : 0 < a) (hbd : b ≤ d) :
    Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧
          c ℓ ω ∈ Set.Ioo (a / L + b / L ^ (1 + α)) (a / L + d / L ^ (1 + α))}) atTop
      (𝓝 (∫ _ in b..d, ∫ s in w..z, ((1 - α) / (a ^ α)) * Real.exp (-(s * a)))) := by
  let f : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α))
  have hf_meas : Measurable f :=
    (measurable_const.mul (measurable_id.pow_const (-α))).indicator measurableSet_Ioo
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr hα1.le)
      (Real.rpow_nonneg (Set.mem_Ioo.mp ht).1.le _)) x
  let B : ℝ := max |b| |d| + 1
  have hB_pos : 0 < B := by positivity
  have hb_ge : -B ≤ b := by
    have h1 : -|b| ≤ b := neg_abs_le b
    have h2 : |b| ≤ B := (le_max_left _ _).trans (lt_add_one _).le
    linarith
  have hd_le : d ≤ B := (le_abs_self d).trans ((le_max_right _ _).trans (lt_add_one _).le)
  let F : ℝ → ℝ → ℝ := fun L y ↦
    ((1 - α) / (a + y / L ^ α) ^ (1 + α)) *
      ((1 - (a + y / L ^ α) / L) ^ (⌈L * w⌉₊ - 1) -
        (1 - (a + y / L ^ α) / L) ^ ⌊L * z⌋₊)
  have hev_L : ∀ᶠ L : ℝ in atTop,
      2 * B / a ≤ L ^ α ∧ max (1 / w) (2 * a + 1) ≤ L :=
    ((tendsto_rpow_atTop hα0).eventually_ge_atTop (2 * B / a)).and
      (eventually_ge_atTop (max (1 / w) (2 * a + 1)))
  have h_eq : ∀ᶠ L : ℝ in atTop,
      (∑ ℓ ∈ (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧
          c ℓ ω ∈ Set.Ioo (a / L + b / L ^ (1 + α)) (a / L + d / L ^ (1 + α))}) =
      ∫ y in b..d, F L y := by
    filter_upwards [hev_L] with L ⟨hLα_ge, hL_ge⟩
    have hLw_ge : 1 / w ≤ L := (le_max_left _ _).trans hL_ge
    have h2a1_le : 2 * a + 1 ≤ L := (le_max_right _ _).trans hL_ge
    have hLpos : 0 < L := by linarith
    have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
    have hL1α_pos : 0 < L ^ (1 + α) := Real.rpow_pos_of_pos hLpos (1 + α)
    have hL1α_eq : L ^ (1 + α) = L * L ^ α := by
      rw [Real.rpow_add hLpos 1 α, Real.rpow_one]
    have hLw1 : 1 ≤ L * w := by
      calc (1 : ℝ) = (1 / w) * w := (one_div_mul_cancel hw.ne').symm
        _ ≤ L * w := mul_le_mul_of_nonneg_right hLw_ge hw.le
    have hBLα_le : B / L ^ α ≤ a / 2 := by
      rw [div_le_iff₀ hLα_pos]
      have hmul := mul_le_mul_of_nonneg_right hLα_ge ha.le
      rw [div_mul_cancel₀ _ ha.ne'] at hmul
      linarith
    let u : ℝ := a / L + b / L ^ (1 + α)
    let v : ℝ := a / L + d / L ^ (1 + α)
    have hu_eq : u = (a + b / L ^ α) / L := by
      dsimp only [u]; rw [hL1α_eq]; field_simp [hLpos.ne', hLα_pos.ne']
    have hv_eq : v = (a + d / L ^ α) / L := by
      dsimp only [v]; rw [hL1α_eq]; field_simp [hLpos.ne', hLα_pos.ne']
    have hab_q : a / 2 ≤ a + b / L ^ α := by
      have h1 : -(a / 2) ≤ b / L ^ α := by
        calc -(a / 2) ≤ -(B / L ^ α) := neg_le_neg hBLα_le
          _ = (-B) / L ^ α := by ring
          _ ≤ b / L ^ α := div_le_div_of_nonneg_right hb_ge hLα_pos.le
      linarith
    have had_q : a + d / L ^ α ≤ (3 / 2) * a := by
      have h1 : d / L ^ α ≤ a / 2 :=
        (div_le_div_of_nonneg_right hd_le hLα_pos.le).trans hBLα_le
      linarith
    have hu_pos : 0 < u := by rw [hu_eq]; exact div_pos (by linarith) hLpos
    have huv_le : u ≤ v :=
      add_le_add_right (div_le_div_of_nonneg_right hbd hL1α_pos.le) (a / L)
    have hv_lt1 : v < 1 := by
      rw [hv_eq, div_lt_one hLpos]
      linarith
    let S : Finset ℕ := (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ))
    have hint_term : ∀ ℓ ∈ S,
        Integrable (fun ω ↦ if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v then (1 : ℝ) else 0) P :=
      fun ℓ _ ↦ Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
        ((measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo))
        measurable_const measurable_const)) 1 (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
    have hsum_int : (∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v}) =
        ∫ ω, (∑ ℓ ∈ S, if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v then (1 : ℝ) else 0) ∂P := by
      rw [integral_finsetSum S hint_term]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have heq_ind : (fun ω ↦ if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v then (1 : ℝ) else 0) =
          ({ω | ℓ ≤ G ℓ ω} ∩ c ℓ ⁻¹' Set.Ioo u v).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      have hset_eq : ({ω | ℓ ≤ G ℓ ω} ∩ c ℓ ⁻¹' Set.Ioo u v) =
          {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v} := by ext ω; rfl
      rw [heq_ind, integral_indicator
        ((measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo)),
        setIntegral_const, smul_eq_mul, mul_one, hset_eq]
    rw [hsum_int, expected_rescaled_rect_eq_integral hc_meas hG_meas hc_law hG_cond
      hf_meas hf_nn (betaMeasure_one_sub_one_eq_withDensity hα1)
      hLpos hwz hLw1 hu_pos huv_le hv_lt1.le]
    have hcongr_f : (∫ x in u..v,
          ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x * f x) =
        ∫ x in u..v,
          ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x * ((1 - α) * x ^ (-α)) := by
      rw [intervalIntegral.integral_of_le huv_le, intervalIntegral.integral_of_le huv_le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Set.mem_Ioc] at hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_pos.trans hx.1, lt_of_le_of_lt hx.2 hv_lt1⟩
      simp [f, hx01]
    rw [hcongr_f]
    let M : ℝ := L ^ (1 + α)
    have hM_ne : M ≠ 0 := hL1α_pos.ne'
    let g : ℝ → ℝ := fun x ↦
      ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x * ((1 - α) * x ^ (-α))
    have hcomp1 := intervalIntegral.integral_comp_div
      (f := fun t : ℝ ↦ g (a / L + t)) (a := b) (b := d) hM_ne
    have hcomp2 := intervalIntegral.integral_comp_add_left
      (f := g) (d := a / L) (a := b / M) (b := d / M)
    rw [smul_eq_mul] at hcomp1
    have hsub_var : (∫ x in u..v, g x) =
        ∫ y in b..d, M⁻¹ * g (a / L + y / M) := by
      calc (∫ x in u..v, g x)
          = ∫ t in (b / M)..(d / M), g (a / L + t) := hcomp2.symm
        _ = M⁻¹ * ∫ y in b..d, g (a / L + y / M) := by
            rw [hcomp1, inv_mul_cancel_left₀ hM_ne]
        _ = ∫ y in b..d, M⁻¹ * g (a / L + y / M) :=
            (intervalIntegral.integral_const_mul M⁻¹ _).symm
    refine hsub_var.trans (intervalIntegral.integral_congr fun y hy ↦ ?_)
    rw [Set.uIcc_of_le hbd, Set.mem_Icc] at hy
    let q : ℝ := a + y / L ^ α
    have hq_lo : a / 2 ≤ q := by
      have h1 : -(a / 2) ≤ y / L ^ α := by
        calc -(a / 2) ≤ -(B / L ^ α) := neg_le_neg hBLα_le
          _ = (-B) / L ^ α := by ring
          _ ≤ y / L ^ α := div_le_div_of_nonneg_right (by linarith [abs_le.mp (show |y| ≤ B by
              exact abs_le.mpr ⟨by linarith, by linarith⟩)]) hLα_pos.le
      dsimp only [q]; linarith
    have hq_pos : 0 < q := by linarith
    have hx_eq : a / L + y / M = q / L := by
      dsimp only [M, q]; rw [hL1α_eq]; field_simp [hLpos.ne', hLα_pos.ne']
    have hrpow_div : (q / L) ^ (-α) = q ^ (-α) * L ^ α := by
      rw [Real.div_rpow hq_pos.le hLpos.le (-α), Real.rpow_neg hLpos.le α, div_inv_eq_mul]
    have hq_rpow : q * q ^ α = q ^ (1 + α) := by
      rw [Real.rpow_add hq_pos 1 α, Real.rpow_one]
    have hq_inv : q⁻¹ * q ^ (-α) = (q ^ (1 + α))⁻¹ := by
      rw [Real.rpow_neg hq_pos.le α, ← mul_inv, hq_rpow]
    dsimp only [g, F]
    rw [hx_eq, hrpow_div]
    change M⁻¹ * (((1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊) / (q / L) *
        ((1 - α) * (q ^ (-α) * L ^ α))) =
      ((1 - α) / q ^ (1 + α)) *
        ((1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊)
    have hpre : M⁻¹ * ((q / L)⁻¹ * (q ^ (-α) * L ^ α)) = (q ^ (1 + α))⁻¹ := by
      rw [inv_div]
      calc M⁻¹ * ((L / q) * (q ^ (-α) * L ^ α))
          = (L⁻¹ * (L ^ α)⁻¹) * ((L * q⁻¹) * (q ^ (-α) * L ^ α)) := by
            dsimp only [M]; rw [hL1α_eq, mul_inv, div_eq_mul_inv]
        _ = (L⁻¹ * L) * ((L ^ α)⁻¹ * L ^ α) * (q⁻¹ * q ^ (-α)) := by ring
        _ = 1 * 1 * (q ^ (1 + α))⁻¹ := by
            rw [inv_mul_cancel₀ hLpos.ne', inv_mul_cancel₀ hLα_pos.ne', hq_inv]
        _ = (q ^ (1 + α))⁻¹ := by ring
    calc M⁻¹ * (((1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊) / (q / L) *
          ((1 - α) * (q ^ (-α) * L ^ α)))
        = (1 - α) * (M⁻¹ * ((q / L)⁻¹ * (q ^ (-α) * L ^ α))) *
            ((1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊) := by
          rw [div_eq_mul_inv (a := _ - _)]; ring
      _ = ((1 - α) / q ^ (1 + α)) *
            ((1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊) := by
          rw [hpre, ← div_eq_mul_inv]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  let Cdom : ℝ := 2 * (1 - α) / (a / 2) ^ (1 + α)
  have hlim_pt : Tendsto (fun L : ℝ ↦ ∫ y in b..d, F L y) atTop
      (𝓝 (∫ _ in b..d, ((1 - α) / a ^ (1 + α)) *
        (Real.exp (w * (-a)) - Real.exp (z * (-a))))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Cdom) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun L ↦ ?_
      have hmeas_q : Measurable (fun y : ℝ ↦ a + y / L ^ α) :=
        measurable_const.add (measurable_id.div_const _)
      have hmeas_1 : Measurable (fun y : ℝ ↦ (1 - α) / (a + y / L ^ α) ^ (1 + α)) :=
        measurable_const.div (hmeas_q.pow_const _)
      have hmeas_2 : Measurable (fun y : ℝ ↦
          (1 - (a + y / L ^ α) / L) ^ (⌈L * w⌉₊ - 1) -
            (1 - (a + y / L ^ α) / L) ^ ⌊L * z⌋₊) :=
        ((measurable_const.sub (hmeas_q.div_const L)).pow_const _).sub
          ((measurable_const.sub (hmeas_q.div_const L)).pow_const _)
      exact (hmeas_1.mul hmeas_2).aestronglyMeasurable
    · filter_upwards [hev_L] with L ⟨hLα_ge, hL_ge⟩
      have h2a1_le : 2 * a + 1 ≤ L := (le_max_right _ _).trans hL_ge
      have hLpos : 0 < L := by linarith
      have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
      have hBLα_le : B / L ^ α ≤ a / 2 := by
        rw [div_le_iff₀ hLα_pos]
        have hmul := mul_le_mul_of_nonneg_right hLα_ge ha.le
        rw [div_mul_cancel₀ _ ha.ne'] at hmul
        linarith
      refine ae_of_all _ fun y hy ↦ ?_
      rw [Set.uIoc_of_le hbd] at hy
      have hyB : |y| ≤ B := abs_le.mpr ⟨by linarith [hy.1, hb_ge], by linarith [hy.2, hd_le]⟩
      let q : ℝ := a + y / L ^ α
      have hq_lo : a / 2 ≤ q := by
        have h1 : -(a / 2) ≤ y / L ^ α := by
          calc -(a / 2) ≤ -(B / L ^ α) := neg_le_neg hBLα_le
            _ = (-B) / L ^ α := by ring
            _ ≤ y / L ^ α := div_le_div_of_nonneg_right (abs_le.mp hyB).1 hLα_pos.le
        dsimp only [q]; linarith
      have hq_hi : q ≤ (3 / 2) * a := by
        have h1 : y / L ^ α ≤ a / 2 :=
          (div_le_div_of_nonneg_right (abs_le.mp hyB).2 hLα_pos.le).trans hBLα_le
        dsimp only [q]; linarith
      have hq_pos : 0 < q := by linarith
      have hqL_nn : 0 ≤ q / L := div_nonneg hq_pos.le hLpos.le
      have hqL_le1 : q / L ≤ 1 := (div_le_one hLpos).mpr (by linarith)
      have habs1 : |1 - q / L| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hp1 : |(1 - q / L) ^ (⌈L * w⌉₊ - 1)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) habs1
      have hp2 : |(1 - q / L) ^ ⌊L * z⌋₊| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) habs1
      have hdiff_le : |(1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊| ≤ 2 := by
        calc |(1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊|
            ≤ |(1 - q / L) ^ (⌈L * w⌉₊ - 1)| + |(1 - q / L) ^ ⌊L * z⌋₊| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add hp1 hp2
          _ = 2 := by norm_num
      have hrpow_pos : 0 < (a / 2) ^ (1 + α) := Real.rpow_pos_of_pos (half_pos ha) (1 + α)
      have hrpow_le : (a / 2) ^ (1 + α) ≤ q ^ (1 + α) :=
        Real.rpow_le_rpow (half_pos ha).le hq_lo (by linarith)
      have hpre_nn : 0 ≤ (1 - α) / q ^ (1 + α) :=
        div_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg hq_pos.le _)
      have hpre_le : (1 - α) / q ^ (1 + α) ≤ (1 - α) / (a / 2) ^ (1 + α) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hα1.le) hrpow_pos hrpow_le
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpre_nn]
      calc ((1 - α) / q ^ (1 + α)) *
            |(1 - q / L) ^ (⌈L * w⌉₊ - 1) - (1 - q / L) ^ ⌊L * z⌋₊|
          ≤ ((1 - α) / (a / 2) ^ (1 + α)) * 2 :=
            mul_le_mul hpre_le hdiff_le (abs_nonneg _)
              (div_nonneg (sub_nonneg.mpr hα1.le) hrpow_pos.le)
        _ = Cdom := by dsimp only [Cdom]; ring
    · refine ae_of_all _ fun y _ ↦ ?_
      have hq_lim : Tendsto (fun L : ℝ ↦ a + y / L ^ α) atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0))
      have hpow_lim : Tendsto (fun L : ℝ ↦ (a + y / L ^ α) ^ (1 + α))
          atTop (𝓝 (a ^ (1 + α))) :=
        (Real.continuousAt_rpow_const a (1 + α) (Or.inl ha.ne')).tendsto.comp hq_lim
      have hpre_lim : Tendsto (fun L : ℝ ↦ (1 - α) / (a + y / L ^ α) ^ (1 + α))
          atTop (𝓝 ((1 - α) / a ^ (1 + α))) :=
        tendsto_const_nhds.div hpow_lim (Real.rpow_pos_of_pos ha (1 + α)).ne'
      have hv_lim : Tendsto (fun L : ℝ ↦ -(a + y / L ^ α)) atTop (𝓝 (-a)) := hq_lim.neg
      have h1 : Tendsto (fun L : ℝ ↦ (1 + (-(a + y / L ^ α)) / L) ^ (⌈L * w⌉₊ - 1))
          atTop (𝓝 (Real.exp (w * (-a)))) :=
        tendsto_one_add_div_rpow_nat hv_lim (tendsto_natCeil_sub_one_div hw) tendsto_id
      have h2 : Tendsto (fun L : ℝ ↦ (1 + (-(a + y / L ^ α)) / L) ^ ⌊L * z⌋₊)
          atTop (𝓝 (Real.exp (z * (-a)))) :=
        tendsto_one_add_div_rpow_nat hv_lim
          (tendsto_natFloor_div (hw.le.trans hwz.le)) tendsto_id
      have hsub : Tendsto (fun L : ℝ ↦
          (1 - (a + y / L ^ α) / L) ^ (⌈L * w⌉₊ - 1) -
            (1 - (a + y / L ^ α) / L) ^ ⌊L * z⌋₊)
          atTop (𝓝 (Real.exp (w * (-a)) - Real.exp (z * (-a)))) := by
        have hcongr : (fun L : ℝ ↦
            (1 - (a + y / L ^ α) / L) ^ (⌈L * w⌉₊ - 1) -
              (1 - (a + y / L ^ α) / L) ^ ⌊L * z⌋₊) =
            fun L : ℝ ↦
              (1 + (-(a + y / L ^ α)) / L) ^ (⌈L * w⌉₊ - 1) -
                (1 + (-(a + y / L ^ α)) / L) ^ ⌊L * z⌋₊ := by
          ext L; ring
        rw [hcongr]
        exact h1.sub h2
      exact hpre_lim.mul hsub
  have hinner : (∫ s in w..z, ((1 - α) / (a ^ α)) * Real.exp (-(s * a))) =
      ((1 - α) / a ^ (1 + α)) * (Real.exp (w * (-a)) - Real.exp (z * (-a))) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_eq ha,
      Real.rpow_add ha 1 α, Real.rpow_one]
    simp only [mul_neg]
    ring
  simpa only [hinner] using hlim_pt

/-! ### 3. Slice nullity, compact intensity bounds, and joint Laplace transform limits -/

private lemma betaMeasure_one_sub_one_singleton {α : ℝ} (x : ℝ) :
    betaMeasure (1 - α) 1 {x} = 0 := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

private lemma betaMeasure_one_sub_one_Icc_le {α a L b d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hL : 0 < L) (hbd : b ≤ d)
    (hlow : a / 2 ≤ a + b / L ^ α) :
    betaMeasure (1 - α) 1
        (Set.Icc (a / L + b / L ^ (1 + α)) (a / L + d / L ^ (1 + α))) ≤
      ENNReal.ofReal ((1 - α) * (a / 2) ^ (-α) * (d - b) / L) := by
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  have hL1α_pos : 0 < L ^ (1 + α) := Real.rpow_pos_of_pos hL (1 + α)
  have hL1α_eq : L ^ (1 + α) = L * L ^ α := by
    rw [Real.rpow_add hL 1 α, Real.rpow_one]
  let u : ℝ := a / L + b / L ^ (1 + α)
  let v : ℝ := a / L + d / L ^ (1 + α)
  have hu_eq : u = (a + b / L ^ α) / L := by
    dsimp only [u]; rw [hL1α_eq]; field_simp [hL.ne', hLα_pos.ne']
  have hu_lo : (a / 2) / L ≤ u := by
    rw [hu_eq]; exact div_le_div_of_nonneg_right hlow hL.le
  have haL_pos : 0 < (a / 2) / L := div_pos (half_pos ha) hL
  have huv : u ≤ v :=
    add_le_add_right (div_le_div_of_nonneg_right hbd hL1α_pos.le) (a / L)
  let M : ℝ := (1 - α) * (a / 2) ^ (-α) * L ^ α
  have hM_nn : 0 ≤ M := by positivity
  rw [betaMeasure_one_sub_one_eq_withDensity hα1, withDensity_apply _ measurableSet_Icc]
  calc ∫⁻ x in Set.Icc u v,
        ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α)) x)
      ≤ ∫⁻ _ in Set.Icc u v, ENNReal.ofReal M := by
        refine setLIntegral_mono_ae measurable_const.aemeasurable
          (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
        by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx01]
          have hpow : x ^ (-α) ≤ ((a / 2) / L) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos haL_pos (hu_lo.trans hx.1) (neg_nonpos.mpr hα0.le)
          have hpow_eq : ((a / 2) / L) ^ (-α) = (a / 2) ^ (-α) * L ^ α := by
            rw [Real.div_rpow (half_pos ha).le hL.le (-α), Real.rpow_neg hL.le α, div_inv_eq_mul]
          have hmul := mul_le_mul_of_nonneg_left (hpow.trans_eq hpow_eq)
            (sub_nonneg.mpr hα1.le)
          simpa [M, mul_assoc] using hmul
        · rw [Set.indicator_of_notMem hx01]
          exact hM_nn
    _ = ENNReal.ofReal M * volume (Set.Icc u v) := by
        rw [setLIntegral_const, mul_comm]
    _ = ENNReal.ofReal M * ENNReal.ofReal (v - u) := by
        rw [Real.volume_Icc]
    _ = ENNReal.ofReal (M * (v - u)) :=
        (ENNReal.ofReal_mul hM_nn).symm
    _ = ENNReal.ofReal ((1 - α) * (a / 2) ^ (-α) * (d - b) / L) := by
        congr 1
        have hvu : v - u = (d - b) / L ^ (1 + α) := by
          dsimp only [u, v]; ring
        rw [hvu, hL1α_eq]
        dsimp only [M]
        field_simp [hL.ne', hLα_pos.ne']

/-- Horizontal slices `p.2 = c` have zero `powerLawIntensityMeasure`. -/
theorem powerLawIntensityMeasure_slice_eq_zero (α a c : ℝ) :
    powerLawIntensityMeasure α a {p : ℝ≥0 × ℝ | p.2 = c} = 0 := by
  have heq : {p : ℝ≥0 × ℝ | p.2 = c} = Set.univ ×ˢ ({c} : Set ℝ) := by
    ext ⟨s, y⟩; simp
  rw [heq, powerLawIntensityMeasure_def,
    withDensity_apply _ (MeasurableSet.univ.prod (measurableSet_singleton c))]
  have hprod0 : (TauCeti.nnvolume.prod volume) (Set.univ ×ˢ ({c} : Set ℝ)) = 0 := by
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact setLIntegral_measure_zero _ _ hprod0

/-- Intensity measure upper bound for `powerLawIntensityMeasure` on strips
`{p | u ≤ p.1 ∧ p.1 ≤ v ∧ b ≤ p.2 ∧ p.2 ≤ d}` (`α < 1`, `0 < a`, `0 ≤ u ≤ v`). -/
theorem powerLawIntensityMeasure_strip_le {α a u v b d : ℝ}
    (hα1 : α < 1) (ha : 0 < a) (hu : 0 ≤ u) (huv : u ≤ v) :
    powerLawIntensityMeasure α a
        {p : ℝ≥0 × ℝ | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ b ≤ p.2 ∧ p.2 ≤ d} ≤
      ENNReal.ofReal ((1 - α) / (a ^ α) * (v - u) * (d - b)) := by
  let E : Set (ℝ≥0 × ℝ) :=
    {p : ℝ≥0 × ℝ | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ b ≤ p.2 ∧ p.2 ≤ d}
  have hE_split : E =
      ({p : ℝ≥0 × ℝ | u ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ v}) ∩
        ({p : ℝ≥0 × ℝ | b ≤ p.2} ∩ {p : ℝ≥0 × ℝ | p.2 ≤ d}) := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      ((measurable_snd measurableSet_Ici).inter (measurable_snd measurableSet_Iic))
  rw [powerLawIntensityMeasure_def, withDensity_apply _ hE_meas]
  let u0 : ℝ≥0 := ⟨u, hu⟩
  let v0 : ℝ≥0 := ⟨v, hu.trans huv⟩
  let C : ℝ := (1 - α) / (a ^ α)
  have hC_nn : 0 ≤ C := div_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg ha.le α)
  calc ∫⁻ p in E, ENNReal.ofReal ((1 - α) / (a ^ α) * Real.exp (-((p.1 : ℝ) * a)))
        ∂(TauCeti.nnvolume.prod volume)
      ≤ ∫⁻ _ in E, ENNReal.ofReal C ∂(TauCeti.nnvolume.prod volume) :=
        setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun p _ ↦
          ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC_nn
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.1.2 ha.le)))))
    _ = ENNReal.ofReal C * (TauCeti.nnvolume.prod volume) E := by
        rw [setLIntegral_const, mul_comm]
    _ = ENNReal.ofReal C * (TauCeti.nnvolume (Set.Icc u0 v0) * volume (Set.Icc b d)) := by
        have heq : E = Set.Icc u0 v0 ×ˢ Set.Icc b d := by
          ext ⟨s, y⟩
          exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨Subtype.coe_le_coe.mp h1, Subtype.coe_le_coe.mp h2⟩,
              ⟨h3, h4⟩⟩,
            fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Subtype.coe_le_coe.mpr h1, Subtype.coe_le_coe.mpr h2,
              h3, h4⟩⟩
        rw [heq, Measure.prod_prod]
    _ = ENNReal.ofReal ((1 - α) / (a ^ α) * (v - u) * (d - b)) := by
        rw [TauCeti.nnvolume_Icc, Real.volume_Icc, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_mul hC_nn]
        congr 1
        have hsub_eq : ((v0 : ℝ) - (u0 : ℝ)) = v - u := rfl
        rw [NNReal.coe_sub (show u0 ≤ v0 from huv), hsub_eq]
        dsimp only [C]
        ring

private lemma powerLawIntensityMeasure_real_rect_Ioo {α a w z b d : ℝ}
    (hα1 : α < 1) (ha : 0 < a) (hw : 0 ≤ w) (hwz : w ≤ z) (hbd : b ≤ d) :
    (powerLawIntensityMeasure α a).real
        {p : ℝ≥0 × ℝ | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ b < p.2 ∧ p.2 < d} =
      ∫ _ in b..d, ∫ s in w..z, ((1 - α) / (a ^ α)) * Real.exp (-(s * a)) := by
  let E_open : Set (ℝ≥0 × ℝ) :=
    {p : ℝ≥0 × ℝ | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ b < p.2 ∧ p.2 < d}
  let E_closed : Set (ℝ≥0 × ℝ) :=
    {p : ℝ≥0 × ℝ | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ b ≤ p.2 ∧ p.2 ≤ d}
  have hsub : E_open ⊆ E_closed := fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
  have hdiff_sub : E_closed \ E_open ⊆
      {p : ℝ≥0 × ℝ | p.2 = b} ∪ {p : ℝ≥0 × ℝ | p.2 = d} := by
    rintro ⟨s, y⟩ ⟨⟨hsw, hsz, hyb, hyd⟩, hnot⟩
    by_cases hb_eq : y = b
    · exact Or.inl hb_eq
    · have hyb_lt : b < y := lt_of_le_of_ne hyb (Ne.symm hb_eq)
      by_cases hyd_eq : y = d
      · exact Or.inr hyd_eq
      · exact False.elim (hnot ⟨hsw, hsz, hyb_lt, lt_of_le_of_ne hyd hyd_eq⟩)
  have hdiff_zero : powerLawIntensityMeasure α a (E_closed \ E_open) = 0 := by
    refine le_antisymm ?_ bot_le
    calc powerLawIntensityMeasure α a (E_closed \ E_open)
        ≤ powerLawIntensityMeasure α a
            ({p : ℝ≥0 × ℝ | p.2 = b} ∪ {p : ℝ≥0 × ℝ | p.2 = d}) :=
          measure_mono hdiff_sub
      _ ≤ powerLawIntensityMeasure α a {p : ℝ≥0 × ℝ | p.2 = b} +
            powerLawIntensityMeasure α a {p : ℝ≥0 × ℝ | p.2 = d} :=
          measure_union_le _ _
      _ = 0 := by
          rw [powerLawIntensityMeasure_slice_eq_zero α a b,
            powerLawIntensityMeasure_slice_eq_zero α a d, add_zero]
  have hE_open_split : E_open =
      ({p : ℝ≥0 × ℝ | w ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ z}) ∩
        ({p : ℝ≥0 × ℝ | b < p.2} ∩ {p : ℝ≥0 × ℝ | p.2 < d}) := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_open_meas : MeasurableSet E_open := by
    rw [hE_open_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      ((measurable_snd measurableSet_Ioi).inter (measurable_snd measurableSet_Iio))
  have hE_closed_split : E_closed =
      ({p : ℝ≥0 × ℝ | w ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ z}) ∩
        ({p : ℝ≥0 × ℝ | b ≤ p.2} ∩ {p : ℝ≥0 × ℝ | p.2 ≤ d}) := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_closed_meas : MeasurableSet E_closed := by
    rw [hE_closed_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      ((measurable_snd measurableSet_Ici).inter (measurable_snd measurableSet_Iic))
  have hmeas_eq : (powerLawIntensityMeasure α a).real E_open =
      (powerLawIntensityMeasure α a).real E_closed := by
    have hunion : E_closed = E_open ∪ (E_closed \ E_open) := (Set.union_sdiff_cancel hsub).symm
    rw [Measure.real, Measure.real]
    conv_rhs => rw [hunion, measure_union disjoint_sdiff_self_right
      (hE_closed_meas.diff hE_open_meas), hdiff_zero, add_zero]
  rw [hmeas_eq]
  change ((TauCeti.nnvolume.prod volume).withDensity
      (fun p : ℝ≥0 × ℝ ↦ ENNReal.ofReal ((1 - α) / (a ^ α) * Real.exp (-((p.1 : ℝ) * a))))).real
      {p : ℝ≥0 × ℝ | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ b ≤ p.2 ∧ p.2 ≤ d} =
    ∫ y in b..d, ∫ s in w..z, ((1 - α) / (a ^ α)) * Real.exp (-(s * a))
  exact nnvolume_prod_volume_real_rect
    (g := fun s _ : ℝ ↦ ((1 - α) / (a ^ α)) * Real.exp (-(s * a))) hw hwz hbd
    (continuous_const.mul (Real.continuous_exp.comp (continuous_fst.mul continuous_const).neg))
    (fun _ _ _ _ ↦ mul_nonneg (div_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg ha.le α))
      (Real.exp_pos _).le)

private lemma measure_finsetSum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (E : Set X) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- Horizontal slices `p.2.2 = c` have zero `jointPowerLawIntensityMeasure`. -/
theorem jointPowerLawIntensityMeasure_slice_eq_zero (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    jointPowerLawIntensityMeasure α a {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 = c} = 0 := by
  let E : Set (Fin n × (ℝ≥0 × ℝ)) := {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 = c}
  have hE_meas : MeasurableSet E :=
    (measurable_snd.comp measurable_snd) (measurableSet_singleton c)
  rw [jointPowerLawIntensityMeasure_def, measure_finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Measure.map_apply measurable_prodMk_left hE_meas]
  have hpre : Prod.mk i ⁻¹' E = {q : ℝ≥0 × ℝ | q.2 = c} := rfl
  rw [hpre, powerLawIntensityMeasure_slice_eq_zero]

/-- Intensity measure upper bound for `jointPowerLawIntensityMeasure` on boxes
`{p | u ≤ p.2.1 ∧ p.2.1 ≤ v ∧ b ≤ p.2.2 ∧ p.2.2 ≤ d}`. -/
theorem jointPowerLawIntensityMeasure_box_le {α : ℝ} (hα1 : α < 1) {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {u v b d : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbd : b ≤ d) :
    jointPowerLawIntensityMeasure α a
        {p : Fin n × (ℝ≥0 × ℝ) | u ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ v ∧ b ≤ p.2.2 ∧ p.2.2 ≤ d} ≤
      ENNReal.ofReal ((∑ i : Fin n, (1 - α) / (a i ^ α)) * (v - u) * (d - b)) := by
  let E : Set (Fin n × (ℝ≥0 × ℝ)) :=
    {p : Fin n × (ℝ≥0 × ℝ) | u ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ v ∧ b ≤ p.2.2 ∧ p.2.2 ≤ d}
  have hE_split : E =
      ({p : Fin n × (ℝ≥0 × ℝ) | u ≤ (p.2.1 : ℝ)} ∩
        {p : Fin n × (ℝ≥0 × ℝ) | (p.2.1 : ℝ) ≤ v}) ∩
      ({p : Fin n × (ℝ≥0 × ℝ) | b ≤ p.2.2} ∩ {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 ≤ d}) := by
    ext ⟨i, s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_split]
    exact (((NNReal.continuous_coe.measurable.comp
        (measurable_fst.comp measurable_snd)) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp
        (measurable_fst.comp measurable_snd)) measurableSet_Iic)).inter
      (((measurable_snd.comp measurable_snd) measurableSet_Ici).inter
        ((measurable_snd.comp measurable_snd) measurableSet_Iic))
  rw [jointPowerLawIntensityMeasure_def, measure_finsetSum_apply]
  have hterm : ∀ i : Fin n,
      (powerLawIntensityMeasure α (a i)).map (Prod.mk i) E ≤
        ENNReal.ofReal ((1 - α) / (a i ^ α) * (v - u) * (d - b)) := fun i ↦ by
    rw [Measure.map_apply measurable_prodMk_left hE_meas]
    have hpre : Prod.mk i ⁻¹' E =
        {q : ℝ≥0 × ℝ | u ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ v ∧ b ≤ q.2 ∧ q.2 ≤ d} := rfl
    rw [hpre]
    exact powerLawIntensityMeasure_strip_le hα1 (ha i) hu huv
  calc ∑ i : Fin n, (powerLawIntensityMeasure α (a i)).map (Prod.mk i) E
      ≤ ∑ i : Fin n, ENNReal.ofReal ((1 - α) / (a i ^ α) * (v - u) * (d - b)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ENNReal.ofReal (∑ i : Fin n, (1 - α) / (a i ^ α) * (v - u) * (d - b)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (mul_nonneg
          (div_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg (ha i).le α))
          (sub_nonneg.mpr huv)) (sub_nonneg.mpr hbd)).symm
    _ = ENNReal.ofReal ((∑ i : Fin n, (1 - α) / (a i ^ α)) * (v - u) * (d - b)) := by
        congr 1
        simp_rw [← Finset.sum_mul]

private lemma toMeasure_powerLawRescaledPointMeasure_apply
    {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (α a : ℝ) {L : ℝ} (hL : 0 < L) (ω : Ω)
    {E : Set (ℝ≥0 × ℝ)} (hE : MeasurableSet E) :
    (powerLawRescaledPointMeasure c G α a L ω : Measure (ℝ≥0 × ℝ)) E =
      ∑' k : ℕ, if k ≤ G k ω then
        E.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (Real.toNNReal ((k : ℝ) / L), L ^ (1 + α) * (c k ω - a / L)) else 0 := by
  have hmap : Measurable (fun p : ℕ × ℝ ↦
      (Real.toNNReal ((p.1 : ℝ) / L), L ^ (1 + α) * (p.2 - a / L))) := by
    fun_prop
  rw [toMeasure_powerLawRescaledPointMeasure_of_pos c G α a hL ω, Measure.map_apply hmap hE,
    limitPointMeasure_apply c G ω (hmap hE)]
  rfl

/-- Expected mass bound for `powerLawRescaledPointMeasure` over any strip
`{p | u ≤ p.1 ∧ p.1 ≤ v ∧ b ≤ p.2 ∧ p.2 ≤ d}` when `0 < L` and `a / 2 ≤ a + b / L ^ α`. -/
theorem powerLawRescaledPointMeasure_strip_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    {L : ℝ} (hL : 0 < L) {u v b d : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbd : b ≤ d)
    (hlow : a / 2 ≤ a + b / L ^ α) :
    (∫⁻ ω, (powerLawRescaledPointMeasure c G α a L ω : Measure (ℝ≥0 × ℝ))
        {p : ℝ≥0 × ℝ | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ b ≤ p.2 ∧ p.2 ≤ d} ∂P) ≤
      ENNReal.ofReal ((1 - α) * (a / 2) ^ (-α) * (d - b) * (v - u + 1 / L)) := by
  let E : Set (ℝ≥0 × ℝ) :=
    {p : ℝ≥0 × ℝ | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ b ≤ p.2 ∧ p.2 ≤ d}
  have hE_split : E =
      ({p : ℝ≥0 × ℝ | u ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ v}) ∩
        ({p : ℝ≥0 × ℝ | b ≤ p.2} ∩ {p : ℝ≥0 × ℝ | p.2 ≤ d}) := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      ((measurable_snd measurableSet_Ici).inter (measurable_snd measurableSet_Iic))
  have hL1α_pos : 0 < L ^ (1 + α) := Real.rpow_pos_of_pos hL (1 + α)
  let u_c : ℝ := a / L + b / L ^ (1 + α)
  let v_c : ℝ := a / L + d / L ^ (1 + α)
  let S : Finset ℕ := (Finset.range (⌊L * v⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * u ≤ (ℓ : ℝ))
  let B : ℕ → Set Ω := fun ℓ ↦ {ω' | ℓ ≤ G ℓ ω' ∧ c ℓ ω' ∈ Set.Icc u_c v_c}
  have hB : ∀ ℓ, MeasurableSet (B ℓ) := fun ℓ ↦
    (measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Icc)
  have hpt : ∀ ω, (powerLawRescaledPointMeasure c G α a L ω : Measure (ℝ≥0 × ℝ)) E ≤
      ∑ ℓ ∈ S, (B ℓ).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [toMeasure_powerLawRescaledPointMeasure_apply c G α a hL ω hE_meas]
    have hvanish : ∀ ℓ ∉ S,
        (if ℓ ≤ G ℓ ω then
          E.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (Real.toNNReal ((ℓ : ℝ) / L), L ^ (1 + α) * (c ℓ ω - a / L)) else 0) = 0 := by
      intro ℓ hℓ
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hℓ
      split_ifs
      · refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        change u ≤ (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ∧
          (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ≤ v ∧
          b ≤ L ^ (1 + α) * (c ℓ ω - a / L) ∧
          L ^ (1 + α) * (c ℓ ω - a / L) ≤ d at hm
        rw [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg ℓ) hL.le)] at hm
        have h1 : L * u ≤ (ℓ : ℝ) := by linarith [(le_div_iff₀ hL).mp hm.1]
        have h2 : ℓ < ⌊L * v⌋₊ + 1 :=
          Nat.lt_succ_iff.mpr ((div_le_iff_le_natFloor hL (hu.trans huv)).mp hm.2.1)
        linarith [hℓ h2, h1]
      · rfl
    rw [tsum_eq_sum hvanish]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    by_cases hcond : ω ∈ B ℓ
    · rw [Set.indicator_of_mem hcond]
      split_ifs
      · exact Set.indicator_le (fun _ _ ↦ le_rfl) _
      · exact zero_le_one
    · rw [Set.indicator_of_notMem hcond]
      split_ifs with hℓG
      · have hnot_mem : ¬(c ℓ ω ∈ Set.Icc u_c v_c) := fun h ↦ hcond ⟨hℓG, h⟩
        refine (Set.indicator_of_notMem (fun hm ↦ hnot_mem ?_) _).le
        change u ≤ (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ∧
          (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ≤ v ∧
          b ≤ L ^ (1 + α) * (c ℓ ω - a / L) ∧
          L ^ (1 + α) * (c ℓ ω - a / L) ≤ d at hm
        exact ⟨by linarith [(div_le_iff₀' hL1α_pos).mpr hm.2.2.1],
          by linarith [(le_div_iff₀' hL1α_pos).mpr hm.2.2.2]⟩
      · exact le_rfl
  have hcard_le : (S.card : ℝ) ≤ L * (v - u) + 1 := by
    have hv_nn : 0 ≤ v := hu.trans huv
    have hsub : S ⊆ Finset.Ico ⌈L * u⌉₊ (⌊L * v⌋₊ + 1) := by
      intro ℓ hℓ
      rw [Finset.mem_filter, Finset.mem_range] at hℓ
      exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hℓ.2, hℓ.1⟩
    calc (S.card : ℝ)
        ≤ ((Finset.Ico ⌈L * u⌉₊ (⌊L * v⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ L * (v - u) + 1 := by
          rw [Nat.card_Ico]
          by_cases hle : ⌈L * u⌉₊ ≤ ⌊L * v⌋₊ + 1
          · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
            linarith [Nat.floor_le (mul_nonneg hL.le hv_nn), Nat.le_ceil (L * u)]
          · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero]
            have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
            positivity
  let Kprob : ℝ := (1 - α) * (a / 2) ^ (-α) * (d - b)
  have hKprob_nn : 0 ≤ Kprob := by positivity
  calc (∫⁻ ω, (powerLawRescaledPointMeasure c G α a L ω : Measure (ℝ≥0 × ℝ)) E ∂P)
      ≤ ∫⁻ ω, (∑ ℓ ∈ S, (B ℓ).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P :=
        lintegral_mono hpt
    _ = ∑ ℓ ∈ S, P (B ℓ) := by
        rw [lintegral_finsetSum S fun ℓ _ ↦ measurable_const.indicator (hB ℓ)]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [lintegral_indicator (hB ℓ), setLIntegral_const, one_mul]
    _ ≤ ∑ _ℓ ∈ S, ENNReal.ofReal (Kprob / L) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        have hpre : B ℓ ⊆ c ℓ ⁻¹' Set.Icc u_c v_c := fun ω h ↦ h.2
        calc P (B ℓ)
            ≤ P (c ℓ ⁻¹' Set.Icc u_c v_c) := measure_mono hpre
          _ = betaMeasure (1 - α) 1 (Set.Icc u_c v_c) := by
              rw [← Measure.map_apply (hc_meas ℓ) measurableSet_Icc, (hc_law ℓ).map_eq]
          _ ≤ ENNReal.ofReal (Kprob / L) :=
              betaMeasure_one_sub_one_Icc_le hα0 hα1 ha hL hbd hlow
    _ ≤ ENNReal.ofReal (Kprob * (v - u + 1 / L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hnat : ((S.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) := by simp
        rw [hnat, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_right hcard_le (div_nonneg hKprob_nn hL.le)
        have hid : (L * (v - u) + 1) * (Kprob / L) = Kprob * (v - u + 1 / L) := by
          field_simp [hL.ne']
        linarith

/-- Expected mass of `powerLawRescaledPointMeasure` on any horizontal line `p.2 = y₀` vanishes
for `0 < L`. -/
theorem powerLawRescaledPointMeasure_slice_lintegral_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    {α a : ℝ}
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    {L : ℝ} (hL : 0 < L) (y₀ : ℝ) :
    ∫⁻ ω, (powerLawRescaledPointMeasure c G α a L ω : Measure (ℝ≥0 × ℝ))
      {p : ℝ≥0 × ℝ | p.2 = y₀} ∂P = 0 := by
  have hslice_meas : MeasurableSet {p : ℝ≥0 × ℝ | p.2 = y₀} :=
    measurable_snd (measurableSet_singleton y₀)
  have hfn_meas : Measurable (fun ω ↦
      (powerLawRescaledPointMeasure c G α a L ω : Measure (ℝ≥0 × ℝ))
        {p : ℝ≥0 × ℝ | p.2 = y₀}) :=
    (Measure.measurable_coe hslice_meas).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp
        (measurable_powerLawRescaledPointMeasure hc_meas hG_meas α a L))
  rw [lintegral_eq_zero_iff' hfn_meas.aemeasurable]
  let x₀ : ℝ := a / L + y₀ / L ^ (1 + α)
  have hae_zero : ∀ᵐ ω ∂P, ∀ k : ℕ, c k ω ≠ x₀ := ae_all_iff.mpr fun k ↦ by
    have hprob0 : P {ω | c k ω = x₀} = 0 := by
      have hpre : {ω | c k ω = x₀} = c k ⁻¹' {x₀} := rfl
      rw [hpre, ← Measure.map_apply (hc_meas k) (measurableSet_singleton x₀),
        (hc_law k).map_eq, betaMeasure_one_sub_one_singleton x₀]
    rw [ae_iff]
    simpa using hprob0
  filter_upwards [hae_zero] with ω hω
  rw [toMeasure_powerLawRescaledPointMeasure_apply c G α a hL ω hslice_meas]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  split_ifs
  · refine Set.indicator_of_notMem (fun hm ↦ hω k ?_) _
    change L ^ (1 + α) * (c k ω - a / L) = y₀ at hm
    have hL1α_ne : L ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hL (1 + α)).ne'
    have hsub : c k ω - a / L = y₀ / L ^ (1 + α) :=
      (eq_div_iff hL1α_ne).mpr ((mul_comm _ _).trans hm)
    dsimp only [x₀]
    linarith
  · rfl

/-- Expected mass bound for `jointPowerLawRescaledPointMeasure` over any compact box
`{p | u ≤ p.2.1 ∧ p.2.1 ≤ v ∧ b ≤ p.2.2 ∧ p.2.2 ≤ d}`. -/
theorem jointPowerLawRescaledPointMeasure_box_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    {L : ℝ} (hL : 0 < L) {u v b d : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbd : b ≤ d)
    (hlow : ∀ i, a i / 2 ≤ a i + b / L ^ α) :
    (∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
        Measure (Fin n × (ℝ≥0 × ℝ)))
        {p : Fin n × (ℝ≥0 × ℝ) | u ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ v ∧ b ≤ p.2.2 ∧ p.2.2 ≤ d}
        ∂P) ≤
      ENNReal.ofReal
        ((∑ i : Fin n, (1 - α) * (a i / 2) ^ (-α) * (d - b)) * (v - u + 1 / L)) := by
  let E : Set (Fin n × (ℝ≥0 × ℝ)) :=
    {p : Fin n × (ℝ≥0 × ℝ) | u ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ v ∧ b ≤ p.2.2 ∧ p.2.2 ≤ d}
  have hE_split : E =
      ({p : Fin n × (ℝ≥0 × ℝ) | u ≤ (p.2.1 : ℝ)} ∩
        {p : Fin n × (ℝ≥0 × ℝ) | (p.2.1 : ℝ) ≤ v}) ∩
      ({p : Fin n × (ℝ≥0 × ℝ) | b ≤ p.2.2} ∩ {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 ≤ d}) := by
    ext ⟨i, s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_split]
    exact (((NNReal.continuous_coe.measurable.comp
        (measurable_fst.comp measurable_snd)) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp
        (measurable_fst.comp measurable_snd)) measurableSet_Iic)).inter
      (((measurable_snd.comp measurable_snd) measurableSet_Ici).inter
        ((measurable_snd.comp measurable_snd) measurableSet_Iic))
  let E_slice : Set (ℝ≥0 × ℝ) :=
    {q : ℝ≥0 × ℝ | u ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ v ∧ b ≤ q.2 ∧ q.2 ≤ d}
  have hE_slice_split : E_slice =
      ({q : ℝ≥0 × ℝ | u ≤ (q.1 : ℝ)} ∩ {q : ℝ≥0 × ℝ | (q.1 : ℝ) ≤ v}) ∩
        ({q : ℝ≥0 × ℝ | b ≤ q.2} ∩ {q : ℝ≥0 × ℝ | q.2 ≤ d}) := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_slice_meas : MeasurableSet E_slice := by
    rw [hE_slice_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      ((measurable_snd measurableSet_Ici).inter (measurable_snd measurableSet_Iic))
  have heval : (fun ω ↦ (jointPowerLawRescaledPointMeasure c G α a L ω :
      Measure (Fin n × (ℝ≥0 × ℝ))) E) =
      fun ω ↦ ∑ i : Fin n,
        (powerLawRescaledPointMeasure c G α (a i) L ω : Measure (ℝ≥0 × ℝ)) E_slice := by
    ext ω
    rw [toMeasure_jointPowerLawRescaledPointMeasure, measure_finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply measurable_prodMk_left hE_meas]
    rfl
  rw [heval, lintegral_finsetSum (f := fun i : Fin n ↦ fun ω : Ω ↦
      (powerLawRescaledPointMeasure c G α (a i) L ω : Measure (ℝ≥0 × ℝ)) E_slice)
    Finset.univ fun i _ ↦ (Measure.measurable_coe hE_slice_meas).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp
        (measurable_powerLawRescaledPointMeasure hc_meas hG_meas α (a i) L))]
  calc ∑ i : Fin n,
        ∫⁻ ω, (powerLawRescaledPointMeasure c G α (a i) L ω : Measure (ℝ≥0 × ℝ)) E_slice ∂P
      ≤ ∑ i : Fin n, ENNReal.ofReal
          ((1 - α) * (a i / 2) ^ (-α) * (d - b) * (v - u + 1 / L)) :=
        Finset.sum_le_sum fun i _ ↦
          powerLawRescaledPointMeasure_strip_lintegral_le hc_meas hG_meas hα0 hα1 (ha i)
            hc_law hL hu huv hbd (hlow i)
    _ = ENNReal.ofReal
          (∑ i : Fin n, (1 - α) * (a i / 2) ^ (-α) * (d - b) * (v - u + 1 / L)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (mul_nonneg
          (mul_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg (half_pos (ha i)).le _))
          (sub_nonneg.mpr hbd)) (add_nonneg (sub_nonneg.mpr huv) (one_div_nonneg.mpr hL.le))).symm
    _ = ENNReal.ofReal
          ((∑ i : Fin n, (1 - α) * (a i / 2) ^ (-α) * (d - b)) * (v - u + 1 / L)) := by
        congr 1
        rw [← Finset.sum_mul]

/-- Expected mass of `jointPowerLawRescaledPointMeasure` on any horizontal slice `p.2.2 = y₀`
vanishes for `0 < L`. -/
theorem jointPowerLawRescaledPointMeasure_slice_lintegral_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (α : ℝ) {n : ℕ} (a : Fin n → ℝ)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    {L : ℝ} (hL : 0 < L) (y₀ : ℝ) :
    ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
        Measure (Fin n × (ℝ≥0 × ℝ)))
      {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 = y₀} ∂P = 0 := by
  let E : Set (Fin n × (ℝ≥0 × ℝ)) := {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 = y₀}
  have hE_meas : MeasurableSet E :=
    (measurable_snd.comp measurable_snd) (measurableSet_singleton y₀)
  let E_slice : Set (ℝ≥0 × ℝ) := {q : ℝ≥0 × ℝ | q.2 = y₀}
  have hE_slice_meas : MeasurableSet E_slice := measurable_snd (measurableSet_singleton y₀)
  have heval : (fun ω ↦ (jointPowerLawRescaledPointMeasure c G α a L ω :
      Measure (Fin n × (ℝ≥0 × ℝ))) E) =
      fun ω ↦ ∑ i : Fin n,
        (powerLawRescaledPointMeasure c G α (a i) L ω : Measure (ℝ≥0 × ℝ)) E_slice := by
    ext ω
    rw [toMeasure_jointPowerLawRescaledPointMeasure, measure_finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply measurable_prodMk_left hE_meas]
    rfl
  rw [heval, lintegral_finsetSum (f := fun i : Fin n ↦ fun ω : Ω ↦
      (powerLawRescaledPointMeasure c G α (a i) L ω : Measure (ℝ≥0 × ℝ)) E_slice)
    Finset.univ fun i _ ↦ (Measure.measurable_coe hE_slice_meas).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp
        (measurable_powerLawRescaledPointMeasure hc_meas hG_meas α (a i) L))]
  exact Finset.sum_eq_zero fun i _ ↦
    powerLawRescaledPointMeasure_slice_lintegral_zero hc_meas hG_meas hc_law hL y₀

/-- **Theorem 5 (Power-law finite-dimensional rectangle Laplace transforms)** (`main.tex`
lines 301–311): for $C \sim \mathrm{Beta}(1 - \alpha, 1)$ ($0 < \alpha < 1$), distinct positive
locations $a_0, \dots, a_{n-1}$, disjoint closed time intervals $[w_j, z_j] \subset (0, \infty)$,
and disjoint open spatial intervals $(b_{i,k}, d_{i,k}) \subset \mathbb{R}$ (in $k$ for each $i$),
the joint Laplace transform of rectangle counts of `jointPowerLawRescaledPointMeasure` converges to
$$\exp\!\left(-\sum_{j,i,k} (1 - e^{-t_{j,i,k}}) \int_{b_{i,k}}^{d_{i,k}} \int_{w_j}^{z_j}
\frac{1 - \alpha}{a_i^\alpha} e^{-a_i s} \, ds \, dy\right).$$ -/
theorem tendsto_jointPowerLaw_laplace_rects
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {m n K_cnt : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) (hwz : ∀ j, w j < z j)
    (hI_disj : Pairwise (Disjoint on fun j ↦ Set.Icc (w j) (z j)))
    {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a)
    {b d : Fin n → Fin K_cnt → ℝ}
    (hbd : ∀ i k, b i k < d i k)
    (hJ_disj : ∀ i, Pairwise (Disjoint on fun k ↦ Set.Ioo (b i k) (d i k)))
    {t : Fin m → Fin n → Fin K_cnt → ℝ} (ht : ∀ j i k, 0 ≤ t j i k) :
    Tendsto (fun L : ℝ ↦ ∫ ω, Real.exp (- ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin K_cnt,
      t j i k * (jointPowerLawRescaledPointMeasure c G α a L ω :
          Measure (Fin n × (ℝ≥0 × ℝ))).real
        {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i ∧
          w j ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ z j ∧
          b i k < p.2.2 ∧ p.2.2 < d i k}) ∂P)
      atTop
      (𝓝 (Real.exp (- ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin K_cnt,
        (1 - Real.exp (-t j i k)) *
        (jointPowerLawIntensityMeasure α a).real
          {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i ∧
            w j ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ z j ∧
            b i k < p.2.2 ∧ p.2.2 < d i k}))) := by
  let ι := Fin n × Fin K_cnt
  let u : ℝ → ι → ℝ := fun L q ↦ a q.1 / L + b q.1 q.2 / L ^ (1 + α)
  let v : ℝ → ι → ℝ := fun L q ↦ a q.1 / L + d q.1 q.2 / L ^ (1 + α)
  have huv_pair : ∀ (q₁ q₂ : ι), q₁ ≠ q₂ →
      ∀ᶠ L : ℝ in atTop, Disjoint (Set.Ioo (u L q₁) (v L q₁)) (Set.Ioo (u L q₂) (v L q₂)) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hk : k₁ ≠ k₂ := fun hk' ↦ hne (Prod.ext rfl hk')
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hL1α_pos : 0 < L ^ (1 + α) := Real.rpow_pos_of_pos hL (1 + α)
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hmem₁ : L ^ (1 + α) * (x - a i₁ / L) ∈ Set.Ioo (b i₁ k₁) (d i₁ k₁) := by
        rw [Set.mem_Ioo] at hx₁ ⊢
        exact ⟨(div_lt_iff₀' hL1α_pos).mp (by linarith [hx₁.1]),
          (lt_div_iff₀' hL1α_pos).mp (by linarith [hx₁.2])⟩
      have hmem₂ : L ^ (1 + α) * (x - a i₁ / L) ∈ Set.Ioo (b i₁ k₂) (d i₁ k₂) := by
        rw [Set.mem_Ioo] at hx₂ ⊢
        exact ⟨(div_lt_iff₀' hL1α_pos).mp (by linarith [hx₂.1]),
          (lt_div_iff₀' hL1α_pos).mp (by linarith [hx₂.2])⟩
      exact Set.disjoint_left.mp (hJ_disj i₁ hk) hmem₁ hmem₂
    · have ha_ne : a i₁ ≠ a i₂ := ha_inj.ne hi
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · have hlim1 : Tendsto (fun L : ℝ ↦ a i₁ + d i₁ k₁ / L ^ α) atTop (𝓝 (a i₁)) := by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0))
        have hlim2 : Tendsto (fun L : ℝ ↦ a i₂ + b i₂ k₂ / L ^ α) atTop (𝓝 (a i₂)) := by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0))
        let mid : ℝ := (a i₁ + a i₂) / 2
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hlim1.eventually (gt_mem_nhds (by dsimp only [mid]; linarith : a i₁ < mid)),
          hlim2.eventually (lt_mem_nhds (by dsimp only [mid]; linarith : mid < a i₂))]
          with L hL h1 h2
        have hle : a i₁ + d i₁ k₁ / L ^ α ≤ a i₂ + b i₂ k₂ / L ^ α := by linarith
        have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hL α
        have hL1α_eq : L ^ (1 + α) = L * L ^ α := by
          rw [Real.rpow_add hL 1 α, Real.rpow_one]
        have hvu : v L (i₁, k₁) ≤ u L (i₂, k₂) := by
          dsimp only [v, u]
          rw [hL1α_eq, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, ← add_div, ← add_div]
          exact div_le_div_of_nonneg_right hle hL.le
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        linarith [hx₁.2, hx₂.1]
      · have hlim1 : Tendsto (fun L : ℝ ↦ a i₂ + d i₂ k₂ / L ^ α) atTop (𝓝 (a i₂)) := by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0))
        have hlim2 : Tendsto (fun L : ℝ ↦ a i₁ + b i₁ k₁ / L ^ α) atTop (𝓝 (a i₁)) := by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0))
        let mid : ℝ := (a i₂ + a i₁) / 2
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hlim1.eventually (gt_mem_nhds (by dsimp only [mid]; linarith : a i₂ < mid)),
          hlim2.eventually (lt_mem_nhds (by dsimp only [mid]; linarith : mid < a i₁))]
          with L hL h1 h2
        have hle : a i₂ + d i₂ k₂ / L ^ α ≤ a i₁ + b i₁ k₁ / L ^ α := by linarith
        have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hL α
        have hL1α_eq : L ^ (1 + α) = L * L ^ α := by
          rw [Real.rpow_add hL 1 α, Real.rpow_one]
        have hvu : v L (i₂, k₂) ≤ u L (i₁, k₁) := by
          dsimp only [v, u]
          rw [hL1α_eq, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, ← add_div, ← add_div]
          exact div_le_div_of_nonneg_right hle hL.le
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        linarith [hx₁.1, hx₂.2]
  have huv_disj : ∀ᶠ L : ℝ in atTop,
      Pairwise (Disjoint on fun q : ι ↦ Set.Ioo (u L q) (v L q)) := by
    have hall : ∀ p : ι × ι, ∀ᶠ L : ℝ in atTop,
        p.1 ≠ p.2 → Disjoint (Set.Ioo (u L p.1) (v L p.1)) (Set.Ioo (u L p.2) (v L p.2)) :=
      fun ⟨q₁, q₂⟩ ↦ by
        by_cases hne : q₁ = q₂
        · exact Eventually.of_forall fun _ h ↦ absurd hne h
        · exact (huv_pair q₁ q₂ hne).mono fun _ h _ ↦ h
    filter_upwards [eventually_all.mpr hall] with L hL q₁ q₂ hne
    exact hL (q₁, q₂) hne
  let C_q : ι → ℝ := fun q ↦ (1 - α) * (a q.1 / 2) ^ (-α) * (d q.1 q.2 - b q.1 q.2)
  let Mlen : ℝ := ∑ q : ι, C_q q
  let ε : ℝ → ℝ := fun L ↦ Mlen / L
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlow_ev : ∀ q : ι, ∀ᶠ L : ℝ in atTop, a q.1 / 2 ≤ a q.1 + b q.1 q.2 / L ^ α := by
    intro ⟨i, k⟩
    have hlim : Tendsto (fun L : ℝ ↦ a i + b i k / L ^ α) atTop (𝓝 (a i)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0))
    exact (hlim.eventually (lt_mem_nhds (half_lt_self (ha_pos i)))).mono fun _ h ↦ h.le
  have hprob_le : ∀ᶠ L : ℝ in atTop, ∀ ℓ : ℕ,
      ∑ q : ι, P.real {ω | c ℓ ω ∈ Set.Ioo (u L q) (v L q)} ≤ ε L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_all.mpr hlow_ev] with L hL hlow ℓ
    calc ∑ q : ι, P.real {ω | c ℓ ω ∈ Set.Ioo (u L q) (v L q)}
        ≤ ∑ q : ι, C_q q / L := by
          refine Finset.sum_le_sum fun ⟨i, k⟩ _ ↦ ?_
          have hpre : {ω | c ℓ ω ∈ Set.Ioo (u L (i, k)) (v L (i, k))} =
              c ℓ ⁻¹' Set.Ioo (u L (i, k)) (v L (i, k)) := rfl
          rw [Measure.real, hpre, ← Measure.map_apply (hc_meas ℓ) measurableSet_Ioo,
            (hc_law ℓ).map_eq]
          have hmono : betaMeasure (1 - α) 1 (Set.Ioo (u L (i, k)) (v L (i, k))) ≤
              betaMeasure (1 - α) 1 (Set.Icc (u L (i, k)) (v L (i, k))) :=
            measure_mono Set.Ioo_subset_Icc_self
          have hle := hmono.trans (betaMeasure_one_sub_one_Icc_le hα0 hα1 (ha_pos i) hL
            (hbd i k).le (hlow (i, k)))
          have hCq_nn : 0 ≤ C_q (i, k) := by
            dsimp only [C_q]
            exact mul_nonneg
              (mul_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg (half_pos (ha_pos i)).le _))
              (sub_nonneg.mpr (hbd i k).le)
          calc (betaMeasure (1 - α) 1 (Set.Ioo (u L (i, k)) (v L (i, k)))).toReal
              ≤ (ENNReal.ofReal (C_q (i, k) / L)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            _ = C_q (i, k) / L :=
                ENNReal.toReal_ofReal (div_nonneg hCq_nn hL.le)
      _ = Mlen / L := by rw [← Finset.sum_div]
  let E_joint : Fin m → Fin n → Fin K_cnt → Set (Fin n × (ℝ≥0 × ℝ)) := fun j i k ↦
    {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i ∧
      w j ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ z j ∧ b i k < p.2.2 ∧ p.2.2 < d i k}
  have hE_joint_split : ∀ j i k, E_joint j i k =
      ({i} : Set (Fin n)) ×ˢ
        (({q : ℝ≥0 × ℝ | w j ≤ (q.1 : ℝ)} ∩ {q : ℝ≥0 × ℝ | (q.1 : ℝ) ≤ z j}) ∩
          ({q : ℝ≥0 × ℝ | b i k < q.2} ∩ {q : ℝ≥0 × ℝ | q.2 < d i k})) := by
    intro j i k
    ext ⟨i', s, y⟩
    simp only [E_joint, Set.mem_prod, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  have hE_joint_meas : ∀ j i k, MeasurableSet (E_joint j i k) := fun j i k ↦ by
    rw [hE_joint_split]
    exact (measurableSet_singleton i).prod
      ((((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
        ((measurable_snd measurableSet_Ioi).inter (measurable_snd measurableSet_Iio)))
  have hΛ_eval : ∀ j i k,
      (jointPowerLawIntensityMeasure α a).real (E_joint j i k) =
        (powerLawIntensityMeasure α (a i)).real
          {q : ℝ≥0 × ℝ | w j ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ z j ∧ b i k < q.2 ∧ q.2 < d i k} := by
    intro j i k
    rw [Measure.real, Measure.real, jointPowerLawIntensityMeasure_def, measure_finsetSum_apply]
    have hsum_eq : (∑ i' : Fin n,
        (powerLawIntensityMeasure α (a i')).map (Prod.mk i') (E_joint j i k)) =
        powerLawIntensityMeasure α (a i)
          {q : ℝ≥0 × ℝ | w j ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ z j ∧ b i k < q.2 ∧ q.2 < d i k} := by
      rw [Finset.sum_eq_single i]
      · rw [Measure.map_apply measurable_prodMk_left (hE_joint_meas j i k)]
        congr 1; ext ⟨s, y⟩; simp [E_joint]
      · intro i' _ hi'
        rw [Measure.map_apply measurable_prodMk_left (hE_joint_meas j i k)]
        have hemp : Prod.mk i' ⁻¹' E_joint j i k = ∅ := by
          ext ⟨s, y⟩
          simp [E_joint, hi']
        rw [hemp, measure_empty]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_eq]
  let t' : Fin m → ι → ℝ := fun j q ↦ t j q.1 q.2
  let lam : Fin m → ι → ℝ := fun j q ↦
    (jointPowerLawIntensityMeasure α a).real (E_joint j q.1 q.2)
  have hcount_lim : ∀ j q, Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q)}) atTop (𝓝 (lam j q)) := by
    rintro j ⟨i, k⟩
    dsimp only [lam, u, v]
    rw [hΛ_eval j i k, powerLawIntensityMeasure_real_rect_Ioo hα1 (ha_pos i) (hw j).le
      (hwz j).le (hbd i k).le]
    exact tendsto_powerLaw_rect_expected_count hc_meas hG_meas hα0 hα1 hc_law hG_cond
      (hw j) (hwz j) (ha_pos i) (hbd i k).le
  have hbase := tendsto_rect_laplace_of_expected_count hc_meas hG_meas hindep hw hwz hI_disj
    huv_disj (t := t') (fun j q ↦ ht j q.1 q.2) hcount_lim hε_lim hprob_le
  have hlim_eq :
      (∑ j : Fin m, ∑ q : ι, (1 - Real.exp (-t' j q)) * lam j q) =
      ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin K_cnt,
        (1 - Real.exp (-t j i k)) *
          (jointPowerLawIntensityMeasure α a).real (E_joint j i k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Fintype.sum_prod_type _
  rw [hlim_eq] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  congr 1
  ext ω
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hjoint_eval :
      (jointPowerLawRescaledPointMeasure c G α a L ω : Measure (Fin n × (ℝ≥0 × ℝ))).real
          (E_joint j i k) =
        (powerLawRescaledPointMeasure c G α (a i) L ω : Measure (ℝ≥0 × ℝ)).real
          {q : ℝ≥0 × ℝ | w j ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ z j ∧ b i k < q.2 ∧ q.2 < d i k} := by
    rw [Measure.real, Measure.real, toMeasure_jointPowerLawRescaledPointMeasure,
      measure_finsetSum_apply]
    have hsum_eq : (∑ i' : Fin n,
        ((powerLawRescaledPointMeasure c G α (a i') L ω :
          LocallyFiniteMeasure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ)).map
          (Prod.mk i') (E_joint j i k)) =
        (powerLawRescaledPointMeasure c G α (a i) L ω : Measure (ℝ≥0 × ℝ))
          {q : ℝ≥0 × ℝ | w j ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ z j ∧ b i k < q.2 ∧ q.2 < d i k} := by
      rw [Finset.sum_eq_single i]
      · rw [Measure.map_apply measurable_prodMk_left (hE_joint_meas j i k)]
        congr 1; ext ⟨s, y⟩; simp [E_joint]
      · intro i' _ hi'
        rw [Measure.map_apply measurable_prodMk_left (hE_joint_meas j i k)]
        have hemp : Prod.mk i' ⁻¹' E_joint j i k = ∅ := by
          ext ⟨s, y⟩
          simp [E_joint, hi']
        rw [hemp, measure_empty]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_eq]
  rw [hjoint_eval]
  let Q : ℝ → Prop := fun y ↦ b i k < y ∧ y < d i k
  have hQ_meas : MeasurableSet {y : ℝ | Q y} :=
    (measurableSet_Ioi.inter measurableSet_Iio :
      MeasurableSet (Set.Ioi (b i k) ∩ Set.Iio (d i k)))
  have hrect := rescaledPointMeasure_real_rect c G hL (hw j).le (hwz j).le
    (fun L y ↦ L ^ (1 + α) * (y - a i / L))
    (fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const))
    hQ_meas ω
  refine (Finset.sum_congr rfl fun ℓ _ ↦ ?_).trans hrect.symm
  have hL1α_pos : 0 < L ^ (1 + α) := Real.rpow_pos_of_pos hL (1 + α)
  have hiff : (ℓ ≤ G ℓ ω ∧ Q (L ^ (1 + α) * (c ℓ ω - a i / L))) ↔
      (ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L (i, k)) (v L (i, k))) := by
    dsimp only [Q, u, v]
    rw [Set.mem_Ioo]
    constructor
    · rintro ⟨hG, hb_lt, hd_lt⟩
      exact ⟨hG, by linarith [(div_lt_iff₀' hL1α_pos).mpr hb_lt],
        by linarith [(lt_div_iff₀' hL1α_pos).mpr hd_lt]⟩
    · rintro ⟨hG, hb_lt, hd_lt⟩
      exact ⟨hG, (div_lt_iff₀' hL1α_pos).mp (by linarith),
        (lt_div_iff₀' hL1α_pos).mp (by linarith)⟩
  split_ifs <;> first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›

end Papers.arxiv_2307_09940
