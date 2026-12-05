module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10021.Defs

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Channel Model, Fading Distributions, and Link Decoding Probabilities

This module establishes positivity and monotonicity properties of the RF and THz channel SNRs and
dual-hop achievable rates, computes exact CCDFs, atomlessness (`NullSingletonClass`), and raw means
of the RF exponential (`rfFadingMeasure`) and THz $\alpha$-$\mu$ (`thzFadingMeasure`) small-scale
fading distributions, and proves the polar-coordinate identities connecting `rfThinnedDensity` /
`thzThinnedDensity` to `rfThinnedDensityPolar` / `thzThinnedDensityPolar`.

## Main declarations

- `Papers.«arxiv-2303.10021».RFParams.gamma_pos`,
  `Papers.«arxiv-2303.10021».THzParams.gamma_pos`,
  `Papers.«arxiv-2303.10021».RFParams.snr_pos`,
  `Papers.«arxiv-2303.10021».THzParams.snr_pos`,
  `Papers.«arxiv-2303.10021».rateThreshold_pos`,
  `Papers.«arxiv-2303.10021».rateOfSnr_gt_iff_snr_gt`: channel positivity and rate-to-SNR
  threshold equivalence.
- `Papers.«arxiv-2303.10021».rfFadingMeasure_real_Ioi`,
  `Papers.«arxiv-2303.10021».rfFadingMeasure_mean`,
  `Papers.«arxiv-2303.10021».thzFadingMeasure_real_Ioi`,
  `Papers.«arxiv-2303.10021».thzFadingMeasure_mean`,
  `Papers.«arxiv-2303.10021».thzFadingMeasure_mean_two`: exact CCDFs and first moments of
  $\mathcal{X}_{\mathrm{RF}}$ and $\mathcal{X}_{\mathrm{THz}}$.
- `Papers.«arxiv-2303.10021».rfFadingMeasure_real_snr_gt_rateThreshold`,
  `Papers.«arxiv-2303.10021».thzFadingMeasure_real_snr_gt_rateThreshold`: relay-to-$D$ link
  success probabilities and $S$-to-relay acceptance probabilities.
- `Papers.«arxiv-2303.10021».dist_sq_polarPoint_sourceLoc`,
  `Papers.«arxiv-2303.10021».rfThinnedDensity_polarPoint`,
  `Papers.«arxiv-2303.10021».thzThinnedDensity_polarPoint`: polar-coordinate geometry and
  thinned intensity formulas.

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Section II (`\label{section2}`)
  and Section III (Eqs. (1)--(4), (7)--(9), (11)--(12)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_10021

/-! ### Channel positivity and rate-to-SNR conversion -/

/-- Positivity of the RF free-space path-loss constant $\gamma_{\mathrm{RF}}$. -/
theorem RFParams.gamma_pos {p : RFParams} (hp : p.Positive) : 0 < p.gamma := by
  rw [RFParams.gamma_def]
  have hfreq : 0 < p.freq := (RFParams.positive_iff p).mp hp |>.2.2.1
  exact sq_pos_of_pos (div_pos speedOfLight_pos (by positivity))

/-- Positivity of the THz free-space path-loss constant $\gamma_{\mathrm{THz}}$. -/
theorem THzParams.gamma_pos {p : THzParams} (hp : p.Positive) : 0 < p.gamma := by
  rw [THzParams.gamma_def]
  have hfreq : 0 < p.freq := (THzParams.positive_iff p).mp hp |>.2.2.1
  exact sq_pos_of_pos (div_pos speedOfLight_pos (by positivity))

/-- Positivity of the instantaneous RF link SNR for positive distance and fading gain. -/
theorem RFParams.snr_pos {p : RFParams} (hp : p.Positive) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < p.snr r x := by
  rw [RFParams.snr_def]
  rcases (RFParams.positive_iff p).mp hp with ⟨heps, hgain, _, _, _, hnoise, _⟩
  have hgam : 0 < p.gamma := p.gamma_pos hp
  have hrp : 0 < r ^ (-p.beta) := Real.rpow_pos_of_pos hr _
  positivity

/-- Positivity of the unit-fading nominal RF SNR for positive distance. -/
theorem RFParams.nominalSnr_pos {p : RFParams} (hp : p.Positive) {r : ℝ} (hr : 0 < r) :
    0 < p.nominalSnr r := by
  rw [RFParams.nominalSnr_def]
  exact p.snr_pos hp hr zero_lt_one

/-- Positivity of the instantaneous THz link SNR for positive distance and fading gain. -/
theorem THzParams.snr_pos {p : THzParams} (hp : p.Positive) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < p.snr r x := by
  rw [THzParams.snr_def]
  rcases (THzParams.positive_iff p).mp hp with ⟨heps, hgain, _, _, _, _, _, hnoise, _⟩
  have hgam : 0 < p.gamma := p.gamma_pos hp
  positivity

/-- Positivity of the unit-fading nominal THz SNR for positive distance. -/
theorem THzParams.nominalSnr_pos {p : THzParams} (hp : p.Positive) {r : ℝ} (hr : 0 < r) :
    0 < p.nominalSnr r := by
  rw [THzParams.nominalSnr_def]
  exact p.snr_pos hp hr zero_lt_one

/-- Positivity of the SNR decoding threshold $\tau_Q = 2^{2 y_{th} / B_Q} - 1$. -/
theorem rateThreshold_pos {B yTh : ℝ} (hB : 0 < B) (hy : 0 < yTh) :
    0 < rateThreshold B yTh := by
  rw [rateThreshold_def, sub_pos]
  exact Real.one_lt_rpow one_lt_two (by positivity)

/-- Identity $1 + \tau_Q = 2^{2 y_{th} / B_Q}$. -/
@[simp]
theorem one_add_rateThreshold (B yTh : ℝ) :
    1 + rateThreshold B yTh = (2 : ℝ) ^ (2 * yTh / B) := by
  rw [rateThreshold_def]
  ring

/-- Achievable rate `rateOfSnr B` is strictly increasing on $(-1, \infty)$. -/
theorem rateOfSnr_strictMonoOn {B : ℝ} (hB : 0 < B) :
    StrictMonoOn (rateOfSnr B) (Ioi (-1 : ℝ)) := by
  intro x hx y hy hxy
  rw [rateOfSnr_def, rateOfSnr_def]
  have hx1 : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
  have hxy1 : 1 + x < 1 + y := by linarith
  have hlog : Real.logb 2 (1 + x) < Real.logb 2 (1 + y) :=
    (Real.strictMonoOn_logb one_lt_two) hx1 (hx1.trans hxy1) hxy1
  exact mul_lt_mul_of_pos_left hlog (half_pos hB)

/-- Dual-hop achievable rate exceeds $y_{th}$ if and only if SNR exceeds `rateThreshold B yTh`. -/
theorem rateOfSnr_gt_iff_snr_gt {B yTh snr : ℝ} (hB : 0 < B) (hsnr : -1 < snr) :
    yTh < rateOfSnr B snr ↔ rateThreshold B yTh < snr := by
  rw [rateOfSnr_def, rateThreshold_def]
  have h1 : 0 < 1 + snr := by linarith
  have hB2 : 0 < B / 2 := half_pos hB
  have hmul : yTh < (B / 2) * Real.logb 2 (1 + snr) ↔ 2 * yTh / B < Real.logb 2 (1 + snr) := by
    rw [← div_lt_iff₀' hB2]
    have hd : yTh / (B / 2) = 2 * yTh / B := by field_simp [hB.ne']
    rw [hd]
  rw [hmul, Real.lt_logb_iff_rpow_lt one_lt_two h1, sub_lt_iff_lt_add']

/-- Dual-hop achievable rate is at least $y_{th}$ if and only if SNR is at least
`rateThreshold B yTh`. -/
theorem rateOfSnr_ge_iff_snr_ge {B yTh snr : ℝ} (hB : 0 < B) (hsnr : -1 < snr) :
    yTh ≤ rateOfSnr B snr ↔ rateThreshold B yTh ≤ snr := by
  rw [rateOfSnr_def, rateThreshold_def]
  have h1 : 0 < 1 + snr := by linarith
  have hB2 : 0 < B / 2 := half_pos hB
  have hmul : yTh ≤ (B / 2) * Real.logb 2 (1 + snr) ↔ 2 * yTh / B ≤ Real.logb 2 (1 + snr) := by
    rw [← div_le_iff₀' hB2]
    have hd : yTh / (B / 2) = 2 * yTh / B := by field_simp [hB.ne']
    rw [hd]
  rw [hmul, Real.le_logb_iff_rpow_le one_lt_two h1, sub_le_iff_le_add']

/-- Dual-hop achievable rate equals $y_{th}$ if and only if SNR equals `rateThreshold B yTh`. -/
theorem rateOfSnr_eq_iff_snr_eq {B yTh snr : ℝ} (hB : 0 < B) (hsnr : -1 < snr) :
    rateOfSnr B snr = yTh ↔ snr = rateThreshold B yTh := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact le_antisymm
      (not_lt.mp fun hgt ↦ ((rateOfSnr_gt_iff_snr_gt hB hsnr).mpr hgt).ne' h)
      ((rateOfSnr_ge_iff_snr_ge hB hsnr).mp h.ge)
  · rw [h, rateOfSnr_def, one_add_rateThreshold,
      Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
    field_simp [hB.ne']

/-! ### RF exponential fading law $\mathcal{X}_{\mathrm{RF}}$ -/

private lemma measureReal_Ici_eq_Ioi (ν : Measure ℝ) [NullSingletonClass ν] (m : ℝ) :
    ν.real (Ici m) = ν.real (Ioi m) := by
  have hs : Ici m \ {m} = Ioi m := by
    ext x
    simp [lt_iff_le_and_ne]
  have hm : ν (Ici m) = ν (Ioi m) := by
    rw [← measure_sdiff_null (measure_singleton m : ν {m} = 0), hs]
  simp only [Measure.real, hm]

/-- `rfFadingMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRfFadingMeasure : IsProbabilityMeasure rfFadingMeasure := by
  rw [rfFadingMeasure_def]
  exact isProbabilityMeasure_expMeasure zero_lt_one

/-- `rfFadingMeasure` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassRfFadingMeasure : NullSingletonClass rfFadingMeasure := by
  rw [rfFadingMeasure_def]
  infer_instance

/-- `rfFadingMeasure` is concentrated on `(0, ∞)`. -/
theorem ae_pos_rfFadingMeasure : ∀ᵐ x ∂rfFadingMeasure, 0 < x := by
  rw [rfFadingMeasure_def]
  exact TauCeti.Probability.ae_pos_expMeasure 1

/-- Exact CCDF of the unit-mean exponential fading measure `rfFadingMeasure`. -/
theorem rfFadingMeasure_real_Ioi (m : ℝ) :
    rfFadingMeasure.real (Ioi m) = if 0 ≤ m then Real.exp (-m) else 1 := by
  rw [rfFadingMeasure_def, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one m]
  simp

/-- Exact closed-tail survival probability of `rfFadingMeasure`. -/
theorem rfFadingMeasure_real_Ici (m : ℝ) :
    rfFadingMeasure.real (Ici m) = if 0 ≤ m then Real.exp (-m) else 1 := by
  rw [measureReal_Ici_eq_Ioi]
  exact rfFadingMeasure_real_Ioi m

/-- Unit mean $\mathbb{E}[\mathcal{X}_{\mathrm{RF}}] = 1$. -/
theorem rfFadingMeasure_mean : ∫ x, x ∂rfFadingMeasure = 1 := by
  rw [rfFadingMeasure_def, TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]

/-! ### THz $\alpha$-$\mu$ fading law $\mathcal{X}_{\mathrm{THz}}$ -/

/-- `thzFadingMeasure alpha mu` is a probability measure whenever `0 < mu`. -/
theorem isProbabilityMeasure_thzFadingMeasure {alpha mu : ℝ} (hμ : 0 < mu) :
    IsProbabilityMeasure (thzFadingMeasure alpha mu) := by
  have hm : AEMeasurable (fun y : ℝ ↦ y ^ (2 / alpha)) (gammaMeasure mu mu) :=
    (by fun_prop : Measurable (fun y : ℝ ↦ y ^ (2 / alpha))).aemeasurable
  have _ : IsProbabilityMeasure (gammaMeasure mu mu) := isProbabilityMeasure_gammaMeasure hμ hμ
  rwa [thzFadingMeasure_def, Measure.isProbabilityMeasure_map_iff hm]

/-- `thzFadingMeasure alpha mu` is concentrated on `(0, ∞)`. -/
theorem ae_pos_thzFadingMeasure (alpha mu : ℝ) :
    ∀ᵐ x ∂(thzFadingMeasure alpha mu), 0 < x := by
  rw [thzFadingMeasure_def]
  have hm : Measurable (fun y : ℝ ↦ y ^ (2 / alpha)) := by fun_prop
  rw [ae_map_iff hm.aemeasurable measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure mu mu] with y hy
  exact Real.rpow_pos_of_pos hy _

/-- `thzFadingMeasure alpha mu` is atomless (`NullSingletonClass`) whenever `0 < alpha`. -/
theorem nullSingletonClass_thzFadingMeasure {alpha : ℝ} (hα : 0 < alpha) (mu : ℝ) :
    NullSingletonClass (thzFadingMeasure alpha mu) := by
  refine ⟨fun x ↦ ?_⟩
  have hm : Measurable (fun y : ℝ ↦ y ^ (2 / alpha)) := by fun_prop
  rw [thzFadingMeasure_def, Measure.map_apply hm (measurableSet_singleton x)]
  have hpos : (gammaMeasure mu mu) (Ioi (0 : ℝ))ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure mu mu)
  have hsub : (fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' {x} ∩ Ioi 0 =
      ({x ^ (alpha / 2)} ∩ Ioi 0 : Set ℝ) ∩ {y : ℝ | y ^ (2 / alpha) = x} := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioi, mem_ofPred_eq]
    refine ⟨fun ⟨hyx, hy0⟩ ↦ ?_, fun ⟨⟨hyx, hy0⟩, hpow⟩ ↦ ⟨hpow, hy0⟩⟩
    have hxpow : x ^ (alpha / 2) = y := by
      rw [← hyx, ← Real.rpow_mul hy0.le,
        show (2 / alpha) * (alpha / 2) = 1 by field_simp [hα.ne'], Real.rpow_one]
    exact ⟨⟨hxpow.symm, hy0⟩, hyx⟩
  have hzero1 : (gammaMeasure mu mu) ((fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' {x} ∩ Ioi 0) = 0 := by
    rw [hsub]
    exact measure_mono_null (inter_subset_left.trans inter_subset_left) (measure_singleton _)
  have hzero2 : (gammaMeasure mu mu) ((fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' {x} ∩ (Ioi 0)ᶜ) = 0 :=
    measure_mono_null inter_subset_right hpos
  have hunion : (fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' {x} =
      ((fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' {x} ∩ Ioi 0) ∪
        ((fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' {x} ∩ (Ioi 0)ᶜ) := by
    rw [← inter_union_distrib_left, union_compl_self, inter_univ]
  rw [hunion]
  exact measure_union_null hzero1 hzero2

/-- Exact CCDF of the $\alpha$-$\mu$ fading distribution `thzFadingMeasure` for $m \ge 0$:
$\overline{F}_{\mathcal{X}_{\mathrm{THz}}}(m) = \Gamma(\mu, \mu m^{\alpha/2}) / \Gamma(\mu)$. -/
theorem thzFadingMeasure_real_Ioi {alpha mu : ℝ} (hα : 0 < alpha) (hμ : 0 < mu)
    {m : ℝ} (hm : 0 ≤ m) :
    (thzFadingMeasure alpha mu).real (Ioi m) =
      Real.regularizedUpperGamma mu (mu * m ^ (alpha / 2)) := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · have _ : IsProbabilityMeasure (thzFadingMeasure alpha mu) :=
      isProbabilityMeasure_thzFadingMeasure hμ
    have h1 : (thzFadingMeasure alpha mu).real (Ioi 0) = 1 := by
      have hae := ae_pos_thzFadingMeasure alpha mu
      have hnull : (thzFadingMeasure alpha mu) (Ioi 0)ᶜ = 0 := ae_iff.mp hae
      have heq : (thzFadingMeasure alpha mu) (Ioi 0) = (thzFadingMeasure alpha mu) univ := by
        rw [← compl_compl (Ioi (0 : ℝ)), measure_compl measurableSet_Ioi.compl (measure_ne_top _ _),
          hnull, tsub_zero]
      simp [Measure.real, heq, measure_univ]
    have ha2 : (alpha / 2 : ℝ) ≠ 0 := (half_pos hα).ne'
    rw [h1, Real.zero_rpow ha2, mul_zero, Real.regularizedUpperGamma_zero_right hμ]
  · have hm_meas : Measurable (fun y : ℝ ↦ y ^ (2 / alpha)) := by fun_prop
    simp only [Measure.real]
    rw [thzFadingMeasure_def, Measure.map_apply hm_meas measurableSet_Ioi]
    have hpre : (fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' Ioi m ∩ Ioi 0 = Ioi (m ^ (alpha / 2)) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨hy, hy0⟩
        calc m ^ (alpha / 2) < (y ^ (2 / alpha)) ^ (alpha / 2) :=
              Real.rpow_lt_rpow hm_pos.le hy (half_pos hα)
          _ = y := by
              rw [← Real.rpow_mul hy0.le,
                show (2 / alpha) * (alpha / 2) = 1 by field_simp [hα.ne'], Real.rpow_one]
      · intro hy
        have hm0 : 0 < m ^ (alpha / 2) := Real.rpow_pos_of_pos hm_pos _
        have hy0 : 0 < y := hm0.trans hy
        refine ⟨?_, hy0⟩
        calc m = (m ^ (alpha / 2)) ^ (2 / alpha) := by
              rw [← Real.rpow_mul hm_pos.le,
                show (alpha / 2) * (2 / alpha) = 1 by field_simp [hα.ne'], Real.rpow_one]
          _ < y ^ (2 / alpha) := Real.rpow_lt_rpow hm0.le hy (div_pos two_pos hα)
    have hpos : (gammaMeasure mu mu) (Ioi (0 : ℝ))ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure mu mu)
    have hmes :
        (gammaMeasure mu mu) ((fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' Ioi m) =
          (gammaMeasure mu mu) (Ioi (m ^ (alpha / 2))) := by
      have hs : (fun y : ℝ ↦ y ^ (2 / alpha)) ⁻¹' Ioi m \ Ioi 0 ⊆ (Ioi 0)ᶜ := fun _ h ↦ h.2
      rw [← measure_inter_add_sdiff _ measurableSet_Ioi, hpre,
        measure_mono_null hs hpos, add_zero]
    rw [hmes, ← Measure.real_def, TauCeti.Probability.measureReal_Ioi_gammaMeasure hμ hμ,
      Real.regularizedUpperGamma_eq_one_sub hμ]

/-- Exact closed-tail survival probability of `thzFadingMeasure` for $m \ge 0$. -/
theorem thzFadingMeasure_real_Ici {alpha mu : ℝ} (hα : 0 < alpha) (hμ : 0 < mu)
    {m : ℝ} (hm : 0 ≤ m) :
    (thzFadingMeasure alpha mu).real (Ici m) =
      Real.regularizedUpperGamma mu (mu * m ^ (alpha / 2)) := by
  have _ : NullSingletonClass (thzFadingMeasure alpha mu) :=
    nullSingletonClass_thzFadingMeasure hα mu
  rw [measureReal_Ici_eq_Ioi]
  exact thzFadingMeasure_real_Ioi hα hμ hm

/-- First moment of the $\alpha$-$\mu$ fading distribution:
$\mathbb{E}[\mathcal{X}_{\mathrm{THz}}] = \mu^{-2/\alpha} \Gamma(\mu + 2/\alpha) / \Gamma(\mu)$. -/
theorem thzFadingMeasure_mean {alpha mu : ℝ} (hα : 0 < alpha) (hμ : 0 < mu) :
    ∫ x, x ∂(thzFadingMeasure alpha mu) =
      mu ^ (-(2 / alpha)) * Real.Gamma (mu + 2 / alpha) / Real.Gamma mu := by
  have hm : Measurable (fun y : ℝ ↦ y ^ (2 / alpha)) := by fun_prop
  rw [thzFadingMeasure_def, integral_map hm.aemeasurable continuous_id'.aestronglyMeasurable]
  exact TauCeti.Probability.integral_rpow_gammaMeasure hμ hμ (by linarith [div_pos two_pos hα])

/-- When $\alpha = 2$ (Nakagami-$m$ fading power), the mean equals $1$ for every $\mu > 0$. -/
theorem thzFadingMeasure_mean_two {mu : ℝ} (hμ : 0 < mu) :
    ∫ x, x ∂(thzFadingMeasure 2 mu) = 1 := by
  rw [thzFadingMeasure_mean two_pos hμ, div_self two_ne_zero, Real.rpow_neg_one,
    Real.Gamma_add_one hμ.ne']
  field_simp [hμ.ne', (Real.Gamma_pos_of_pos hμ).ne']

/-! ### Link survival and source-decoding acceptance probabilities -/

/-- Exact survival probability
$\mathbb{P}[\mathrm{SNR}_{\mathrm{RF}}(r, \mathcal{X}_{\mathrm{RF}}) > \tau]$ for $r > 0$ and
$\tau \ge 0$. -/
theorem rfFadingMeasure_real_snr_gt {p : RFParams} (hp : p.Positive) {r tau : ℝ}
    (hr : 0 < r) (htau : 0 ≤ tau) :
    rfFadingMeasure.real {x | tau < p.snr r x} =
      Real.exp (-tau * r ^ p.beta * p.noise / (p.eps * p.gain * p.gamma)) := by
  rcases (RFParams.positive_iff p).mp hp with ⟨heps, hgain, _, _, _, hnoise, _⟩
  have hgam : 0 < p.gamma := p.gamma_pos hp
  have hrp : 0 < r ^ (-p.beta) := Real.rpow_pos_of_pos hr _
  let c : ℝ := p.eps * p.gain * p.gamma * r ^ (-p.beta) / p.noise
  have hc : 0 < c := by dsimp [c]; positivity
  have hset : {x : ℝ | tau < p.snr r x} = Ioi (tau / c) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioi]
    rw [RFParams.snr_def]
    have hmul : p.eps * p.gain * p.gamma * r ^ (-p.beta) * x / p.noise = c * x := by
      dsimp [c]; ring
    rw [hmul, div_lt_iff₀' hc]
  have hdiv_nn : 0 ≤ tau / c := div_nonneg htau hc.le
  rw [hset, rfFadingMeasure_real_Ioi, ite_eq_left hdiv_nn]
  congr 1
  have hrneg : r ^ (-p.beta) = (r ^ p.beta)⁻¹ := Real.rpow_neg hr.le p.beta
  dsimp [c]
  rw [hrneg]
  field_simp [heps.ne', hgain.ne', hgam.ne', hnoise.ne', (Real.rpow_pos_of_pos hr p.beta).ne']

/-- Relay-to-$D$ RF link success probability equals `rfLinkSuccessProb net ρ` for $\rho > 0$. -/
theorem rfFadingMeasure_real_snr_gt_rateThreshold {net : HybridRelayNetwork} (hpos : net.Positive)
    {ρ : ℝ} (hρ : 0 < ρ) :
    rfFadingMeasure.real {x | rateThreshold net.rf.bw net.yTh < net.rf.snr ρ x} =
      rfLinkSuccessProb net ρ := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, _, _, _, hyTh⟩
  have hbw : 0 < net.rf.bw := (RFParams.positive_iff net.rf).mp hrf |>.2.2.2.2.1
  rw [rfFadingMeasure_real_snr_gt hrf hρ (rateThreshold_pos hbw hyTh).le, rfLinkSuccessProb_def]

/-- Non-strict threshold survival probability $\mathbb{P}[\mathrm{SNR}_{\mathrm{RF}}(r,
\mathcal{X}_{\mathrm{RF}}) \ge \tau]$ agrees with strict survival for $r > 0$. -/
theorem rfFadingMeasure_real_snr_ge {p : RFParams} (hp : p.Positive) {r tau : ℝ}
    (hr : 0 < r) :
    rfFadingMeasure.real {x | tau ≤ p.snr r x} = rfFadingMeasure.real {x | tau < p.snr r x} := by
  have hgam : 0 < p.gamma := p.gamma_pos hp
  rcases (RFParams.positive_iff p).mp hp with ⟨heps, hgain, _, _, _, hnoise, _⟩
  have hrp : 0 < r ^ (-p.beta) := Real.rpow_pos_of_pos hr _
  let c : ℝ := p.eps * p.gain * p.gamma * r ^ (-p.beta) / p.noise
  have hc : 0 < c := by dsimp [c]; positivity
  have hset_ge : {x : ℝ | tau ≤ p.snr r x} = Ici (tau / c) := by
    ext x; simp only [mem_ofPred_eq, mem_Ici]; rw [RFParams.snr_def]
    rw [show p.eps * p.gain * p.gamma * r ^ (-p.beta) * x / p.noise = c * x by dsimp [c]; ring,
      div_le_iff₀' hc]
  rw [hset_ge, measureReal_Ici_eq_Ioi]
  have hset_gt : {x : ℝ | tau < p.snr r x} = Ioi (tau / c) := by
    ext x; simp only [mem_ofPred_eq, mem_Ioi]; rw [RFParams.snr_def]
    rw [show p.eps * p.gain * p.gamma * r ^ (-p.beta) * x / p.noise = c * x by dsimp [c]; ring,
      div_lt_iff₀' hc]
  rw [hset_gt]

/-- Effective RF thinned spatial density equals $\lambda_{\mathrm{RF}} \cdot
\mathbb{P}[\mathrm{SNR}_{\mathrm{RF}, S}(x) > \tau_{\mathrm{RF}}]$ away from $S$. -/
theorem rfThinnedDensity_eq_density_mul_measureReal {net : HybridRelayNetwork}
    (hpos : net.Positive) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ sourceLoc net.rSD) :
    net.rf.density *
        rfFadingMeasure.real {g | rateThreshold net.rf.bw net.yTh <
          net.rf.snr (dist x (sourceLoc net.rSD)) g} =
      rfThinnedDensity net x := by
  rw [rfFadingMeasure_real_snr_gt_rateThreshold hpos (dist_pos.mpr hx), rfLinkSuccessProb_def,
    rfThinnedDensity_def]
  ring_nf

/-- Exact survival probability
$\mathbb{P}[\mathrm{SNR}_{\mathrm{THz}}(r, \mathcal{X}_{\mathrm{THz}}) > \tau]$ for $r > 0$
and $\tau \ge 0$. -/
theorem thzFadingMeasure_real_snr_gt {p : THzParams} (hp : p.Positive) {r tau : ℝ}
    (hr : 0 < r) (htau : 0 ≤ tau) :
    (thzFadingMeasure p.alpha p.mu).real {x | tau < p.snr r x} =
      Real.regularizedUpperGamma p.mu (p.mu * (tau * r ^ 2 * p.noise /
        (p.eps * p.gain * p.gamma * Real.exp (-p.beta * r))) ^ (p.alpha / 2)) := by
  rcases (THzParams.positive_iff p).mp hp with ⟨heps, hgain, _, _, hα, hμ, _, hnoise, _⟩
  have hgam : 0 < p.gamma := p.gamma_pos hp
  let c : ℝ := p.eps * p.gain * p.gamma * Real.exp (-p.beta * r) / (p.noise * r ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hset : {x : ℝ | tau < p.snr r x} = Ioi (tau / c) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioi]
    rw [THzParams.snr_def]
    have hmul : p.eps * p.gain * p.gamma * Real.exp (-p.beta * r) * x / (p.noise * r ^ 2) =
        c * x := by
      dsimp [c]; ring
    rw [hmul, div_lt_iff₀' hc]
  rw [hset, thzFadingMeasure_real_Ioi hα hμ (div_nonneg htau hc.le)]
  congr 3
  dsimp [c]
  field_simp [heps.ne', hgain.ne', hgam.ne', hnoise.ne', hr.ne', (Real.exp_pos _).ne']

/-- Non-strict threshold survival probability $\mathbb{P}[\mathrm{SNR}_{\mathrm{THz}}(r,
\mathcal{X}_{\mathrm{THz}}) \ge \tau]$ agrees with strict survival for $r > 0$. -/
theorem thzFadingMeasure_real_snr_ge {p : THzParams} (hp : p.Positive) {r tau : ℝ}
    (hr : 0 < r) :
    (thzFadingMeasure p.alpha p.mu).real {x | tau ≤ p.snr r x} =
      (thzFadingMeasure p.alpha p.mu).real {x | tau < p.snr r x} := by
  rcases (THzParams.positive_iff p).mp hp with ⟨heps, hgain, _, _, hα, _, _, hnoise, _⟩
  have hgam : 0 < p.gamma := p.gamma_pos hp
  let c : ℝ := p.eps * p.gain * p.gamma * Real.exp (-p.beta * r) / (p.noise * r ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have _ : NullSingletonClass (thzFadingMeasure p.alpha p.mu) :=
    nullSingletonClass_thzFadingMeasure hα p.mu
  have hset_ge : {x : ℝ | tau ≤ p.snr r x} = Ici (tau / c) := by
    ext x; simp only [mem_ofPred_eq, mem_Ici]; rw [THzParams.snr_def]
    rw [show p.eps * p.gain * p.gamma * Real.exp (-p.beta * r) * x / (p.noise * r ^ 2) =
      c * x by dsimp [c]; ring, div_le_iff₀' hc]
  have hset_gt : {x : ℝ | tau < p.snr r x} = Ioi (tau / c) := by
    ext x; simp only [mem_ofPred_eq, mem_Ioi]; rw [THzParams.snr_def]
    rw [show p.eps * p.gain * p.gamma * Real.exp (-p.beta * r) * x / (p.noise * r ^ 2) =
      c * x by dsimp [c]; ring, div_lt_iff₀' hc]
  rw [hset_ge, hset_gt, measureReal_Ici_eq_Ioi]

/-- Relay-to-$D$ THz link success probability equals `thzLinkSuccessProb net ρ` for $\rho > 0$. -/
theorem thzFadingMeasure_real_snr_gt_rateThreshold {net : HybridRelayNetwork} (hpos : net.Positive)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (thzFadingMeasure net.thz.alpha net.thz.mu).real
        {x | rateThreshold net.thz.bw net.yTh < net.thz.snr ρ x} =
      thzLinkSuccessProb net ρ := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨_, hthz, _, _, hyTh⟩
  have hbw : 0 < net.thz.bw := (THzParams.positive_iff net.thz).mp hthz |>.2.2.2.2.2.2.1
  rw [thzFadingMeasure_real_snr_gt hthz hρ (rateThreshold_pos hbw hyTh).le,
    thzLinkSuccessProb_def]

/-- Effective THz thinned spatial density equals $\lambda_{\mathrm{THz}} \cdot
\mathbb{P}[\mathrm{SNR}_{\mathrm{THz}, S}(x) > \tau_{\mathrm{THz}}]$ away from $S$. -/
theorem thzThinnedDensity_eq_density_mul_measureReal {net : HybridRelayNetwork}
    (hpos : net.Positive) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ sourceLoc net.rSD) :
    net.thz.density *
        (thzFadingMeasure net.thz.alpha net.thz.mu).real
          {g | rateThreshold net.thz.bw net.yTh <
            net.thz.snr (dist x (sourceLoc net.rSD)) g} =
      thzThinnedDensity net x := by
  rw [thzFadingMeasure_real_snr_gt_rateThreshold hpos (dist_pos.mpr hx),
    thzLinkSuccessProb_def, thzThinnedDensity_def]
  congr 4
  rw [show -net.thz.beta * dist x (sourceLoc net.rSD) =
    -(net.thz.beta * dist x (sourceLoc net.rSD)) by ring, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']

/-! ### Polar-coordinate geometry and density transformations -/

/-- Squared Euclidean distance from `polarPoint ρ θ` to `sourceLoc rSD` equals
`distSqPolar rSD ρ θ`. -/
theorem dist_sq_polarPoint_sourceLoc (rSD ρ θ : ℝ) :
    dist (polarPoint ρ θ) (sourceLoc rSD) ^ 2 = distSqPolar rSD ρ θ := by
  rw [polarPoint_def, sourceLoc_def, distSqPolar_def, dist_eq_norm, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
    sub_zero]
  have htrig := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Nonnegativity of `distSqPolar rSD ρ θ` for all real parameters. -/
theorem distSqPolar_nonneg (rSD ρ θ : ℝ) : 0 ≤ distSqPolar rSD ρ θ := by
  rw [← dist_sq_polarPoint_sourceLoc rSD ρ θ]
  exact sq_nonneg _

/-- Euclidean distance from `polarPoint ρ θ` to `sourceLoc rSD` equals
$\sqrt{\rho^2 + R_{SD}^2 - 2\rho R_{SD}\cos\theta}$. -/
theorem dist_polarPoint_sourceLoc (rSD ρ θ : ℝ) :
    dist (polarPoint ρ θ) (sourceLoc rSD) = Real.sqrt (distSqPolar rSD ρ θ) := by
  rw [← dist_sq_polarPoint_sourceLoc rSD ρ θ, Real.sqrt_sq dist_nonneg]

/-- Euclidean norm of `polarPoint ρ θ` equals $|\rho|$. -/
theorem norm_polarPoint (ρ θ : ℝ) : ‖polarPoint ρ θ‖ = |ρ| := by
  have hsq : ‖polarPoint ρ θ‖ ^ 2 = ρ ^ 2 := by
    rw [polarPoint_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (hsq ▸ Real.sqrt_sq_eq_abs ρ)

/-- Effective RF thinned density evaluated at `polarPoint ρ θ` agrees with
`rfThinnedDensityPolar`. -/
theorem rfThinnedDensity_polarPoint (net : HybridRelayNetwork) (ρ θ : ℝ) :
    rfThinnedDensity net (polarPoint ρ θ) = rfThinnedDensityPolar net ρ θ := by
  rw [rfThinnedDensity_def, rfThinnedDensityPolar_def, dist_polarPoint_sourceLoc,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (distSqPolar_nonneg net.rSD ρ θ),
    show (1 / 2 : ℝ) * net.rf.beta = net.rf.beta / 2 by ring]

/-- Effective THz thinned density evaluated at `polarPoint ρ θ` agrees with
`thzThinnedDensityPolar`. -/
theorem thzThinnedDensity_polarPoint (net : HybridRelayNetwork) (ρ θ : ℝ) :
    thzThinnedDensity net (polarPoint ρ θ) = thzThinnedDensityPolar net ρ θ := by
  rw [thzThinnedDensity_def, thzThinnedDensityPolar_def, dist_polarPoint_sourceLoc,
    Real.sq_sqrt (distSqPolar_nonneg net.rSD ρ θ)]
  congr 4
  rw [show -net.thz.beta * √(distSqPolar net.rSD ρ θ) =
    -(net.thz.beta * √(distSqPolar net.rSD ρ θ)) by ring, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']

end Papers.arxiv_2303_10021
