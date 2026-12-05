module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Bouteggui, Fatiha Merazka, Gunes
   Karabulut Kurt, "Effective Capacity Analysis of H-ARQ Assisted Cooperative Communication
   Systems", arXiv:2304.13503 (v1), https://arxiv.org/abs/2304.13503. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2304.13503/README.md.
-/

public import «Papers».arxiv_2304_13503.EffectiveCapacity
public import «Papers».arxiv_2304_13503.ErlangConvolution
public import «Papers».arxiv_2304_13503.HARQIROutage

import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# End-to-End Rayleigh Fading Effective Capacity Theorems

Combines the Markov-reward effective capacity framework (`EffectiveCapacity`) with the
closed-form Rayleigh fading outage probabilities for Strategy I ARQ (`ErlangConvolution`),
Strategy II HARQ-RR (`ErlangConvolution`), and Strategy II HARQ-IR (`HARQIROutage`).

## Main declarations

* `rayleighOutageProb_pos`: strict positivity of single-transmission Rayleigh outage
  probabilities (`rayleighOutageProb_lt_one` is proved in `ErlangConvolution`).
* `strategyI_rayleigh_effectiveCapacity_pos`, `strategyI_rayleigh_tendsto`: spectral-radius
  bounds, strict positivity, and $k \to \infty$ convergence of effective capacity for Strategy I
  over asymmetric Rayleigh fading channels.
* `harqRRSingleLinkOutage_pos`, `harqRRSingleLinkOutage_lt_one`, `harqRRTwoLinkOutage_pos`,
  `harqRRTwoLinkOutage_lt_one`, `strategyII_harqRR_rayleigh_effectiveCapacity_pos`,
  `strategyII_harqRR_rayleigh_tendsto`: non-degeneracy, spectral-radius bounds, strict positivity,
  and convergence of effective capacity for Strategy II with HARQ-RR over Rayleigh channels.
* `harqIRSingleLinkOutage_pos`, `harqIRSingleLinkOutage_lt_one`, `harqIRTwoLinkOutage_pos`,
  `harqIRTwoLinkOutage_lt_one`, `strategyII_harqIR_rayleigh_effectiveCapacity_pos`,
  `strategyII_harqIR_rayleigh_tendsto`: non-degeneracy, spectral-radius bounds, strict positivity,
  and convergence of effective capacity for Strategy II with HARQ-IR over Rayleigh channels.

## Source correspondence

* `EC_HARQ_Paper_one_colum.tex`:
  * Section IV-A (`\label{Ou_ARQ}`): `rayleighOutageProb_pos`,
    `strategyI_rayleigh_effectiveCapacity_pos`, `strategyI_rayleigh_tendsto`
  * Section IV-B (`\label{HARQRR}`, `\label{Farss1}`, `\label{Farss2}`):
    `harqRRSingleLinkOutage_pos`, `harqRRSingleLinkOutage_lt_one`, `harqRRTwoLinkOutage_pos`,
    `harqRRTwoLinkOutage_lt_one`, `strategyII_harqRR_rayleigh_effectiveCapacity_pos`,
    `strategyII_harqRR_rayleigh_tendsto`
  * Section IV-C (`\label{Qsdk11}`–`\label{Qsdsrsrd2}`):
    `harqIRSingleLinkOutage_pos`, `harqIRSingleLinkOutage_lt_one`, `harqIRTwoLinkOutage_pos`,
    `harqIRTwoLinkOutage_lt_one`, `strategyII_harqIR_rayleigh_effectiveCapacity_pos`,
    `strategyII_harqIR_rayleigh_tendsto`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2304_13503

private lemma prob_lt_one_of_compl_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : P univ = 1) {S : Set Ω} (hS : MeasurableSet S) (hc : 0 < P Sᶜ) :
    P.real S < 1 := by
  have huniv : P S + P Sᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hS.compl, union_compl_self, hP]
  have hlt : P S < 1 := by
    by_contra hge
    have h1 : 1 ≤ P S := not_lt.mp hge
    have hsum : 1 + P Sᶜ ≤ 1 := by
      calc
        1 + P Sᶜ ≤ P S + P Sᶜ := add_le_add_left h1 (P Sᶜ)
        _ = 1 := huniv
    have h0 : P Sᶜ = 0 := nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hsum))
    exact hc.ne' h0
  rw [measureReal_def]
  exact (ENNReal.toReal_lt_toReal (lt_trans hlt ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hlt

/-! ### 1. Strategy I effective capacity over Rayleigh fading channels -/

/-- For average SNR `Γ > 0`, fading variance `δsq > 0`, and positive target rate `R > 0`, the
single-transmission Rayleigh outage probability is strictly positive. -/
theorem rayleighOutageProb_pos {Γ δsq R : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq) (hR : 0 < R) :
    0 < rayleighOutageProb Γ δsq R := by
  have hpow : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  have hΘ : 0 < (2 ^ R - 1) / (Γ * δsq) := div_pos (sub_pos.mpr hpow) (mul_pos hΓ hδ)
  rw [rayleighOutageProb_def, sub_pos, Real.exp_lt_one_iff]
  linarith

/-- Spectral-radius bounds and strict positivity of effective capacity for Strategy I over
asymmetric Rayleigh fading channels (`R > 0`, `θ > 0`, `Γuv > 0`, `δuvSq > 0`). -/
theorem strategyI_rayleigh_effectiveCapacity_pos
    {Γsd δsdSq Γsr δsrSq Γrd δrdSq θ R : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓsr : 0 < Γsr) (hδsr : 0 < δsrSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hθ : 0 < θ) (hR : 0 < R) :
    let Qsd := rayleighOutageProb Γsd δsdSq R
    let Qsr := rayleighOutageProb Γsr δsrSq R
    let Qrd := rayleighOutageProb Γrd δrdSq R
    let A := strategyIMatrix Qsd Qsr Qrd (1 - Qsd) (1 - Qsr) (1 - Qrd) θ R
    0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧ 0 < effectiveCapacity A θ := by
  exact corollary1_strategyI_effectiveCapacity_pos
    (rayleighOutageProb_pos hΓsd hδsd hR) (rayleighOutageProb_lt_one Γsd δsdSq R)
    (rayleighOutageProb_pos hΓsr hδsr hR) (rayleighOutageProb_lt_one Γsr δsrSq R)
    (rayleighOutageProb_pos hΓrd hδrd hR) (rayleighOutageProb_lt_one Γrd δrdSq R)
    rfl rfl rfl hθ hR

/-- Convergence of the finite-horizon effective capacity of Strategy I over Rayleigh fading
channels as $k \to \infty$ from either initial mode. -/
theorem strategyI_rayleigh_tendsto
    {Γsd δsdSq Γsr δsrSq Γrd δrdSq R : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓsr : 0 < Γsr) (hδsr : 0 < δsrSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hR : 0 < R)
    {θ : ℝ} (hθ : θ ≠ 0) (s₀ : Fin 2) :
    let Qsd := rayleighOutageProb Γsd δsdSq R
    let Qsr := rayleighOutageProb Γsr δsrSq R
    let Qrd := rayleighOutageProb Γrd δrdSq R
    Tendsto
      (fun k : ℕ ↦
        finiteEffectiveCapacity 1
          (strategyITransitionProb Qsd Qsr Qrd (1 - Qsd) (1 - Qsr) (1 - Qrd)) θ R k s₀)
      atTop
      (𝓝 (effectiveCapacity
        (strategyIMatrix Qsd Qsr Qrd (1 - Qsd) (1 - Qsr) (1 - Qrd) θ R) θ)) := by
  exact corollary1_strategyI_tendsto
    (rayleighOutageProb_pos hΓsd hδsd hR) (rayleighOutageProb_lt_one Γsd δsdSq R)
    (rayleighOutageProb_pos hΓsr hδsr hR) (rayleighOutageProb_lt_one Γsr δsrSq R)
    (rayleighOutageProb_pos hΓrd hδrd hR) (rayleighOutageProb_lt_one Γrd δrdSq R)
    rfl rfl rfl hθ s₀

/-! ### 2. Strategy II with HARQ-RR over Rayleigh fading channels -/

private lemma gammaMeasure_Ioo_pos {a r x y : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : 0 ≤ x) (hxy : x < y) :
    0 < gammaMeasure a r (Ioo x y) := by
  have hm : Measurable (ENNReal.ofReal ∘ gammaPDFReal a r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Ioo]
  change 0 < ∫⁻ z in Ioo x y, (ENNReal.ofReal ∘ gammaPDFReal a r) z
  rw [lintegral_pos_iff_support hm, Measure.restrict_apply' measurableSet_Ioo]
  have hsub : Ioo x y ⊆ Function.support (ENNReal.ofReal ∘ gammaPDFReal a r) ∩ Ioo x y := by
    intro z hz
    refine ⟨?_, hz⟩
    rw [Function.mem_support, Function.comp_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact gammaPDFReal_pos ha hr (hx.trans_lt hz.1)
  have hvol : 0 < volume (Ioo x y) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le hvol (measure_mono hsub)

private lemma gammaMeasure_Ioi_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 ≤ x) :
    0 < gammaMeasure a r (Ioi x) := by
  have hm : Measurable (ENNReal.ofReal ∘ gammaPDFReal a r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Ioi]
  change 0 < ∫⁻ z in Ioi x, (ENNReal.ofReal ∘ gammaPDFReal a r) z
  rw [lintegral_pos_iff_support hm, Measure.restrict_apply' measurableSet_Ioi]
  have hsub : Ioi x ⊆ Function.support (ENNReal.ofReal ∘ gammaPDFReal a r) ∩ Ioi x := by
    intro z hz
    refine ⟨?_, hz⟩
    rw [Function.mem_support, Function.comp_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact gammaPDFReal_pos ha hr (hx.trans_lt hz)
  have hvol : 0 < volume (Ioi x) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  exact lt_of_lt_of_le hvol (measure_mono hsub)

/-- Single-link HARQ-RR outage probability is strictly positive for `1 ≤ k₁`, `R > 0`, `Γ > 0`,
and `δsq > 0`. -/
theorem harqRRSingleLinkOutage_pos {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {Γ δsq R : ℝ}
    (hΓ : 0 < Γ) (hδ : 0 < δsq) (hR : 0 < R) :
    0 < harqRRSingleLinkOutage k₁ Γ δsq R := by
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrate : 0 < 1 / (Γ * δsq) := one_div_pos.mpr (mul_pos hΓ hδ)
  have hθ : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  let _ : IsProbabilityMeasure (gammaMeasure (k₁ : ℝ) (1 / (Γ * δsq))) :=
    isProbabilityMeasure_gammaMeasure hk₁pos hrate
  rw [harqRRSingleLinkOutage_eq_cdf_gammaMeasure hk₁ hΓ hδ R, cdf_eq_real, measureReal_def]
  have hle : gammaMeasure (k₁ : ℝ) (1 / (Γ * δsq)) (Ioo 0 ((2 : ℝ) ^ R - 1)) ≤
      gammaMeasure (k₁ : ℝ) (1 / (Γ * δsq)) (Iic ((2 : ℝ) ^ R - 1)) :=
    measure_mono fun _ hz ↦ hz.2.le
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le (gammaMeasure_Ioo_pos hk₁pos hrate le_rfl hθ) hle).ne'
    (measure_ne_top _ _)

/-- Single-link HARQ-RR outage probability is strictly less than `1` for `1 ≤ k₁`, `R > 0`,
`Γ > 0`, and `δsq > 0`. -/
theorem harqRRSingleLinkOutage_lt_one {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {Γ δsq R : ℝ}
    (hΓ : 0 < Γ) (hδ : 0 < δsq) (hR : 0 < R) :
    harqRRSingleLinkOutage k₁ Γ δsq R < 1 := by
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrate : 0 < 1 / (Γ * δsq) := one_div_pos.mpr (mul_pos hΓ hδ)
  have hθ : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  let _ : IsProbabilityMeasure (gammaMeasure (k₁ : ℝ) (1 / (Γ * δsq))) :=
    isProbabilityMeasure_gammaMeasure hk₁pos hrate
  rw [harqRRSingleLinkOutage_eq_cdf_gammaMeasure hk₁ hΓ hδ R, cdf_eq_real]
  refine prob_lt_one_of_compl_pos
    (measure_univ : gammaMeasure (k₁ : ℝ) (1 / (Γ * δsq)) univ = 1) measurableSet_Iic ?_
  rw [compl_Iic]
  exact gammaMeasure_Ioi_pos hk₁pos hrate hθ.le

/-- Two-link cooperative HARQ-RR outage probability is strictly positive for `1 ≤ k₁`, `1 ≤ k₂`,
`Γsd * δsdSq ≠ Γrd * δrdSq`, and `R > 0`. -/
theorem harqRRTwoLinkOutage_pos {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Γsd δsdSq Γrd δrdSq R : ℝ} (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hne : Γsd * δsdSq ≠ Γrd * δrdSq) (hR : 0 < R) :
    0 < harqRRTwoLinkOutage k₁ Γsd δsdSq k₂ Γrd δrdSq R := by
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₂pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₁ : 0 < 1 / (Γsd * δsdSq) := one_div_pos.mpr (mul_pos hΓsd hδsd)
  have hr₂ : 0 < 1 / (Γrd * δrdSq) := one_div_pos.mpr (mul_pos hΓrd hδrd)
  have hθ : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  let μ₁ := gammaMeasure (k₁ : ℝ) (1 / (Γsd * δsdSq))
  let μ₂ := gammaMeasure (k₂ : ℝ) (1 / (Γrd * δrdSq))
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_gammaMeasure hk₁pos hr₁
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_gammaMeasure hk₂pos hr₂
  rw [harqRRTwoLinkOutage_eq_cdf_conv hk₁ hk₂ hΓsd hδsd hΓrd hδrd hne R,
    cdf_eq_real, measureReal_def, Measure.conv,
    Measure.map_apply measurable_add measurableSet_Iic]
  have hsub : Ioo 0 (((2 : ℝ) ^ R - 1) / 2) ×ˢ Ioo 0 (((2 : ℝ) ^ R - 1) / 2) ⊆
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iic ((2 : ℝ) ^ R - 1) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_preimage, mem_Iic]; linarith [hx.2, hy.2]
  have hbox : 0 < (μ₁.prod μ₂)
      (Ioo 0 (((2 : ℝ) ^ R - 1) / 2) ×ˢ Ioo 0 (((2 : ℝ) ^ R - 1) / 2)) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero
      (gammaMeasure_Ioo_pos hk₁pos hr₁ le_rfl (half_pos hθ)).ne'
      (gammaMeasure_Ioo_pos hk₂pos hr₂ le_rfl (half_pos hθ)).ne')
  exact ENNReal.toReal_pos (lt_of_lt_of_le hbox (measure_mono hsub)).ne' (measure_ne_top _ _)

/-- Two-link cooperative HARQ-RR outage probability is strictly less than `1`. -/
theorem harqRRTwoLinkOutage_lt_one {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Γsd δsdSq Γrd δrdSq R : ℝ} (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hne : Γsd * δsdSq ≠ Γrd * δrdSq) (hR : 0 < R) :
    harqRRTwoLinkOutage k₁ Γsd δsdSq k₂ Γrd δrdSq R < 1 := by
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₂pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₁ : 0 < 1 / (Γsd * δsdSq) := one_div_pos.mpr (mul_pos hΓsd hδsd)
  have hr₂ : 0 < 1 / (Γrd * δrdSq) := one_div_pos.mpr (mul_pos hΓrd hδrd)
  have hθ : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  let μ₁ := gammaMeasure (k₁ : ℝ) (1 / (Γsd * δsdSq))
  let μ₂ := gammaMeasure (k₂ : ℝ) (1 / (Γrd * δrdSq))
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_gammaMeasure hk₁pos hr₁
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_gammaMeasure hk₂pos hr₂
  rw [harqRRTwoLinkOutage_eq_cdf_conv hk₁ hk₂ hΓsd hδsd hΓrd hδrd hne R, cdf_eq_real]
  refine prob_lt_one_of_compl_pos (measure_univ : (μ₁ ∗ μ₂) univ = 1) measurableSet_Iic ?_
  rw [compl_Iic, Measure.conv, Measure.map_apply measurable_add measurableSet_Ioi]
  have hsub : Ioi ((2 : ℝ) ^ R - 1) ×ˢ Ioi ((2 : ℝ) ^ R - 1) ⊆
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ioi ((2 : ℝ) ^ R - 1) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_preimage, mem_Ioi]; linarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
  have hbox : 0 < (μ₁.prod μ₂) (Ioi ((2 : ℝ) ^ R - 1) ×ˢ Ioi ((2 : ℝ) ^ R - 1)) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero
      (gammaMeasure_Ioi_pos hk₁pos hr₁ hθ.le).ne'
      (gammaMeasure_Ioi_pos hk₂pos hr₂ hθ.le).ne')
  exact lt_of_lt_of_le hbox (measure_mono hsub)

/-- Spectral-radius bounds and strict positivity of effective capacity for Strategy II with
HARQ-RR over asymmetric Rayleigh fading channels. -/
theorem strategyII_harqRR_rayleigh_effectiveCapacity_pos {M N : ℕ} [NeZero M] [NeZero N]
    {Γsd δsdSq Γsr δsrSq Γrd δrdSq θ R : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓsr : 0 < Γsr) (hδsr : 0 < δsrSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hne : Γsd * δsdSq ≠ Γrd * δrdSq)
    (hθ : 0 < θ) (hR : 0 < R) :
    let Qsd : Fin M → ℝ := fun l ↦ harqRRSingleLinkOutage (l.val + 1) Γsd δsdSq R
    let Qsr : Fin M → ℝ := fun l ↦ harqRRSingleLinkOutage (l.val + 1) Γsr δsrSq R
    let Qsrd : Fin M → Fin N → ℝ :=
      fun l i ↦ harqRRTwoLinkOutage (l.val + 1) Γsd δsdSq (i.val + 1) Γrd δrdSq R
    let A := strategyIIMatrix Qsd Qsr (fun l ↦ 1 - Qsd l) (fun l ↦ 1 - Qsr l)
      Qsrd (fun l i ↦ 1 - Qsrd l i) θ R
    0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧ 0 < effectiveCapacity A θ := by
  exact corollary2_strategyII_effectiveCapacity_pos
    (fun l ↦ harqRRSingleLinkOutage_pos (by omega) hΓsd hδsd hR)
    (fun l ↦ harqRRSingleLinkOutage_lt_one (by omega) hΓsd hδsd hR)
    (fun l ↦ harqRRSingleLinkOutage_pos (by omega) hΓsr hδsr hR)
    (fun l ↦ harqRRSingleLinkOutage_lt_one (by omega) hΓsr hδsr hR)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun l i ↦ harqRRTwoLinkOutage_pos (by omega) (by omega) hΓsd hδsd hΓrd hδrd hne hR)
    (fun l i ↦ harqRRTwoLinkOutage_lt_one (by omega) (by omega) hΓsd hδsd hΓrd hδrd hne hR)
    (fun _ _ ↦ rfl) hθ hR

/-- Convergence of the finite-horizon effective capacity of Strategy II with HARQ-RR over
asymmetric Rayleigh fading channels as $k \to \infty$ from every initial mode $s_0$. -/
theorem strategyII_harqRR_rayleigh_tendsto {M N : ℕ} [NeZero M] [NeZero N]
    {Γsd δsdSq Γsr δsrSq Γrd δrdSq R : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓsr : 0 < Γsr) (hδsr : 0 < δsrSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hne : Γsd * δsdSq ≠ Γrd * δrdSq) (hR : 0 < R)
    {θ : ℝ} (hθ : θ ≠ 0) (s₀ : Fin (M * (N + 1))) :
    let Qsd : Fin M → ℝ := fun l ↦ harqRRSingleLinkOutage (l.val + 1) Γsd δsdSq R
    let Qsr : Fin M → ℝ := fun l ↦ harqRRSingleLinkOutage (l.val + 1) Γsr δsrSq R
    let Qsrd : Fin M → Fin N → ℝ :=
      fun l i ↦ harqRRTwoLinkOutage (l.val + 1) Γsd δsdSq (i.val + 1) Γrd δrdSq R
    Tendsto
      (fun k : ℕ ↦
        finiteEffectiveCapacity 1
          (strategyIITransitionProb Qsd Qsr (fun l ↦ 1 - Qsd l) (fun l ↦ 1 - Qsr l)
            Qsrd (fun l i ↦ 1 - Qsrd l i)) θ R k s₀)
      atTop
      (𝓝 (effectiveCapacity
        (strategyIIMatrix Qsd Qsr (fun l ↦ 1 - Qsd l) (fun l ↦ 1 - Qsr l)
          Qsrd (fun l i ↦ 1 - Qsrd l i) θ R) θ)) := by
  exact corollary2_strategyII_tendsto
    (fun l ↦ harqRRSingleLinkOutage_pos (by omega) hΓsd hδsd hR)
    (fun l ↦ harqRRSingleLinkOutage_lt_one (by omega) hΓsd hδsd hR)
    (fun l ↦ harqRRSingleLinkOutage_pos (by omega) hΓsr hδsr hR)
    (fun l ↦ harqRRSingleLinkOutage_lt_one (by omega) hΓsr hδsr hR)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun l i ↦ harqRRTwoLinkOutage_pos (by omega) (by omega) hΓsd hδsd hΓrd hδrd hne hR)
    (fun l i ↦ harqRRTwoLinkOutage_lt_one (by omega) (by omega) hΓsd hδsd hΓrd hδrd hne hR)
    (fun _ _ ↦ rfl) hθ R s₀

/-! ### 3. Strategy II with HARQ-IR over Rayleigh fading channels -/

private lemma measurable_exponentialPDF_aux (μ : ℝ) : Measurable (exponentialPDF μ) := by
  have heq : exponentialPDF μ = fun x : ℝ ↦
      ENNReal.ofReal (if 0 ≤ x then μ * Real.exp (-(μ * x)) else 0) := by
    ext x; exact exponentialPDF_eq μ x
  rw [heq]
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)

private lemma support_exponentialPDF {μ : ℝ} (hμ : 0 < μ) :
    Function.support (exponentialPDF μ) = Ici 0 := by
  ext x
  simp only [Function.mem_support, exponentialPDF_eq μ x, ne_eq, mem_Ici]
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte, ENNReal.ofReal_eq_zero, not_le]
    exact iff_true_intro (mul_pos hμ (Real.exp_pos _))
  · simp [hx]

private lemma shiftedExpMeasure_one_Ioo_pos {μ b : ℝ} (hμ : 0 < μ) (hb : 1 < b) :
    0 < shiftedExpMeasure μ 1 (Ioo 1 b) := by
  have hpre : MeasurableSet ((fun x : ℝ ↦ x + 1) ⁻¹' Ioo 1 b) :=
    (by fun_prop : Measurable (fun x : ℝ ↦ x + 1)) measurableSet_Ioo
  rw [shiftedExpMeasure_def, Measure.map_apply (by fun_prop) measurableSet_Ioo,
    TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ hpre,
    lintegral_pos_iff_support (measurable_exponentialPDF_aux μ),
    support_exponentialPDF hμ, Measure.restrict_apply measurableSet_Ici]
  have hsub : Ioo 0 (b - 1) ⊆ Ici 0 ∩ ((fun x : ℝ ↦ x + 1) ⁻¹' Ioo 1 b) := by
    intro x hx
    refine ⟨hx.1.le, ?_⟩
    simp only [mem_preimage, mem_Ioo]; constructor <;> linarith [hx.1, hx.2]
  have hvol : 0 < volume (Ioo 0 (b - 1)) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le hvol (measure_mono hsub)

private lemma shiftedExpMeasure_one_Ioi_pos {μ b : ℝ} (hμ : 0 < μ) (hb : 1 ≤ b) :
    0 < shiftedExpMeasure μ 1 (Ioi b) := by
  have hpre : MeasurableSet ((fun x : ℝ ↦ x + 1) ⁻¹' Ioi b) :=
    (by fun_prop : Measurable (fun x : ℝ ↦ x + 1)) measurableSet_Ioi
  rw [shiftedExpMeasure_def, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ hpre,
    lintegral_pos_iff_support (measurable_exponentialPDF_aux μ),
    support_exponentialPDF hμ, Measure.restrict_apply measurableSet_Ici]
  have hsub : Ioi (b - 1) ⊆ Ici 0 ∩ ((fun x : ℝ ↦ x + 1) ⁻¹' Ioi b) := by
    intro x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    refine ⟨hx0.le, ?_⟩
    simp only [mem_preimage, mem_Ioi]; linarith [mem_Ioi.mp hx]
  have hvol : 0 < volume (Ioi (b - 1)) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  exact lt_of_lt_of_le hvol (measure_mono hsub)

private lemma prod_le_pow_of_le {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ} {r : ℝ}
    (hf : ∀ i : Fin k, 0 ≤ f i ∧ f i ≤ r) :
    ∏ i : Fin k, f i ≤ r ^ k := by
  have hr : 0 ≤ r := (hf ⟨0, by omega⟩).1.trans (hf ⟨0, by omega⟩).2
  have hgen : ∀ s : Finset (Fin k), ∏ i ∈ s, f i ≤ r ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hf a).2 ih (Finset.prod_nonneg fun i _ ↦ (hf i).1) hr
  simpa using hgen Finset.univ

private lemma pow_lt_prod_of_lt {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ i : Fin k, r < f i) :
    r ^ k < ∏ i : Fin k, f i := by
  have hgen : ∀ s : Finset (Fin k), s.Nonempty → r ^ s.card < ∏ i ∈ s, f i := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      by_cases hse : s.Nonempty
      · exact mul_lt_mul'' (hf a) (ih hse) hr (pow_nonneg hr s.card)
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        simpa using hf a
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simpa using hgen Finset.univ huniv

/-- Single-link HARQ-IR outage probability is strictly positive for `1 ≤ k`, `Γ > 0`, `δSq > 0`,
`R > 0`, and Mellin contour abscissa `γ < 1`. -/
theorem harqIRSingleLinkOutage_pos {k : ℕ} (hk : 1 ≤ k) {Γ δSq R γ : ℝ}
    (hΓ : 0 < Γ) (hδ : 0 < δSq) (hR : 0 < R) (hγ : γ < 1) :
    0 < harqIRSingleLinkOutage k Γ δSq R γ := by
  have hμ : 0 < 1 / (Γ * δSq) := one_div_pos.mpr (mul_pos hΓ hδ)
  let _ : IsProbabilityMeasure (shiftedExpMeasure (1 / (Γ * δSq)) 1) :=
    isProbabilityMeasure_shiftedExpMeasure hμ 1
  let P : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ shiftedExpMeasure (1 / (Γ * δSq)) 1)
  have hLaw : ∀ i : Fin k, HasLaw (fun ω : Fin k → ℝ ↦ ω i)
      (shiftedExpMeasure (1 / (Γ * δSq)) 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq :=
        (measurePreserving_eval (fun _ : Fin k ↦ shiftedExpMeasure (1 / (Γ * δSq)) 1) i).map_eq }
  have hIndep : iIndepFun (fun i (ω : Fin k → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [harqIRSingleLinkOutage_def, ← corollary4_singleProduct_cdf_eq_prob P hk hμ zero_lt_one
    hIndep hLaw hγ (Real.rpow_pos_of_pos zero_lt_two R), measureReal_def]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2R : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  let r : ℝ := ((2 : ℝ) ^ R) ^ ((1 : ℝ) / (k : ℝ))
  have hr1 : 1 < r := Real.one_lt_rpow h2R (one_div_pos.mpr hkpos)
  have hrk : r ^ k = (2 : ℝ) ^ R := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_pos_of_pos zero_lt_two R).le,
      one_div_mul_cancel hkpos.ne', Real.rpow_one]
  have hsub : Set.pi univ (fun _ : Fin k ↦ Ioo 1 r) ⊆
      {ω : Fin k → ℝ | (∏ i : Fin k, ω i) ≤ (2 : ℝ) ^ R} := by
    intro ω hω
    simp only [Set.mem_pi, mem_univ, mem_Ioo, forall_true_left] at hω
    exact (prod_le_pow_of_le hk fun i ↦ ⟨zero_le_one.trans (hω i).1.le, (hω i).2.le⟩).trans hrk.le
  have hbox : 0 < P (Set.pi univ (fun _ : Fin k ↦ Ioo 1 r)) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      (shiftedExpMeasure_one_Ioo_pos hμ hr1).ne')
  exact ENNReal.toReal_pos (lt_of_lt_of_le hbox (measure_mono hsub)).ne' (measure_ne_top _ _)

/-- Single-link HARQ-IR outage probability is strictly less than `1` for `1 ≤ k`, `Γ > 0`,
`δSq > 0`, `R > 0`, and Mellin contour abscissa `γ < 1`. -/
theorem harqIRSingleLinkOutage_lt_one {k : ℕ} (hk : 1 ≤ k) {Γ δSq R γ : ℝ}
    (hΓ : 0 < Γ) (hδ : 0 < δSq) (hR : 0 < R) (hγ : γ < 1) :
    harqIRSingleLinkOutage k Γ δSq R γ < 1 := by
  have hμ : 0 < 1 / (Γ * δSq) := one_div_pos.mpr (mul_pos hΓ hδ)
  let _ : IsProbabilityMeasure (shiftedExpMeasure (1 / (Γ * δSq)) 1) :=
    isProbabilityMeasure_shiftedExpMeasure hμ 1
  let P : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ shiftedExpMeasure (1 / (Γ * δSq)) 1)
  have hLaw : ∀ i : Fin k, HasLaw (fun ω : Fin k → ℝ ↦ ω i)
      (shiftedExpMeasure (1 / (Γ * δSq)) 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq :=
        (measurePreserving_eval (fun _ : Fin k ↦ shiftedExpMeasure (1 / (Γ * δSq)) 1) i).map_eq }
  have hIndep : iIndepFun (fun i (ω : Fin k → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmeas : MeasurableSet {ω : Fin k → ℝ | (∏ i : Fin k, ω i) ≤ (2 : ℝ) ^ R} :=
    measurableSet_le (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i) measurable_const
  rw [harqIRSingleLinkOutage_def, ← corollary4_singleProduct_cdf_eq_prob P hk hμ zero_lt_one
    hIndep hLaw hγ (Real.rpow_pos_of_pos zero_lt_two R)]
  refine prob_lt_one_of_compl_pos (measure_univ : P univ = 1) hmeas ?_
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2R : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  let r : ℝ := ((2 : ℝ) ^ R) ^ ((1 : ℝ) / (k : ℝ))
  have hr1 : 1 ≤ r := (Real.one_lt_rpow h2R (one_div_pos.mpr hkpos)).le
  have hrk : r ^ k = (2 : ℝ) ^ R := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_pos_of_pos zero_lt_two R).le,
      one_div_mul_cancel hkpos.ne', Real.rpow_one]
  have hsub : Set.pi univ (fun _ : Fin k ↦ Ioi r) ⊆
      {ω : Fin k → ℝ | (∏ i : Fin k, ω i) ≤ (2 : ℝ) ^ R}ᶜ := by
    intro ω hω
    simp only [Set.mem_pi, mem_univ, mem_Ioi, forall_true_left] at hω
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact hrk ▸ pow_lt_prod_of_lt hk (zero_le_one.trans hr1) hω
  have hbox : 0 < P (Set.pi univ (fun _ : Fin k ↦ Ioi r)) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      (shiftedExpMeasure_one_Ioi_pos hμ hr1).ne')
  exact lt_of_lt_of_le hbox (measure_mono hsub)

/-- Two-link cooperative HARQ-IR outage probability is strictly positive for `1 ≤ k₁`, `1 ≤ k₂`,
`Γsd, δsdSq, Γrd, δrdSq, R > 0`, and Mellin contour abscissa `γ < 1`. -/
theorem harqIRTwoLinkOutage_pos {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Γsd δsdSq Γrd δrdSq R γ : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq)
    (hR : 0 < R) (hγ : γ < 1) :
    0 < harqIRTwoLinkOutage k₁ k₂ Γsd δsdSq Γrd δrdSq R γ := by
  have hμ₁ : 0 < 1 / (Γsd * δsdSq) := one_div_pos.mpr (mul_pos hΓsd hδsd)
  have hμ₂ : 0 < 1 / (Γrd * δrdSq) := one_div_pos.mpr (mul_pos hΓrd hδrd)
  let μFam : Fin k₁ ⊕ Fin k₂ → ℝ :=
    Sum.elim (fun _ ↦ 1 / (Γsd * δsdSq)) (fun _ ↦ 1 / (Γrd * δrdSq))
  have hμFam : ∀ idx : Fin k₁ ⊕ Fin k₂, 0 < μFam idx := fun idx ↦ by
    cases idx <;> simp only [μFam, Sum.elim_inl, Sum.elim_inr] <;> assumption
  let _ : ∀ idx : Fin k₁ ⊕ Fin k₂, IsProbabilityMeasure (shiftedExpMeasure (μFam idx) 1) :=
    fun idx ↦ isProbabilityMeasure_shiftedExpMeasure (hμFam idx) 1
  let P : Measure (Fin k₁ ⊕ Fin k₂ → ℝ) :=
    Measure.pi (fun idx : Fin k₁ ⊕ Fin k₂ ↦ shiftedExpMeasure (μFam idx) 1)
  let H₁ : Fin k₁ → (Fin k₁ ⊕ Fin k₂ → ℝ) → ℝ := fun i ω ↦ ω (Sum.inl i)
  let H₂ : Fin k₂ → (Fin k₁ ⊕ Fin k₂ → ℝ) → ℝ := fun j ω ↦ ω (Sum.inr j)
  have hLaw₁ : ∀ i : Fin k₁, HasLaw (H₁ i) (shiftedExpMeasure (1 / (Γsd * δsdSq)) 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply _).aemeasurable
      map_eq := (measurePreserving_eval _ (Sum.inl i)).map_eq }
  have hLaw₂ : ∀ j : Fin k₂, HasLaw (H₂ j) (shiftedExpMeasure (1 / (Γrd * δrdSq)) 1) P := fun j ↦
    { aemeasurable := (measurable_pi_apply _).aemeasurable
      map_eq := (measurePreserving_eval _ (Sum.inr j)).map_eq }
  have hIndep : iIndepFun (Sum.elim H₁ H₂) P := by
    have heq : Sum.elim H₁ H₂ = fun idx (ω : Fin k₁ ⊕ Fin k₂ → ℝ) ↦ ω idx := by
      ext idx ω; cases idx <;> rfl
    rw [heq]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [harqIRTwoLinkOutage_def, ← corollary4_twoProduct_cdf_eq_prob P hk₁ hk₂ hμ₁ zero_lt_one
    hμ₂ zero_lt_one hIndep hLaw₁ hLaw₂ hγ (Real.rpow_pos_of_pos zero_lt_two R), measureReal_def]
  have hkpos : (0 : ℝ) < ((k₁ + k₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2R : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  let r : ℝ := ((2 : ℝ) ^ R) ^ ((1 : ℝ) / ((k₁ + k₂ : ℕ) : ℝ))
  have hr1 : 1 < r := Real.one_lt_rpow h2R (one_div_pos.mpr hkpos)
  have hrk : r ^ (k₁ + k₂) = (2 : ℝ) ^ R := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_pos_of_pos zero_lt_two R).le,
      one_div_mul_cancel hkpos.ne', Real.rpow_one]
  have hsub : Set.pi univ (fun _ : Fin k₁ ⊕ Fin k₂ ↦ Ioo 1 r) ⊆
      {ω : Fin k₁ ⊕ Fin k₂ → ℝ |
        (∏ i : Fin k₁, H₁ i ω) * (∏ j : Fin k₂, H₂ j ω) ≤ (2 : ℝ) ^ R} := by
    intro ω hω
    simp only [Set.mem_pi, mem_univ, mem_Ioo, forall_true_left] at hω
    have hp₁ : ∏ i : Fin k₁, H₁ i ω ≤ r ^ k₁ :=
      prod_le_pow_of_le hk₁ fun i ↦ ⟨zero_le_one.trans (hω _).1.le, (hω _).2.le⟩
    have hp₂ : ∏ j : Fin k₂, H₂ j ω ≤ r ^ k₂ :=
      prod_le_pow_of_le hk₂ fun j ↦ ⟨zero_le_one.trans (hω _).1.le, (hω _).2.le⟩
    calc
      _ ≤ r ^ k₁ * r ^ k₂ := mul_le_mul hp₁ hp₂
        (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (hω _).1.le)
        (pow_nonneg (zero_le_one.trans hr1.le) k₁)
      _ = r ^ (k₁ + k₂) := (pow_add r k₁ k₂).symm
      _ = (2 : ℝ) ^ R := hrk
  have hbox : 0 < P (Set.pi univ (fun _ : Fin k₁ ⊕ Fin k₂ ↦ Ioo 1 r)) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun idx _ ↦
      (shiftedExpMeasure_one_Ioo_pos (hμFam idx) hr1).ne')
  exact ENNReal.toReal_pos (lt_of_lt_of_le hbox (measure_mono hsub)).ne' (measure_ne_top _ _)

/-- Two-link cooperative HARQ-IR outage probability is strictly less than `1` for `1 ≤ k₁`,
`1 ≤ k₂`, `Γsd, δsdSq, Γrd, δrdSq, R > 0`, and Mellin contour abscissa `γ < 1`. -/
theorem harqIRTwoLinkOutage_lt_one {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Γsd δsdSq Γrd δrdSq R γ : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq)
    (hR : 0 < R) (hγ : γ < 1) :
    harqIRTwoLinkOutage k₁ k₂ Γsd δsdSq Γrd δrdSq R γ < 1 := by
  have hμ₁ : 0 < 1 / (Γsd * δsdSq) := one_div_pos.mpr (mul_pos hΓsd hδsd)
  have hμ₂ : 0 < 1 / (Γrd * δrdSq) := one_div_pos.mpr (mul_pos hΓrd hδrd)
  let μFam : Fin k₁ ⊕ Fin k₂ → ℝ :=
    Sum.elim (fun _ ↦ 1 / (Γsd * δsdSq)) (fun _ ↦ 1 / (Γrd * δrdSq))
  have hμFam : ∀ idx : Fin k₁ ⊕ Fin k₂, 0 < μFam idx := fun idx ↦ by
    cases idx <;> simp only [μFam, Sum.elim_inl, Sum.elim_inr] <;> assumption
  let _ : ∀ idx : Fin k₁ ⊕ Fin k₂, IsProbabilityMeasure (shiftedExpMeasure (μFam idx) 1) :=
    fun idx ↦ isProbabilityMeasure_shiftedExpMeasure (hμFam idx) 1
  let P : Measure (Fin k₁ ⊕ Fin k₂ → ℝ) :=
    Measure.pi (fun idx : Fin k₁ ⊕ Fin k₂ ↦ shiftedExpMeasure (μFam idx) 1)
  let H₁ : Fin k₁ → (Fin k₁ ⊕ Fin k₂ → ℝ) → ℝ := fun i ω ↦ ω (Sum.inl i)
  let H₂ : Fin k₂ → (Fin k₁ ⊕ Fin k₂ → ℝ) → ℝ := fun j ω ↦ ω (Sum.inr j)
  have hLaw₁ : ∀ i : Fin k₁, HasLaw (H₁ i) (shiftedExpMeasure (1 / (Γsd * δsdSq)) 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply _).aemeasurable
      map_eq := (measurePreserving_eval _ (Sum.inl i)).map_eq }
  have hLaw₂ : ∀ j : Fin k₂, HasLaw (H₂ j) (shiftedExpMeasure (1 / (Γrd * δrdSq)) 1) P := fun j ↦
    { aemeasurable := (measurable_pi_apply _).aemeasurable
      map_eq := (measurePreserving_eval _ (Sum.inr j)).map_eq }
  have hIndep : iIndepFun (Sum.elim H₁ H₂) P := by
    have heq : Sum.elim H₁ H₂ = fun idx (ω : Fin k₁ ⊕ Fin k₂ → ℝ) ↦ ω idx := by
      ext idx ω; cases idx <;> rfl
    rw [heq]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmeas : MeasurableSet
      {ω : Fin k₁ ⊕ Fin k₂ → ℝ |
        (∏ i : Fin k₁, H₁ i ω) * (∏ j : Fin k₂, H₂ j ω) ≤ (2 : ℝ) ^ R} :=
    measurableSet_le ((Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply (Sum.inl i)).mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_pi_apply (Sum.inr j))) measurable_const
  rw [harqIRTwoLinkOutage_def, ← corollary4_twoProduct_cdf_eq_prob P hk₁ hk₂ hμ₁ zero_lt_one
    hμ₂ zero_lt_one hIndep hLaw₁ hLaw₂ hγ (Real.rpow_pos_of_pos zero_lt_two R)]
  refine prob_lt_one_of_compl_pos (measure_univ : P univ = 1) hmeas ?_
  have hkpos : (0 : ℝ) < ((k₁ + k₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2R : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  let r : ℝ := ((2 : ℝ) ^ R) ^ ((1 : ℝ) / ((k₁ + k₂ : ℕ) : ℝ))
  have hr1 : 1 ≤ r := (Real.one_lt_rpow h2R (one_div_pos.mpr hkpos)).le
  have hrk : r ^ (k₁ + k₂) = (2 : ℝ) ^ R := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_pos_of_pos zero_lt_two R).le,
      one_div_mul_cancel hkpos.ne', Real.rpow_one]
  have hsub : Set.pi univ (fun _ : Fin k₁ ⊕ Fin k₂ ↦ Ioi r) ⊆
      {ω : Fin k₁ ⊕ Fin k₂ → ℝ |
        (∏ i : Fin k₁, H₁ i ω) * (∏ j : Fin k₂, H₂ j ω) ≤ (2 : ℝ) ^ R}ᶜ := by
    intro ω hω
    simp only [Set.mem_pi, mem_univ, mem_Ioi, forall_true_left] at hω
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hp₁ : r ^ k₁ < ∏ i : Fin k₁, H₁ i ω :=
      pow_lt_prod_of_lt hk₁ (zero_le_one.trans hr1) fun i ↦ hω _
    have hp₂ : r ^ k₂ < ∏ j : Fin k₂, H₂ j ω :=
      pow_lt_prod_of_lt hk₂ (zero_le_one.trans hr1) fun j ↦ hω _
    calc
      (2 : ℝ) ^ R = r ^ (k₁ + k₂) := hrk.symm
      _ = r ^ k₁ * r ^ k₂ := pow_add r k₁ k₂
      _ < _ := mul_lt_mul'' hp₁ hp₂ (pow_nonneg (zero_le_one.trans hr1) k₁)
        (pow_nonneg (zero_le_one.trans hr1) k₂)
  have hbox : 0 < P (Set.pi univ (fun _ : Fin k₁ ⊕ Fin k₂ ↦ Ioi r)) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun idx _ ↦
      (shiftedExpMeasure_one_Ioi_pos (hμFam idx) hr1).ne')
  exact lt_of_lt_of_le hbox (measure_mono hsub)

/-- Spectral-radius bounds and strict positivity of effective capacity for Strategy II with
HARQ-IR over asymmetric Rayleigh fading channels. -/
theorem strategyII_harqIR_rayleigh_effectiveCapacity_pos {M N : ℕ} [NeZero M] [NeZero N]
    {Γsd δsdSq Γsr δsrSq Γrd δrdSq θ R γ : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓsr : 0 < Γsr) (hδsr : 0 < δsrSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hθ : 0 < θ) (hR : 0 < R) (hγ : γ < 1) :
    let Qsd : Fin M → ℝ := fun l ↦ harqIRSingleLinkOutage (l.val + 1) Γsd δsdSq R γ
    let Qsr : Fin M → ℝ := fun l ↦ harqIRSingleLinkOutage (l.val + 1) Γsr δsrSq R γ
    let Qsrd : Fin M → Fin N → ℝ :=
      fun l i ↦ harqIRTwoLinkOutage (l.val + 1) (i.val + 1) Γsd δsdSq Γrd δrdSq R γ
    let A := strategyIIMatrix Qsd Qsr (fun l ↦ 1 - Qsd l) (fun l ↦ 1 - Qsr l)
      Qsrd (fun l i ↦ 1 - Qsrd l i) θ R
    0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧ 0 < effectiveCapacity A θ := by
  exact corollary2_strategyII_effectiveCapacity_pos
    (fun l ↦ harqIRSingleLinkOutage_pos (by omega) hΓsd hδsd hR hγ)
    (fun l ↦ harqIRSingleLinkOutage_lt_one (by omega) hΓsd hδsd hR hγ)
    (fun l ↦ harqIRSingleLinkOutage_pos (by omega) hΓsr hδsr hR hγ)
    (fun l ↦ harqIRSingleLinkOutage_lt_one (by omega) hΓsr hδsr hR hγ)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun l i ↦ harqIRTwoLinkOutage_pos (by omega) (by omega) hΓsd hδsd hΓrd hδrd hR hγ)
    (fun l i ↦ harqIRTwoLinkOutage_lt_one (by omega) (by omega) hΓsd hδsd hΓrd hδrd hR hγ)
    (fun _ _ ↦ rfl) hθ hR

/-- Convergence of the finite-horizon effective capacity of Strategy II with HARQ-IR over
asymmetric Rayleigh fading channels as $k \to \infty$ from every initial mode $s_0$. -/
theorem strategyII_harqIR_rayleigh_tendsto {M N : ℕ} [NeZero M] [NeZero N]
    {Γsd δsdSq Γsr δsrSq Γrd δrdSq R γ : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓsr : 0 < Γsr) (hδsr : 0 < δsrSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hR : 0 < R) (hγ : γ < 1)
    {θ : ℝ} (hθ : θ ≠ 0) (s₀ : Fin (M * (N + 1))) :
    let Qsd : Fin M → ℝ := fun l ↦ harqIRSingleLinkOutage (l.val + 1) Γsd δsdSq R γ
    let Qsr : Fin M → ℝ := fun l ↦ harqIRSingleLinkOutage (l.val + 1) Γsr δsrSq R γ
    let Qsrd : Fin M → Fin N → ℝ :=
      fun l i ↦ harqIRTwoLinkOutage (l.val + 1) (i.val + 1) Γsd δsdSq Γrd δrdSq R γ
    Tendsto
      (fun k : ℕ ↦
        finiteEffectiveCapacity 1
          (strategyIITransitionProb Qsd Qsr (fun l ↦ 1 - Qsd l) (fun l ↦ 1 - Qsr l)
            Qsrd (fun l i ↦ 1 - Qsrd l i)) θ R k s₀)
      atTop
      (𝓝 (effectiveCapacity
        (strategyIIMatrix Qsd Qsr (fun l ↦ 1 - Qsd l) (fun l ↦ 1 - Qsr l)
          Qsrd (fun l i ↦ 1 - Qsrd l i) θ R) θ)) := by
  exact corollary2_strategyII_tendsto
    (fun l ↦ harqIRSingleLinkOutage_pos (by omega) hΓsd hδsd hR hγ)
    (fun l ↦ harqIRSingleLinkOutage_lt_one (by omega) hΓsd hδsd hR hγ)
    (fun l ↦ harqIRSingleLinkOutage_pos (by omega) hΓsr hδsr hR hγ)
    (fun l ↦ harqIRSingleLinkOutage_lt_one (by omega) hΓsr hδsr hR hγ)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun l i ↦ harqIRTwoLinkOutage_pos (by omega) (by omega) hΓsd hδsd hΓrd hδrd hR hγ)
    (fun l i ↦ harqIRTwoLinkOutage_lt_one (by omega) (by omega) hΓsd hδsd hΓrd hδrd hR hγ)
    (fun _ _ ↦ rfl) hθ R s₀

end Papers.arxiv_2304_13503

end
