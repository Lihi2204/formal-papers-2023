module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Teng, Wannian An, Chen Dong, Xiaoqi
   Qin, Xiaodong Xu, "Performance Analysis of MDMA-Based Cooperative MRC Networks with Relays in
   Dissimilar Rayleigh Fading Channels", arXiv:2311.15593 (v1),
   https://arxiv.org/abs/2311.15593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2311_15593.SystemModel
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Distributions.Hypoexponential.Cdf
public import TauCeti.Probability.Distributions.Hypoexponential.Transforms

import TauCeti.Probability.Distributions.Hypoexponential.PartialFractions

/-!
# Cascaded Relay Link Distribution, MGF, and Hypoexponential Mixture CDF

Formalizes the cascaded relay link random variable `y_{S1,i}`, its atomic-exponential mixture law,
single-path and product moment generating functions `M_i(s)` and `M_{sum}(s)`, partial-fraction
weights `θ_{x,y}`, and closed-form subset-hypoexponential mixture cumulative distribution function
`F_{sum}(γ)` from Section III of Teng, An, Dong, Qin, and Xu, *Performance Analysis of MDMA-Based
Cooperative MRC Networks with Relays in Dissimilar Rayleigh Fading Channels* (`arXiv:2311.15593v1`).

## Main declarations

- `Papers.arxiv_2311_15593.cascadedSnr` and
  `Papers.arxiv_2311_15593.sum_cascadedSnr_eq_sum_decodingSet`: Cascaded link SNR
  `1_{Γ_th ≤ γ_{SR_i}} * γ_{R_i D}` and its equality with `∑_{R_i ∈ C} γ_{R_i D}`.
- `Papers.arxiv_2311_15593.hasLaw_cascadedSnr_atomMixture`: Mixed atomic-exponential law
  `atomMixture (expMeasure μ) 0 A` of a single cascaded relay link.
- `Papers.arxiv_2311_15593.singleLinkMGF`, `Papers.arxiv_2311_15593.productLinkMGF`,
  `Papers.arxiv_2311_15593.mgf_cascadedSnr_eq_singleLinkMGF`, and
  `Papers.arxiv_2311_15593.mgf_sum_cascadedSnr_eq_productLinkMGF`: Single-path and product MGFs.
- `Papers.arxiv_2311_15593.rateRatioFactor`,
  `Papers.arxiv_2311_15593.productLinkMGF_eq_sum_hypoexponentialMGF`, and
  `Papers.arxiv_2311_15593.prod_rate_div_add_eq_sum_rateRatioFactor`: Partial-fraction expansion
  of the product MGF into subset hypoexponential transforms.
- `Papers.arxiv_2311_15593.cascadedSumCDF`,
  `Papers.arxiv_2311_15593.cascadedSumCDF_eq_sum_hypoexponential`, and
  `Papers.arxiv_2311_15593.measureReal_nonempty_sum_cascadedSnr_le_eq`: Closed-form
  subset-hypoexponential mixture CDF `F_{sum}(γ)` and its probabilistic identity
  `ℙ({C ≠ ∅} ∩ {∑ y_{S1,i} ≤ γ}) = F_{sum}(γ)`.

## Source correspondence

- `conference_101719.tex`: Section III (Eqs. 14–21).

## Formalization notes

In Eq. (20) (lines 207–208), the second summation binds `r` over `j+1..m` while the summand writes
`θ_{j,k}`, `θ_{k,j}`, and `d_{RkD}` for `θ_{j,r}`, `θ_{r,j}`, and `d_{RrD}`. See
`README.md#formalization-notes` for convolution-indexing and state transition matrix notes.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators unitInterval Finset

namespace Papers.arxiv_2311_15593

public section

noncomputable section

/-- Cascaded link random variable `1_{Γ_th ≤ γ_{SR}(ω)} * γ_{RD}(ω)` combining source-to-relay
decoding success and relay-to-destination fading SNR. -/
def cascadedSnr {Ω : Type*} (γSR γRD : Ω → ℝ) (Γth : ℝ) (ω : Ω) : ℝ :=
  if Γth ≤ γSR ω then γRD ω else 0

lemma cascadedSnr_apply {Ω : Type*} (γSR γRD : Ω → ℝ) (Γth : ℝ) (ω : Ω) :
    cascadedSnr γSR γRD Γth ω = if Γth ≤ γSR ω then γRD ω else 0 := (rfl)

lemma cascadedSnr_nonneg {Ω : Type*} {γSR γRD : Ω → ℝ} {Γth : ℝ} {ω : Ω}
    (hRD : 0 ≤ γRD ω) : 0 ≤ cascadedSnr γSR γRD Γth ω := by
  rw [cascadedSnr_apply]
  split_ifs <;> linarith

/-- Sum of cascaded link SNRs equals the active relay MRC sum over the random decoding set. -/
theorem sum_cascadedSnr_eq_sum_decodingSet {Ω : Type*} {m : ℕ}
    (γSR γRD : Fin m → Ω → ℝ) (Γth : ℝ) (ω : Ω) :
    ∑ i : Fin m, cascadedSnr (γSR i) (γRD i) Γth ω =
      ∑ i ∈ decodingSet γSR Γth ω, γRD i ω := by
  classical
  have hfilter : (∑ i ∈ decodingSet γSR Γth ω, γRD i ω) =
      ∑ i : Fin m, if i ∈ decodingSet γSR Γth ω then γRD i ω else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hfilter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cascadedSnr_apply]
  by_cases hi : Γth ≤ γSR i ω
  · have hmem : i ∈ decodingSet γSR Γth ω := (mem_decodingSet_iff).mpr hi
    simp [hi, hmem]
  · have hmem : i ∉ decodingSet γSR Γth ω := fun h ↦ hi ((mem_decodingSet_iff).mp h)
    simp [hi, hmem]

/-- Helper lemma: for `X ~ Exp(r)` (`0 < r`) and `0 ≤ x`,
`μ.real {ω | X ω < x} = 1 - exp (-r * x)`. -/
private lemma measureReal_lt_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hlaw : HasLaw X (expMeasure r) μ) :
    μ.real {ω | X ω < x} = 1 - Real.exp (-(r * x)) := by
  have _ : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 : μ.real {ω | X ω < x} = (expMeasure r).real (Set.Iio x) :=
    hlaw.measureReal_eq measurableSet_Iio
  rw [h1, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hx]

/-- Probability distribution of a single cascaded relay link: under independent
`γ_{SR} ~ Exp(r_{SR})` and `γ_{RD} ~ Exp(μ)` with `0 ≤ Γ_th`, `cascadedSnr γSR γRD Γth` has the
atom-exponential mixture law `atomMixture (expMeasure μ) 0 w` with atom weight
`w = 1 - exp (-r_{SR} * Γ_th)` at zero. -/
theorem hasLaw_cascadedSnr_atomMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γSR γRD : Ω → ℝ} {rSR μ Γth : ℝ}
    (hrSR : 0 < rSR) (hμ : 0 < μ) (hΓ : 0 ≤ Γth)
    (hindep : IndepFun γSR γRD P)
    (hlawSR : HasLaw γSR (expMeasure rSR) P)
    (hlawRD : HasLaw γRD (expMeasure μ) P) :
    HasLaw (cascadedSnr γSR γRD Γth)
      ((expMeasure μ).atomMixture 0
        ⟨1 - Real.exp (-(rSR * Γth)),
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrSR.le hΓ))),
          sub_le_self 1 (Real.exp_pos _).le⟩) P := by
  let w : unitInterval :=
    ⟨1 - Real.exp (-(rSR * Γth)),
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrSR.le hΓ))),
      sub_le_self 1 (Real.exp_pos _).le⟩
  let gSR := hlawSR.aemeasurable.mk γSR
  let gRD := hlawRD.aemeasurable.mk γRD
  have hgSR_meas : Measurable gSR := hlawSR.aemeasurable.measurable_mk
  have hgRD_meas : Measurable gRD := hlawRD.aemeasurable.measurable_mk
  have hgSR_ae : γSR =ᵐ[P] gSR := hlawSR.aemeasurable.ae_eq_mk
  have hgRD_ae : γRD =ᵐ[P] gRD := hlawRD.aemeasurable.ae_eq_mk
  have hg_indep : IndepFun gSR gRD P := hindep.congr hgSR_ae hgRD_ae
  have hgSR_law : HasLaw gSR (expMeasure rSR) P := hlawSR.congr hgSR_ae.symm
  have hgRD_law : HasLaw gRD (expMeasure μ) P := hlawRD.congr hgRD_ae.symm
  have hY_meas : Measurable (cascadedSnr gSR gRD Γth) :=
    Measurable.ite (measurableSet_le measurable_const hgSR_meas) hgRD_meas measurable_const
  have hY_ae : cascadedSnr γSR γRD Γth =ᵐ[P] cascadedSnr gSR gRD Γth := by
    filter_upwards [hgSR_ae, hgRD_ae] with ω h1 h2
    simp only [cascadedSnr_apply, h1, h2]
  have _ : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have h_pos_RD : ∀ᵐ ω ∂P, 0 < gRD ω :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hgRD_law
  have h_cdf_eq : cdf (P.map (cascadedSnr gSR gRD Γth)) = cdf ((expMeasure μ).atomMixture 0 w) := by
    ext x
    rw [Measure.cdf_map P _ hY_meas.aemeasurable, Measure.cdf_atomMixture]
    by_cases hx : 0 ≤ x
    · have h_compl_lt : P.real {ω | gSR ω < Γth} = (w : ℝ) :=
        measureReal_lt_exp hrSR hΓ hgSR_law
      have h_ge_eq : P.real {ω | Γth ≤ gSR ω} = 1 - (w : ℝ) := by
        have h_eq : {ω | Γth ≤ gSR ω} = {ω | gSR ω < Γth}ᶜ := by
          ext ω
          simp
        rw [h_eq, measureReal_compl (measurableSet_lt hgSR_meas measurable_const), probReal_univ,
          h_compl_lt]
      have h_RD_le : P.real {ω | gRD ω ≤ x} = cdf (expMeasure μ) x := by
        rw [hgRD_law.measureReal_eq measurableSet_Iic]
        change (expMeasure μ).real (Set.Iic x) = cdf (expMeasure μ) x
        rw [← cdf_eq_real]
      have h_split :
          cascadedSnr gSR gRD Γth ⁻¹' Set.Iic x =
            {ω | gSR ω < Γth} ∪ ({ω | Γth ≤ gSR ω} ∩ {ω | gRD ω ≤ x}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred_eq, cascadedSnr_apply]
        by_cases hω : Γth ≤ gSR ω
        · simp [hω]
        · have hlt : gSR ω < Γth := not_le.mp hω
          simp [hω, hlt, hx]
      have h_disj : Disjoint {ω | gSR ω < Γth} ({ω | Γth ≤ gSR ω} ∩ {ω | gRD ω ≤ x}) := by
        refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
        have hlt : gSR ω < Γth := h1
        have hge : Γth ≤ gSR ω := h2.1
        exact not_le_of_gt hlt hge
      have h_inter_meas : P.real ({ω | Γth ≤ gSR ω} ∩ {ω | gRD ω ≤ x}) =
          P.real {ω | Γth ≤ gSR ω} * P.real {ω | gRD ω ≤ x} := by
        have h_s1 : MeasurableSet[(borel ℝ).comap gSR] {ω | Γth ≤ gSR ω} :=
          ⟨Set.Ici Γth, measurableSet_Ici, rfl⟩
        have h_s2 : MeasurableSet[(borel ℝ).comap gRD] {ω | gRD ω ≤ x} :=
          ⟨Set.Iic x, measurableSet_Iic, rfl⟩
        have h_m := hg_indep.meas_inter h_s1 h_s2
        simp only [measureReal_def, h_m, ENNReal.toReal_mul]
      rw [h_split, measureReal_union h_disj
        ((measurableSet_le measurable_const hgSR_meas).inter
          (measurableSet_le hgRD_meas measurable_const)),
        h_inter_meas, h_compl_lt, h_ge_eq, h_RD_le, ite_eq_left hx, mul_one]
    · have hx_lt : x < 0 := not_le.mp hx
      have h_sub_null : P (cascadedSnr gSR gRD Γth ⁻¹' Set.Iic x) = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp h_pos_RD)
        simp only [Set.mem_preimage, Set.mem_Iic, cascadedSnr_apply] at hω
        simp only [Set.mem_ofPred_eq, not_lt]
        by_cases hΓω : Γth ≤ gSR ω
        · simp only [hΓω, ↓reduceIte] at hω
          linarith
        · simp only [hΓω, ↓reduceIte] at hω
          linarith
      have h_ae_zero : P.real (cascadedSnr gSR gRD Γth ⁻¹' Set.Iic x) = 0 := by
        simp [measureReal_def, h_sub_null]
      have h_exp_lt : cdf (expMeasure μ) x = 0 := by
        rw [cdf_expMeasure_eq hμ, ite_eq_right hx]
      rw [h_ae_zero, ite_eq_right hx, h_exp_lt, mul_zero, mul_zero, add_zero]
  have _ : IsProbabilityMeasure (P.map (cascadedSnr gSR gRD Γth)) :=
    ⟨by rw [Measure.map_apply hY_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (HasLaw.mk hY_meas.aemeasurable (Measure.eq_of_cdf _ _ h_cdf_eq)).congr hY_ae

/-- Moment generating function `A + (1 - A) * (μ / (s + μ))` of a single cascaded link SNR
evaluated at `-s`. -/
def singleLinkMGF (A μ s : ℝ) : ℝ :=
  A + (1 - A) * (μ / (s + μ))

lemma singleLinkMGF_def (A μ s : ℝ) :
    singleLinkMGF A μ s = A + (1 - A) * (μ / (s + μ)) := (rfl)

/-- Product MGF `∏_{i=1}^m M_i(s)` of `m` mutually independent cascaded link SNRs. -/
def productLinkMGF {m : ℕ} (A μ : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∏ i : Fin m, singleLinkMGF (A i) (μ i) s

lemma productLinkMGF_def {m : ℕ} (A μ : Fin m → ℝ) (s : ℝ) :
    productLinkMGF A μ s = ∏ i : Fin m, singleLinkMGF (A i) (μ i) s := (rfl)

/-- MGF identity for a single cascaded relay link: if `γ_{SR} ~ Exp(r_{SR})` and
`γ_{RD} ~ Exp(μ)` are independent and `-μ < s`, `0 ≤ Γ_th`, then
`𝔼[exp (-s * cascadedSnr γSR γRD Γth)] = singleLinkMGF (1 - exp (-r_{SR} * Γ_th)) μ s`. -/
theorem mgf_cascadedSnr_eq_singleLinkMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γSR γRD : Ω → ℝ} {rSR μ Γth s : ℝ}
    (hrSR : 0 < rSR) (hμ : 0 < μ) (hΓ : 0 ≤ Γth) (hs : -μ < s)
    (hindep : IndepFun γSR γRD P)
    (hlawSR : HasLaw γSR (expMeasure rSR) P)
    (hlawRD : HasLaw γRD (expMeasure μ) P) :
    mgf (cascadedSnr γSR γRD Γth) P (-s) =
      singleLinkMGF (1 - Real.exp (-(rSR * Γth))) μ s := by
  let w : unitInterval :=
    ⟨1 - Real.exp (-(rSR * Γth)),
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrSR.le hΓ))),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hlaw_mix := hasLaw_cascadedSnr_atomMixture hrSR hμ hΓ hindep hlawSR hlawRD
  have h_int_exp : (-s) ∈ integrableExpSet id ((expMeasure μ).atomMixture 0 w) := by
    rw [Measure.integrableExpSet_id_atomMixture]
    split_ifs
    · exact Set.mem_univ _
    · rw [TauCeti.Probability.integrableExpSet_id_expMeasure hμ]
      exact Set.mem_Iio.mpr (by linarith)
  rw [← mgf_id_map hlaw_mix.aemeasurable, hlaw_mix.map_eq,
    Measure.mgf_id_atomMixture _ _ _ _ h_int_exp,
    TauCeti.Probability.mgf_id_expMeasure hμ (by linarith)]
  have hw_val : (w : ℝ) = 1 - Real.exp (-(rSR * Γth)) := (rfl)
  rw [hw_val, singleLinkMGF_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring_nf

/-- Product MGF identity for `m` mutually independent cascaded relay links. -/
theorem mgf_sum_cascadedSnr_eq_productLinkMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {γSR γRD : Fin m → Ω → ℝ} {rSR μ : Fin m → ℝ}
    {Γth s : ℝ} (hrSR : ∀ i, 0 < rSR i) (hμ : ∀ i, 0 < μ i) (hΓ : 0 ≤ Γth)
    (hs : ∀ i, -μ i < s)
    (hindep_all : iIndepFun (fun i ↦ cascadedSnr (γSR i) (γRD i) Γth) P)
    (hindep_pair : ∀ i, IndepFun (γSR i) (γRD i) P)
    (hlawSR : ∀ i, HasLaw (γSR i) (expMeasure (rSR i)) P)
    (hlawRD : ∀ i, HasLaw (γRD i) (expMeasure (μ i)) P) :
    mgf (fun ω ↦ ∑ i : Fin m, cascadedSnr (γSR i) (γRD i) Γth ω) P (-s) =
      productLinkMGF (fun i ↦ 1 - Real.exp (-(rSR i * Γth))) μ s := by
  let g : Fin m → Ω → ℝ := fun i ↦
    cascadedSnr ((hlawSR i).aemeasurable.mk (γSR i)) ((hlawRD i).aemeasurable.mk (γRD i)) Γth
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    Measurable.ite (measurableSet_le measurable_const (hlawSR i).aemeasurable.measurable_mk)
      (hlawRD i).aemeasurable.measurable_mk measurable_const
  have hg_ae : ∀ i, cascadedSnr (γSR i) (γRD i) Γth =ᵐ[P] g i := by
    intro i
    filter_upwards [(hlawSR i).aemeasurable.ae_eq_mk,
      (hlawRD i).aemeasurable.ae_eq_mk] with ω h1 h2
    simp only [g, cascadedSnr_apply, h1, h2]
  have hsum_ae : (fun ω ↦ ∑ i : Fin m, cascadedSnr (γSR i) (γRD i) Γth ω) =ᵐ[P]
      (fun ω ↦ ∑ i : Fin m, g i ω) := by
    have h_all := ae_all_iff.mpr hg_ae
    filter_upwards [h_all] with ω hω
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  have hg_indep : iIndepFun g P := hindep_all.congr hg_ae
  have hsum_eq : (fun ω ↦ ∑ i : Fin m, g i ω) = ∑ i ∈ Finset.univ, g i := by
    ext ω
    simp
  rw [mgf_congr hsum_ae, hsum_eq, hg_indep.mgf_sum hg_meas Finset.univ, productLinkMGF_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mgf_congr (hg_ae i)]
  exact mgf_cascadedSnr_eq_singleLinkMGF (hrSR i) (hμ i) hΓ (hs i) (hindep_pair i)
    (hlawSR i) (hlawRD i)

/-- Partial-fraction rate ratio `μ y / (μ y - μ x)` for dissimilar relay links. -/
def rateRatioFactor {m : ℕ} (μ : Fin m → ℝ) (x y : Fin m) : ℝ :=
  μ y / (μ y - μ x)

lemma rateRatioFactor_def {m : ℕ} (μ : Fin m → ℝ) (x y : Fin m) :
    rateRatioFactor μ x y = μ y / (μ y - μ x) := (rfl)

/-- Equivalence of `rateRatioFactor` in terms of relay-to-destination distances and path-loss
exponent `α`. -/
theorem rateRatioFactor_eq_dist_ratio {m : ℕ} (P : CooperativeRelayNetwork m) (x y : Fin m) :
    rateRatioFactor P.rateRD x y =
      P.dRD y ^ P.alpha / (P.dRD y ^ P.alpha - P.dRD x ^ P.alpha) := by
  rw [rateRatioFactor_def, CooperativeRelayNetwork.rateRD_def, CooperativeRelayNetwork.rateRD_def,
    ← sub_div, div_div_div_cancel_right₀ P.snr_pos.ne']

/-- Subset expansion of `productLinkMGF A μ s` separating the empty decoding set from nonempty
relay decoding sets. -/
theorem productLinkMGF_eq_sum_subset {m : ℕ} (A μ : Fin m → ℝ) (s : ℝ) :
    productLinkMGF A μ s = (∏ k : Fin m, A k) +
      ∑ S ∈ Finset.univ.powerset.erase ∅,
        (∏ j ∈ S, (1 - A j)) * (∏ k ∈ Finset.univ \ S, A k) *
          ∏ j ∈ S, (μ j / (s + μ j)) := by
  classical
  rw [productLinkMGF_def]
  simp_rw [singleLinkMGF_def, add_comm (A _), Finset.prod_add]
  have h_empty : ∅ ∈ (Finset.univ : Finset (Fin m)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ h_empty]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, mul_right_comm]

/-- Partial-fraction decomposition of a nonempty distinct-rate product `∏ j ∈ S, μ j / (s + μ j)`
using `rateRatioFactor`. -/
theorem prod_rate_div_add_eq_sum_rateRatioFactor {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty)
    {μ : Fin m → ℝ} (hμ_pos : ∀ i, 0 < μ i) (hμ_inj : Function.Injective μ) {s : ℝ}
    (hs : ∀ j ∈ S, s + μ j ≠ 0) :
    ∏ j ∈ S, (μ j / (s + μ j)) =
      ∑ j ∈ S, (∏ r ∈ S.erase j, rateRatioFactor μ j r) * (μ j / (s + μ j)) := by
  classical
  have _ : Nonempty S := hS.coe_sort
  let rS : S → ℝ := fun x ↦ μ x.1
  have hrS_inj : Function.Injective rS := fun x y hxy ↦ Subtype.ext (hμ_inj hxy)
  have h_pf := TauCeti.Probability.prod_div_add_eq_sum_hypoexponentialCoeff (K := ℝ) rS
    (z := s) fun x ↦ by simpa [rS] using hs x.1 x.2
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_pf
  have h_lhs : ∏ j ∈ S, (μ j / (s + μ j)) = ∏ x : S, rS x / (s + rS x) := by
    rw [← Finset.prod_coe_sort S fun j ↦ μ j / (s + μ j)]
  rw [h_lhs, h_pf, Finset.sum_image (fun x _ y _ h ↦ hrS_inj h)]
  rw [← Finset.sum_coe_sort S fun j ↦ (∏ r ∈ S.erase j, rateRatioFactor μ j r) * (μ j / (s + μ j))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hr_ne : rS x ≠ 0 := (hμ_pos x.1).ne'
  have h_term := TauCeti.Probability.sum_hypoexponentialCoeff_div_pow_mul_of_injective hrS_inj hr_ne
    fun _ ↦ rS x / (s + rS x)
  have h_filter : ({j : S | rS j = rS x} : Finset S) = {x} := by
    ext j
    simp [hrS_inj.eq_iff]
  have h_card : #{j : S | rS j = rS x} = 1 := by
    rw [h_filter]
    simp
  have h_lhs_simp :
      (∑ k ∈ Finset.Icc 1 #{j : S | rS j = rS x},
        TauCeti.Probability.hypoexponentialCoeff rS (rS x) k / (s + rS x) ^ k) =
      ∑ k ∈ Finset.Icc 1 #{j : S | rS j = rS x},
        TauCeti.Probability.hypoexponentialCoeff rS (rS x) k / rS x ^ k * (rS x / (s + rS x)) := by
    rw [h_card, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
    field_simp [hr_ne, hs x.1 x.2]
  rw [h_lhs_simp, h_term]
  congr 1
  refine Finset.prod_bij (fun (y : S) _ ↦ y.1)
    (fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), y.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun r hr ↦ ⟨⟨r, Finset.mem_of_mem_erase hr⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hr).1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩)
    (fun y _ ↦ by simp [rS, rateRatioFactor_def])

/-- Decomposition of `productLinkMGF` as the empty-decoding-set atom plus the weighted sum of
hypoexponential MGFs over nonempty decoding sets. -/
theorem productLinkMGF_eq_sum_hypoexponentialMGF {m : ℕ} (A μ : Fin m → ℝ)
    (hμ_pos : ∀ i, 0 < μ i) {s : ℝ} (hs : ∀ i, -μ i < s) :
    productLinkMGF A μ s = (∏ k : Fin m, A k) +
      ∑ S ∈ Finset.univ.powerset.erase ∅,
        (∏ j ∈ S, (1 - A j)) * (∏ k ∈ Finset.univ \ S, A k) *
          mgf id (TauCeti.Probability.hypoexponentialMeasure (fun x : S ↦ μ x.1)) (-s) := by
  rw [productLinkMGF_eq_sum_subset]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  rw [TauCeti.Probability.mgf_id_hypoexponentialMeasure (fun x : S ↦ hμ_pos x.1)
    (fun x : S ↦ by linarith [hs x.1])]
  rw [← Finset.prod_coe_sort S fun j ↦ μ j / (s + μ j)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  ring_nf

/-- Closed-form subset-hypoexponential mixture CDF `F_{sum}(γ)` of the active relay MRC sum on
nonempty decoding sets. -/
def cascadedSumCDF {m : ℕ} (A μ : Fin m → ℝ) (γ : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ Finset.univ.powerset.erase ∅,
    (∏ j ∈ S, (1 - A j)) * (∏ k ∈ Finset.univ \ S, A k) *
      ∑ j ∈ S, (∏ r ∈ S.erase j, rateRatioFactor μ j r) * (1 - Real.exp (-(μ j * γ)))

lemma cascadedSumCDF_def {m : ℕ} (A μ : Fin m → ℝ) (γ : ℝ) :
    cascadedSumCDF A μ γ = by
      classical
      exact ∑ S ∈ Finset.univ.powerset.erase ∅,
        (∏ j ∈ S, (1 - A j)) * (∏ k ∈ Finset.univ \ S, A k) *
          ∑ j ∈ S, (∏ r ∈ S.erase j, rateRatioFactor μ j r) * (1 - Real.exp (-(μ j * γ))) :=
  (rfl)

/-- Quotient identity for subset weights when all `A_k ≠ 0`. -/
lemma subset_weight_eq_div {m : ℕ} (A : Fin m → ℝ) (S : Finset (Fin m))
    (hA : ∀ k, A k ≠ 0) :
    (∏ j ∈ S, (1 - A j)) * (∏ k ∈ Finset.univ \ S, A k) =
      ((∏ j ∈ S, (1 - A j)) * ∏ k : Fin m, A k) / ∏ j ∈ S, A j := by
  have h_prod : (∏ k ∈ Finset.univ \ S, A k) * (∏ j ∈ S, A j) = ∏ k : Fin m, A k :=
    Finset.prod_sdiff (Finset.subset_univ S)
  have h_ne : (∏ j ∈ S, A j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA j
  rw [← h_prod, ← mul_assoc, mul_div_cancel_right₀ _ h_ne]

/-- `cascadedSumCDF A μ 0 = 0`. -/
@[simp]
theorem cascadedSumCDF_zero {m : ℕ} (A μ : Fin m → ℝ) :
    cascadedSumCDF A μ 0 = 0 := by
  classical
  simp [cascadedSumCDF_def]

/-- Equivalence of `cascadedSumCDF` with the probability-weighted sum of hypoexponential CDFs over
all nonempty relay decoding sets `S ⊆ Fin m` for pairwise distinct positive relay rates. -/
theorem cascadedSumCDF_eq_sum_hypoexponential {m : ℕ} (A μ : Fin m → ℝ)
    (hμ_pos : ∀ i, 0 < μ i) (hμ_inj : Function.Injective μ) {γ : ℝ} (hγ : 0 ≤ γ) :
    cascadedSumCDF A μ γ = by
      classical
      exact ∑ S ∈ Finset.univ.powerset.erase ∅,
        (∏ j ∈ S, (1 - A j)) * (∏ k ∈ Finset.univ \ S, A k) *
          cdf (TauCeti.Probability.hypoexponentialMeasure (fun x : S ↦ μ x.1)) γ := by
  classical
  rw [cascadedSumCDF_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have _ : Nonempty S := hS_ne.coe_sort
  congr 1
  let rS : S → ℝ := fun x ↦ μ x.1
  have hrS_pos : ∀ x : S, 0 < rS x := fun x ↦ hμ_pos x.1
  have hrS_inj : Function.Injective rS := fun x y hxy ↦ Subtype.ext (hμ_inj hxy)
  have h_cdf_zero := TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hrS_pos hrS_inj
    (le_refl (0 : ℝ))
  rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos hrS_pos (le_refl (0 : ℝ))]
    at h_cdf_zero
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h_cdf_zero
  have h_sum_one : ∑ x : S, ∏ y ∈ Finset.univ.erase x, rS y / (rS y - rS x) = 1 := by
    linarith
  have h_reidx :
      (∑ j ∈ S, (∏ r ∈ S.erase j, rateRatioFactor μ j r) * (1 - Real.exp (-(μ j * γ)))) =
        ∑ x : S, (∏ y ∈ Finset.univ.erase x, rS y / (rS y - rS x)) *
          (1 - Real.exp (-(rS x * γ))) := by
    refine (Finset.sum_coe_sort S fun j ↦
      (∏ r ∈ S.erase j, rateRatioFactor μ j r) * (1 - Real.exp (-(μ j * γ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    refine Finset.prod_bij (fun r hr ↦ (⟨r, Finset.mem_of_mem_erase hr⟩ : S))
      (fun r hr ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hr).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun (y : S) hy ↦ ⟨y.1, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), y.2⟩, Subtype.ext rfl⟩)
      (fun r _ ↦ by simp [rS, rateRatioFactor_def])
  rw [h_reidx, TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hrS_pos hrS_inj hγ]
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, h_sum_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Nonnegativity of `cascadedSumCDF` for weights `A i ∈ [0, 1]` and pairwise distinct positive
relay rates. -/
lemma cascadedSumCDF_nonneg {m : ℕ} {A μ : Fin m → ℝ} (hA : ∀ i, A i ∈ Set.Icc (0 : ℝ) 1)
    (hμ_pos : ∀ i, 0 < μ i) (hμ_inj : Function.Injective μ) (γ : ℝ) (hγ : 0 ≤ γ) :
    0 ≤ cascadedSumCDF A μ γ := by
  rw [cascadedSumCDF_eq_sum_hypoexponential A μ hμ_pos hμ_inj hγ]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  refine mul_nonneg (mul_nonneg ?_ ?_) (cdf_nonneg _ γ)
  · exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hA j).2
  · exact Finset.prod_nonneg fun k _ ↦ (hA k).1

/-- Monotonicity of `cascadedSumCDF` on `[0, ∞)` for weights `A i ∈ [0, 1]` and pairwise
distinct positive relay rates. -/
lemma cascadedSumCDF_mono {m : ℕ} {A μ : Fin m → ℝ} (hA : ∀ i, A i ∈ Set.Icc (0 : ℝ) 1)
    (hμ_pos : ∀ i, 0 < μ i) (hμ_inj : Function.Injective μ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (h₁₂ : γ₁ ≤ γ₂) :
    cascadedSumCDF A μ γ₁ ≤ cascadedSumCDF A μ γ₂ := by
  rw [cascadedSumCDF_eq_sum_hypoexponential A μ hμ_pos hμ_inj hγ₁,
    cascadedSumCDF_eq_sum_hypoexponential A μ hμ_pos hμ_inj (hγ₁.trans h₁₂)]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (monotone_cdf _ h₁₂) ?_
  exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hA j).2)
    (Finset.prod_nonneg fun k _ ↦ (hA k).1)

/-- Continuity of `cascadedSumCDF A μ` on `ℝ`. -/
lemma continuous_cascadedSumCDF {m : ℕ} (A μ : Fin m → ℝ) :
    Continuous (cascadedSumCDF A μ) := by
  classical
  have hfun : cascadedSumCDF A μ = fun γ ↦ ∑ S ∈ Finset.univ.powerset.erase ∅,
      (∏ j ∈ S, (1 - A j)) * (∏ k ∈ Finset.univ \ S, A k) *
        ∑ j ∈ S, (∏ r ∈ S.erase j, rateRatioFactor μ j r) * (1 - Real.exp (-(μ j * γ))) := by
    ext γ
    exact cascadedSumCDF_def A μ γ
  rw [hfun]
  fun_prop

/-- Probabilistic identity for the closed-form mixture CDF `F_{sum}(γ)`: under mutually independent
source-to-relay SNRs `γ_{SR,i} ~ Exp(r_{SR,i})`, mutually independent relay-to-destination SNRs
`γ_{RD,i} ~ Exp(μ_i)` with distinct positive rates `μ`, and independence between `γ_{SR}` and
`γ_{RD}`, `ℙ({C ≠ ∅} ∩ {∑ y_{S1,i} ≤ γ}) = F_{sum}(γ)` for all `γ ≥ 0`. -/
theorem measureReal_nonempty_sum_cascadedSnr_le_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {γSR γRD : Fin m → Ω → ℝ}
    {rSR μ : Fin m → ℝ} {Γth γ : ℝ} (hrSR : ∀ i, 0 < rSR i) (hμ_pos : ∀ i, 0 < μ i)
    (hμ_inj : Function.Injective μ) (hΓ : 0 ≤ Γth) (hγ : 0 ≤ γ)
    (hindep_pair : IndepFun (fun ω i ↦ γSR i ω) (fun ω i ↦ γRD i ω) P)
    (hindep_SR : iIndepFun γSR P) (hindep_RD : iIndepFun γRD P)
    (hlawSR : ∀ i, HasLaw (γSR i) (expMeasure (rSR i)) P)
    (hlawRD : ∀ i, HasLaw (γRD i) (expMeasure (μ i)) P) :
    P.real ({ω | decodingSet γSR Γth ω ≠ ∅} ∩
        {ω | ∑ i : Fin m, cascadedSnr (γSR i) (γRD i) Γth ω ≤ γ}) =
      cascadedSumCDF (fun i ↦ 1 - Real.exp (-(rSR i * Γth))) μ γ := by
  classical
  let gSR : Fin m → Ω → ℝ := fun i ↦ (hlawSR i).aemeasurable.mk (γSR i)
  let gRD : Fin m → Ω → ℝ := fun i ↦ (hlawRD i).aemeasurable.mk (γRD i)
  have hgSR_meas : ∀ i, Measurable (gSR i) := fun i ↦ (hlawSR i).aemeasurable.measurable_mk
  have hgRD_meas : ∀ i, Measurable (gRD i) := fun i ↦ (hlawRD i).aemeasurable.measurable_mk
  have hgSR_ae : ∀ i, γSR i =ᵐ[P] gSR i := fun i ↦ (hlawSR i).aemeasurable.ae_eq_mk
  have hgRD_ae : ∀ i, γRD i =ᵐ[P] gRD i := fun i ↦ (hlawRD i).aemeasurable.ae_eq_mk
  have hg_indep_pair : IndepFun (fun ω i ↦ gSR i ω) (fun ω i ↦ gRD i ω) P := by
    refine hindep_pair.congr ?_ ?_
    · filter_upwards [ae_all_iff.mpr hgSR_ae] with ω hω
      ext i
      exact hω i
    · filter_upwards [ae_all_iff.mpr hgRD_ae] with ω hω
      ext i
      exact hω i
  have hgSR_indep : iIndepFun gSR P := hindep_SR.congr hgSR_ae
  have hgRD_indep : iIndepFun gRD P := hindep_RD.congr hgRD_ae
  have hgSR_law : ∀ i, HasLaw (gSR i) (expMeasure (rSR i)) P :=
    fun i ↦ (hlawSR i).congr (hgSR_ae i).symm
  have hgRD_law : ∀ i, HasLaw (gRD i) (expMeasure (μ i)) P :=
    fun i ↦ (hlawRD i).congr (hgRD_ae i).symm
  have h_ae_ev :
      ({ω | decodingSet γSR Γth ω ≠ ∅} ∩
          {ω | ∑ i : Fin m, cascadedSnr (γSR i) (γRD i) Γth ω ≤ γ}) =ᵐ[P]
        ({ω | decodingSet gSR Γth ω ≠ ∅} ∩
          {ω | ∑ i : Fin m, cascadedSnr (gSR i) (gRD i) Γth ω ≤ γ}) := by
    filter_upwards [ae_all_iff.mpr hgSR_ae, ae_all_iff.mpr hgRD_ae] with ω h1 h2
    have hC : decodingSet γSR Γth ω = decodingSet gSR Γth ω := by
      ext i
      simp [mem_decodingSet_iff, h1 i]
    have hS : (∑ i : Fin m, cascadedSnr (γSR i) (γRD i) Γth ω) =
        ∑ i : Fin m, cascadedSnr (gSR i) (gRD i) Γth ω :=
      Finset.sum_congr rfl fun i _ ↦ by simp [cascadedSnr_apply, h1 i, h2 i]
    simp [hC, hS]
  rw [measureReal_congr h_ae_ev]
  have h_part :
      ({ω | decodingSet gSR Γth ω ≠ ∅} ∩
          {ω | ∑ i : Fin m, cascadedSnr (gSR i) (gRD i) Γth ω ≤ γ}) =
        ⋃ S ∈ Finset.univ.powerset.erase ∅,
          ({ω | decodingSet gSR Γth ω = S} ∩ {ω | ∑ i ∈ S, gRD i ω ≤ γ}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, Set.mem_iUnion, Finset.mem_erase,
      Finset.mem_powerset, Finset.subset_univ, and_true, exists_prop]
    constructor
    · rintro ⟨hne, hle⟩
      refine ⟨decodingSet gSR Γth ω, hne, rfl, ?_⟩
      rwa [← sum_cascadedSnr_eq_sum_decodingSet]
    · rintro ⟨S, hne, rfl, hle⟩
      refine ⟨hne, ?_⟩
      rwa [sum_cascadedSnr_eq_sum_decodingSet]
  have h_meas_C : Measurable (decodingSet gSR Γth) := measurable_decodingSet hgSR_meas Γth
  rw [h_part, measureReal_biUnion_finset]
  · rw [cascadedSumCDF_eq_sum_hypoexponential _ μ hμ_pos hμ_inj hγ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h_S_comap :
        MeasurableSet[(inferInstance : MeasurableSpace (Fin m → ℝ)).comap (fun ω i ↦ gSR i ω)]
          {ω | decodingSet gSR Γth ω = S} := by
      let f : (Fin m → ℝ) → Finset (Fin m) := fun v ↦ Finset.univ.filter (fun i ↦ Γth ≤ v i)
      have hf : Measurable f := measurable_to_countable fun v₀ ↦ by
        set C : Finset (Fin m) := f v₀
        have h_eq : f ⁻¹' {C} =
            (⋂ i ∈ C, {v : Fin m → ℝ | Γth ≤ v i}) ∩
              (⋂ i ∈ Finset.univ \ C, {v : Fin m → ℝ | ¬ Γth ≤ v i}) := by
          ext v
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
            Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
            Set.mem_ofPred_eq, f]
          constructor
          · intro h
            exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi hle ↦ hi ((h i).mp hle)⟩
          · intro h i
            exact ⟨fun hle ↦ by_contra fun hi ↦ h.2 i hi hle, h.1 i⟩
        rw [h_eq]
        exact MeasurableSet.inter
          (Finset.measurableSet_biInter C fun i _ ↦
            measurableSet_le measurable_const (measurable_pi_apply i))
          (Finset.measurableSet_biInter _ fun i _ ↦
            (measurableSet_le measurable_const (measurable_pi_apply i)).compl)
      refine ⟨{v : Fin m → ℝ | f v = S}, hf (measurableSet_singleton S), ?_⟩
      ext ω
      simp [f, decodingSet_def]
    have h_R_comap :
        MeasurableSet[(inferInstance : MeasurableSpace (Fin m → ℝ)).comap (fun ω i ↦ gRD i ω)]
          {ω | ∑ i ∈ S, gRD i ω ≤ γ} := by
      refine ⟨{v : Fin m → ℝ | ∑ i ∈ S, v i ≤ γ}, ?_, rfl⟩
      exact measurableSet_le (Finset.measurable_fun_sum S fun i _ ↦ measurable_pi_apply i)
        measurable_const
    have h_inter := hg_indep_pair.meas_inter h_S_comap h_R_comap
    have h_mul :
        P.real ({ω | decodingSet gSR Γth ω = S} ∩ {ω | ∑ i ∈ S, gRD i ω ≤ γ}) =
          P.real {ω | decodingSet gSR Γth ω = S} * P.real {ω | ∑ i ∈ S, gRD i ω ≤ γ} := by
      simp only [measureReal_def, h_inter, ENNReal.toReal_mul]
    rw [h_mul, measureReal_decodingSet_eq hrSR hΓ hgSR_indep hgSR_law S]
    have h_weight :
        (∏ j ∈ S, (1 - (1 - Real.exp (-(rSR j * Γth))))) *
            (∏ k ∈ Finset.univ \ S, (1 - Real.exp (-(rSR k * Γth)))) =
          (∏ j ∈ S, Real.exp (-(rSR j * Γth))) *
            (∏ k ∈ Finset.univ \ S, (1 - Real.exp (-(rSR k * Γth)))) := by
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    rw [← h_weight]
    congr 1
    have h_sub_indep : iIndepFun (fun x : S ↦ gRD x.1) P :=
      hgRD_indep.precomp Subtype.val_injective
    have h_sub_law :
        HasLaw (fun ω ↦ ∑ x : S, gRD x.1 ω)
          (TauCeti.Probability.hypoexponentialMeasure (fun x : S ↦ μ x.1)) P :=
      h_sub_indep.hasLaw_sum_hypoexponentialMeasure fun x : S ↦ hgRD_law x.1
    have h_ev_eq : {ω | ∑ i ∈ S, gRD i ω ≤ γ} = {ω | ∑ x : S, gRD x.1 ω ≤ γ} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_coe_sort S fun i ↦ gRD i ω]
    have _ : IsProbabilityMeasure
        (TauCeti.Probability.hypoexponentialMeasure (fun x : S ↦ μ x.1)) :=
      TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure fun x ↦ hμ_pos x.1
    rw [h_ev_eq, h_sub_law.measureReal_eq measurableSet_Iic]
    change (TauCeti.Probability.hypoexponentialMeasure (fun x : S ↦ μ x.1)).real (Set.Iic γ) =
      cdf (TauCeti.Probability.hypoexponentialMeasure (fun x : S ↦ μ x.1)) γ
    rw [← cdf_eq_real]
  · intro S _ T _ hST
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hST ?_
    exact h1.1.symm.trans h2.1
  · intro S _
    refine MeasurableSet.inter (h_meas_C (measurableSet_singleton S)) ?_
    exact measurableSet_le (Finset.measurable_fun_sum S fun i _ ↦ hgRD_meas i) measurable_const

end

end

end Papers.arxiv_2311_15593
