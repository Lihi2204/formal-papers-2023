/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José~David~Vega-Sánchez, Arianna Estefanía
   López-Ramírez, Luis~Urquiza-Aguiar, Diana~Pamela~Moya~Osorio, "Novel Expressions for the
   Outage Probability and Diversity Gains in Fluid Antenna System", arXiv:2309.08441 (v1),
   https://arxiv.org/abs/2309.08441. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_08441/README.md.
-/

public import Papers.arxiv_2309_08441.Defs
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Correlated Nakagami-$m$ FAS Channel Laws and Brennan Simplex Identity (`arXiv:2309.08441v1`)

This module constructs the canonical spatially-correlated Nakagami-$m$ port-gain probability
measure `fasBranchPortMeasure` for a $K$-port fluid antenna branch (`Section II` and
`Section III.A` of `Main.tex`, `arXiv:2309.08441v1`) and its
$M$-branch product law `mgcPortMeasure`, connecting the sample-level maximum and sum channel gains
`fasGain`, `mgcBranchGain`, and `mgcFasGain` (`\eqref{eq1}`–`\eqref{eq4}`) directly to the exact
integral expressions `nonDiversityFASOP` (`\eqref{eq5}`), `branchFASCDF` (`\eqref{eq7}`), and
Brennan's multi-branch simplex integral (`\eqref{eqs8}`).

## Main declarations

* `Papers.arxiv_2309_08441.fasSNR_div_eq`, `Papers.arxiv_2309_08441.mgcFasSNR_div_eq`:
  received SNR formulas in terms of transmit power `P` and AWGN power `N₀` (`\eqref{eq2}`,
  `\eqref{eq4}`).
* `Papers.arxiv_2309_08441.fasCondPortMeasure`, `Papers.arxiv_2309_08441.fasBranchPortMeasure`,
  `Papers.arxiv_2309_08441.isProbabilityMeasure_fasBranchPortMeasure`: joint $K$-port power-gain
  probability law induced by a reference Nakagami-$m$ envelope and conditionally independent scaled
  noncentral chi-squared port gains.
* `Papers.arxiv_2309_08441.cdf_fasGain_fasBranchPortMeasure`,
  `Papers.arxiv_2309_08441.nonDiversityOutageProb_eq_nonDiversityFASOP`: exact identities showing
  that the probabilistic CDF of `fasGain` equals `branchFASCDF` (`\eqref{eq7}`) and the exact
  non-diversity outage probability equals `nonDiversityFASOP` (`\eqref{eq5}`).
* `Papers.arxiv_2309_08441.mgcSimplex`, `Papers.arxiv_2309_08441.mgcSimplex_eq_iteratedBounds`,
  `Papers.arxiv_2309_08441.cdf_mgcFasGain_eq_setIntegral_simplex`,
  `Papers.arxiv_2309_08441.mgcOutageProb_eq_cdf_mgcFasGain`: Brennan's simplex integral formula
  for the exact MGC-FAS CDF of arbitrarily correlated branches (`\eqref{eqs8}`) and its outage
  probability scaling relation (`Main.tex:250`).
* `Papers.arxiv_2309_08441.mgcPortMeasure`,
  `Papers.arxiv_2309_08441.isProbabilityMeasure_mgcPortMeasure`,
  `Papers.arxiv_2309_08441.iIndepFun_mgcBranchGain_mgcPortMeasure`,
  `Papers.arxiv_2309_08441.cdf_mgcBranchGain_mgcPortMeasure`: multi-branch MGC-FAS port measure
  and exact marginal/independence properties.

## Source correspondence

* `Main.tex` (`arXiv:2309.08441v1`):
  - `\eqref{eq1}`–`\eqref{eq4}`: `fasSNR_div_eq`, `mgcFasSNR_div_eq`.
  - `\eqref{eq5}`, `\eqref{eq7}`: `fasBranchPortMeasure`, `cdf_fasGain_fasBranchPortMeasure`,
    `nonDiversityOutageProb_eq_nonDiversityFASOP`.
  - `\eqref{eqs8}`, `Main.tex:250`: `mgcSimplex`, `mgcSimplex_eq_iteratedBounds`,
    `cdf_mgcFasGain_eq_setIntegral_simplex`, `mgcOutageProb_eq_cdf_mgcFasGain`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval NNReal ENNReal BigOperators

namespace Papers.arxiv_2309_08441

/-! ### Transmit-power / AWGN received SNR identities (`\eqref{eq2}`, `\eqref{eq4}`) -/

/-- Transmit-power / noise-power form of the non-diversity received SNR:
`γ = (P / N₀) * |g_FAS| = P * |g_FAS| / N₀` (`\eqref{eq2}`). -/
theorem fasSNR_div_eq (Ptx N0 gFAS : ℝ) :
    fasSNR (Ptx / N0) gFAS = Ptx * |gFAS| / N0 := by
  rw [fasSNR_def, div_mul_eq_mul_div]

/-- Transmit-power / noise-power form of the MGC-FAS received SNR:
`γ^MGC = (P / N₀) * |g_FAS^MGC| = P * |g_FAS^MGC| / N₀` (`\eqref{eq4}`). -/
theorem mgcFasSNR_div_eq (Ptx N0 gMGC : ℝ) :
    mgcFasSNR (Ptx / N0) gMGC = Ptx * |gMGC| / N0 := by
  rw [mgcFasSNR_def, div_mul_eq_mul_div]

/-! ### Correlated Nakagami-$m$ FAS port-gain probability law (`\eqref{eq5}`, `\eqref{eq7}`) -/

/-- Conditional single-port gain law at port `k : Fin K` given reference envelope `r : ℝ`:
port `⟨0, hK⟩` takes deterministic squared-envelope gain `r ^ 2`, while each port `k ≠ ⟨0, hK⟩`
follows a scaled noncentral chi-squared distribution with `2 * m` degrees of freedom and
noncentrality `2 * m * μ_k^2 * r^2 / (Ω_0^2 * (1 - μ_k^2))`. -/
def fasSingleCondMeasure {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ)
    (k : Fin K) (r : ℝ) : Measure ℝ :=
  if 0 < m then
    if k = ⟨0, hK⟩ then Measure.dirac (r ^ 2)
    else
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
        (Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))))).map
        (fun y : ℝ ↦ ((Ω k) ^ 2 * (1 - μSq k) / (2 * m)) * y)
  else Measure.dirac 0

/-- Definitional unfolding of `fasSingleCondMeasure`. -/
theorem fasSingleCondMeasure_def {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ)
    (k : Fin K) (r : ℝ) :
    fasSingleCondMeasure hK m Ω μSq k r =
      if 0 < m then
        if k = ⟨0, hK⟩ then Measure.dirac (r ^ 2)
        else
          (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
            (Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))))).map
            (fun y : ℝ ↦ ((Ω k) ^ 2 * (1 - μSq k) / (2 * m)) * y)
      else Measure.dirac 0 := by
  rfl

private instance instIsProbabilityMeasure_fasSingleCondMeasure {K : ℕ} (hK : 0 < K) (m : ℝ)
    (Ω μSq : Fin K → ℝ) (k : Fin K) (r : ℝ) :
    IsProbabilityMeasure (fasSingleCondMeasure hK m Ω μSq k r) := by
  rw [fasSingleCondMeasure_def]
  split_ifs with hm hk
  · infer_instance
  · have hm2 : 0 ≤ 2 * m := by linarith
    have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
        (Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))))) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hm2 _
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const.mul measurable_id).aemeasurable).mpr inferInstance
  · infer_instance

private lemma measurable_fasSingleCondMeasure {K : ℕ} (hK : 0 < K) (m : ℝ)
    (Ω μSq : Fin K → ℝ) (k : Fin K) :
    Measurable (fasSingleCondMeasure hK m Ω μSq k) := by
  classical
  have hfun : fasSingleCondMeasure hK m Ω μSq k =
      if 0 < m then
        if k = ⟨0, hK⟩ then fun r : ℝ ↦ Measure.dirac (r ^ 2)
        else fun r : ℝ ↦
          (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
            (Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))))).map
            (fun y : ℝ ↦ ((Ω k) ^ 2 * (1 - μSq k) / (2 * m)) * y)
      else fun _ : ℝ ↦ Measure.dirac 0 := by
    ext1 r
    rw [fasSingleCondMeasure_def]
    split_ifs <;> rfl
  rw [hfun]
  split_ifs with hm hk
  · exact Measure.measurable_dirac.comp (measurable_id.pow_const 2)
  · have hncp : Measurable fun r : ℝ ↦
        Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))) :=
      measurable_real_toNNReal.comp
        (((measurable_const.mul (measurable_id.pow_const 2))).div_const _)
    have hchi : Measurable fun r : ℝ ↦
        TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
          (Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k)))) :=
      TauCeti.Probability.measurable_noncentralChiSquaredMeasure.comp
        (measurable_const.prodMk hncp)
    exact (Measure.measurable_map _ (measurable_const.mul measurable_id)).comp hchi
  · exact measurable_const

/-- Conditional $K$-port joint power-gain law given reference envelope `r : ℝ`. -/
def fasCondPortMeasure {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ) (r : ℝ) :
    Measure (Fin K → ℝ) :=
  Measure.pi fun k : Fin K ↦ fasSingleCondMeasure hK m Ω μSq k r

/-- Definitional unfolding of `fasCondPortMeasure`. -/
theorem fasCondPortMeasure_def {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ) (r : ℝ) :
    fasCondPortMeasure hK m Ω μSq r =
      Measure.pi fun k : Fin K ↦ fasSingleCondMeasure hK m Ω μSq k r := by
  rfl

private instance instIsProbabilityMeasure_fasCondPortMeasure {K : ℕ} (hK : 0 < K) (m : ℝ)
    (Ω μSq : Fin K → ℝ) (r : ℝ) :
    IsProbabilityMeasure (fasCondPortMeasure hK m Ω μSq r) := by
  rw [fasCondPortMeasure_def]
  infer_instance

private lemma measurable_fasCondPortMeasure {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ) :
    Measurable (fasCondPortMeasure hK m Ω μSq) := by
  let ν : Fin K → ℝ → ProbabilityMeasure ℝ :=
    fun k r ↦ ⟨fasSingleCondMeasure hK m Ω μSq k r, inferInstance⟩
  have hν : ∀ k : Fin K, Measurable (ν k) := fun k ↦
    (measurable_fasSingleCondMeasure hK m Ω μSq k).subtype_mk
  have hpi := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν hν
  have heq : (fun r : ℝ ↦ (ProbabilityMeasure.pi fun k ↦ ν k r).toMeasure) =
      fasCondPortMeasure hK m Ω μSq := by
    ext1 r
    simp [ν, ProbabilityMeasure.pi, fasCondPortMeasure_def]
  rwa [heq] at hpi

/-- Canonical $K$-port correlated Nakagami-$m$ FAS power-gain probability law on `Fin K → ℝ`,
obtained by mixing `fasCondPortMeasure` over the reference-port envelope
`R₀ ~ nakagamiMeasure m ((Ω 0)^2)` (`\eqref{eq5}`, `\eqref{eq7}`). -/
def fasBranchPortMeasure (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  if hK : 0 < K then
    if 0 < m ∧ 0 < Ω ⟨0, hK⟩ then
      (TauCeti.Probability.nakagamiMeasure m ((Ω ⟨0, hK⟩) ^ 2)).bind
        (fasCondPortMeasure hK m Ω μSq)
    else Measure.dirac 0
  else Measure.dirac 0

/-- Definitional unfolding of `fasBranchPortMeasure`. -/
theorem fasBranchPortMeasure_def (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) :
    fasBranchPortMeasure K m Ω μSq =
      if hK : 0 < K then
        if 0 < m ∧ 0 < Ω ⟨0, hK⟩ then
          (TauCeti.Probability.nakagamiMeasure m ((Ω ⟨0, hK⟩) ^ 2)).bind
            (fasCondPortMeasure hK m Ω μSq)
        else Measure.dirac 0
      else Measure.dirac 0 := by
  rfl

/-- `fasBranchPortMeasure K m Ω μSq` is a probability measure for all parameter values. -/
instance isProbabilityMeasure_fasBranchPortMeasure (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) :
    IsProbabilityMeasure (fasBranchPortMeasure K m Ω μSq) := by
  rw [fasBranchPortMeasure_def]
  split_ifs with hK hmΩ
  · have : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure m ((Ω ⟨0, hK⟩) ^ 2)) :=
      TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmΩ.1 (sq_pos_of_pos hmΩ.2)
    exact isProbabilityMeasure_bind
      (measurable_fasCondPortMeasure hK m Ω μSq).aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  · infer_instance
  · infer_instance

private lemma fasSingleCondMeasure_real_Icc {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    {k : Fin K} (hk : k ≠ ⟨0, hK⟩) (r : ℝ) {x : ℝ} (hx : 0 < x) :
    (fasSingleCondMeasure hK m Ω μSq k r).real (Icc (-x) x) =
      1 - Real.marcumQReal m
        (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))))
        (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))) := by
  let i₀ : Fin K := ⟨0, hK⟩
  let scale : ℝ := (Ω k) ^ 2 * (1 - μSq k) / (2 * m)
  have hscale : 0 < scale :=
    div_pos (mul_pos (sq_pos_of_pos (hΩ k)) (sub_pos.mpr (hμ1 k))) (by positivity)
  let arg_a : ℝ := 2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))
  have harg_a : 0 ≤ arg_a :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hμ0 k)) (sq_nonneg r))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
  let ncp : ℝ≥0 := Real.toNNReal arg_a
  let ν₀ : Measure ℝ := TauCeti.Probability.noncentralChiSquaredMeasure (2 * m) ncp
  have : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by positivity) ncp
  rw [fasSingleCondMeasure_def, ite_eq_left hm, ite_eq_right hk]
  change (ν₀.map (fun y : ℝ ↦ scale * y)).real (Icc (-x) x) = _
  rw [map_measureReal_apply (f := fun y : ℝ ↦ scale * y)
    (measurable_const.mul measurable_id) measurableSet_Icc]
  have hae_set : (fun y : ℝ ↦ scale * y) ⁻¹' Icc (-x) x =ᵐ[ν₀] Iic (x / scale) := by
    filter_upwards [TauCeti.Probability.ae_nonneg_noncentralChiSquaredMeasure (2 * m) ncp] with y hy
    have hlow : -x ≤ scale * y := by linarith [mul_nonneg hscale.le hy]
    exact ⟨fun h ↦ (le_div_iff₀ hscale).mpr (by linarith [h.2]),
      fun h ↦ ⟨hlow, by linarith [(le_div_iff₀ hscale).mp h]⟩⟩
  rw [measureReal_congr hae_set, ← cdf_eq_real]
  let b : ℝ := Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))
  have hb_pos : 0 < b :=
    Real.sqrt_pos.mpr (div_pos (by positivity)
      (mul_pos (sq_pos_of_pos (hΩ k)) (sub_pos.mpr (hμ1 k))))
  have hb_sq : b ^ 2 = x / scale := by
    dsimp only [b, scale]
    rw [Real.sq_sqrt (div_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le)))]
    field_simp [(sq_pos_of_pos (hΩ k)).ne', (sub_pos.mpr (hμ1 k)).ne', hm.ne']
  have hncp_eq : Real.toNNReal ((Real.sqrt arg_a) ^ 2) = ncp := by
    rw [Real.sq_sqrt harg_a]
  rw [Real.marcumQReal_def, ite_eq_left hm, ite_eq_right (not_le.mpr hb_pos), sub_sub_cancel,
    hncp_eq, hb_sq]

/-- **Exact FAS branch CDF theorem (`\eqref{eq7}`)**: under `fasBranchPortMeasure K m Ω μSq`,
the maximum port power gain `fasGain` (`\eqref{eq1}`) has cumulative distribution function equal
on all of `ℝ` to `branchFASCDF K m Ω μSq`. -/
theorem cdf_fasGain_fasBranchPortMeasure {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    (x : ℝ) :
    cdf ((fasBranchPortMeasure K m Ω μSq).map fasGain) x = branchFASCDF K m Ω μSq x := by
  let i₀ : Fin K := ⟨0, hK⟩
  have hmeas_fas : Measurable (fasGain (L := K)) :=
    measurable_fasGain fun i ↦ measurable_pi_apply i
  by_cases hx : x ≤ 0
  · rw [branchFASCDF_of_nonpos m Ω μSq hx, cdf_eq_real,
      map_measureReal_apply hmeas_fas measurableSet_Iic]
    rcases hx.lt_or_eq with hx_neg | rfl
    · have hempty : (fasGain (L := K) ⁻¹' Iic x) = ∅ := by
        ext g
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        linarith [fasGain_nonneg g]
      rw [hempty, measureReal_empty]
    · rw [fasBranchPortMeasure_def, dite_eq_left hK, ite_eq_left ⟨hm, hΩ i₀⟩,
        Measure.bind_apply_real (measurable_fasCondPortMeasure hK m Ω μSq).aemeasurable
          (hmeas_fas measurableSet_Iic) (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m ((Ω i₀) ^ 2)] with r hr
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hsub : (fasGain (L := K) ⁻¹' Iic (0 : ℝ)) ⊆ {g : Fin K → ℝ | g i₀ ≠ r ^ 2} := by
        intro g hg heq
        have hle0 : fasGain g ≤ 0 := hg
        have hge : |g i₀| ≤ fasGain g := (fasGain_le_iff hK g).mp le_rfl i₀
        rw [heq, abs_of_pos hr2] at hge
        linarith
      have hnull : fasCondPortMeasure hK m Ω μSq r {g : Fin K → ℝ | g i₀ ≠ r ^ 2} = 0 := by
        have hmap : (fasCondPortMeasure hK m Ω μSq r).map (fun g ↦ g i₀) =
            fasSingleCondMeasure hK m Ω μSq i₀ r := by
          rw [fasCondPortMeasure_def]
          exact (MeasureTheory.measurePreserving_eval
            (fun k ↦ fasSingleCondMeasure hK m Ω μSq k r) i₀).map_eq
        have hpre_c : {g : Fin K → ℝ | g i₀ ≠ r ^ 2} =
            (fun g : Fin K → ℝ ↦ g i₀) ⁻¹' ({r ^ 2}ᶜ) := rfl
        rw [hpre_c, ← Measure.map_apply (measurable_pi_apply i₀)
          (measurableSet_singleton _).compl, hmap,
          fasSingleCondMeasure_def, ite_eq_left hm, ite_eq_left rfl]
        simp
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (measure_mono_null hsub hnull)
  · have hx_pos : 0 < x := not_le.mp hx
    rw [cdf_eq_real, map_measureReal_apply hmeas_fas measurableSet_Iic]
    have hset : (fasGain (L := K) ⁻¹' Iic x) = Set.pi Set.univ (fun _ : Fin K ↦ Icc (-x) x) := by
      ext g
      simp only [mem_preimage, mem_Iic, fasGain_le_iff hK g, mem_univ_pi, mem_Icc, abs_le]
    rw [hset, fasBranchPortMeasure_def, dite_eq_left hK, ite_eq_left ⟨hm, hΩ i₀⟩,
      Measure.bind_apply_real (measurable_fasCondPortMeasure hK m Ω μSq).aemeasurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
    let prodM : ℝ → ℝ := fun r ↦
      ∏ k ∈ Finset.univ.erase i₀,
        (1 - Real.marcumQReal m
          (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
          (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
    have hcond_eval : ∀ r > (0 : ℝ),
        (fasCondPortMeasure hK m Ω μSq r).real (Set.pi Set.univ fun _ : Fin K ↦ Icc (-x) x) =
          (Ioc 0 (Real.sqrt x)).indicator prodM r := by
      intro r hr
      rw [fasCondPortMeasure_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hsplit := (Finset.mul_prod_erase Finset.univ
        (fun k : Fin K ↦ (fasSingleCondMeasure hK m Ω μSq k r (Icc (-x) x)).toReal)
        (Finset.mem_univ i₀)).symm
      rw [hsplit]
      have hprod_eq : ∏ k ∈ Finset.univ.erase i₀,
          (fasSingleCondMeasure hK m Ω μSq k r (Icc (-x) x)).toReal = prodM r := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [← measureReal_def]
        exact fasSingleCondMeasure_real_Icc hK hm hΩ hμ0 hμ1 (Finset.ne_of_mem_erase hk) r hx_pos
      rw [hprod_eq]
      have hdirac : (fasSingleCondMeasure hK m Ω μSq i₀ r (Icc (-x) x)).toReal =
          if r ≤ Real.sqrt x then 1 else 0 := by
        rw [fasSingleCondMeasure_def, ite_eq_left hm, ite_eq_left rfl, Measure.dirac_apply' _
          measurableSet_Icc]
        by_cases hrs : r ≤ Real.sqrt x
        · have hmem : r ^ 2 ∈ Icc (-x) x := by
            refine ⟨by linarith [sq_nonneg r], ?_⟩
            calc r ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ hr.le hrs 2
              _ = x := Real.sq_sqrt hx_pos.le
          simp [hrs, hmem]
        · have hnot : r ^ 2 ∉ Icc (-x) x := by
            intro hmem
            have hlt : Real.sqrt x < r := not_le.mp hrs
            have hsq : x < r ^ 2 := by
              calc x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx_pos.le).symm
                _ < r ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg x) (by norm_num)
            linarith [hmem.2]
          simp [hrs, hnot]
      rw [hdirac]
      by_cases hrs : r ≤ Real.sqrt x
      · simp [hrs, indicator_of_mem (mem_Ioc.mpr ⟨hr, hrs⟩)]
      · simp [hrs]
    have hae_nak : (fun r ↦ (fasCondPortMeasure hK m Ω μSq r).real
        (Set.pi Set.univ fun _ : Fin K ↦ Icc (-x) x)) =ᵐ[
          TauCeti.Probability.nakagamiMeasure m ((Ω i₀) ^ 2)]
        (Ioc 0 (Real.sqrt x)).indicator prodM := by
      filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m ((Ω i₀) ^ 2)] with r hr
      exact hcond_eval r hr
    rw [integral_congr_ae hae_nak, TauCeti.Probability.nakagamiMeasure_eq_withDensity]
    have hpdf_lt_top : ∀ᵐ r ∂volume,
        TauCeti.Probability.nakagamiPDF m ((Ω i₀) ^ 2) r < ⊤ :=
      ae_of_all _ fun r ↦ by
        rw [TauCeti.Probability.nakagamiPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_nakagamiPDF m ((Ω i₀) ^ 2)) hpdf_lt_top
      ((Ioc 0 (Real.sqrt x)).indicator prodM)]
    simp_rw [TauCeti.Probability.toReal_nakagamiPDF, smul_eq_mul]
    have hpush : (fun r : ℝ ↦ TauCeti.Probability.nakagamiPDFReal m ((Ω i₀) ^ 2) r *
        (Ioc 0 (Real.sqrt x)).indicator prodM r) =
        (Ioc 0 (Real.sqrt x)).indicator
          (fun r : ℝ ↦ TauCeti.Probability.nakagamiPDFReal m ((Ω i₀) ^ 2) r * prodM r) := by
      ext r
      by_cases hr : r ∈ Ioc 0 (Real.sqrt x) <;> simp [hr]
    rw [hpush, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg x),
      branchFASCDF_def, dite_eq_left hK, ite_eq_right hx]
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le (Real.sqrt_nonneg x)] at hr
    have hr_pos : 0 < r := hr.1
    have hΩ2 : 0 < (Ω i₀) ^ 2 := sq_pos_of_pos (hΩ i₀)
    rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ2 hr_pos]
    have hpow : (m / (Ω i₀) ^ 2) ^ m = m ^ m / (Ω i₀) ^ (2 * m) := by
      rw [Real.div_rpow hm.le hΩ2.le, ← Real.rpow_natCast (Ω i₀) 2,
        ← Real.rpow_mul (hΩ i₀).le]
      norm_num
    have hexp : -(m / (Ω i₀) ^ 2 * r ^ 2) = -(m * r ^ 2 / (Ω i₀) ^ 2) := by ring
    rw [hpow, hexp]
    have hG_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    have hΩ2m_ne : (Ω i₀) ^ (2 * m) ≠ 0 := (Real.rpow_pos_of_pos (hΩ i₀) _).ne'
    dsimp only [prodM, i₀] at hΩ2m_ne ⊢
    field_simp [hG_ne, hΩ2m_ne]

/-- **Exact non-diversity FAS outage probability theorem (`\eqref{eq1}`, `\eqref{eq2}`,
`\eqref{eq5}`)**: under `fasBranchPortMeasure L m Ω μSq` and `0 < γBar`, the exact outage
probability `{ω | fasSNR γBar (fasGain ω) ≤ γTh}` equals `nonDiversityFASOP L m Ω μSq γBar γTh`. -/
theorem nonDiversityOutageProb_eq_nonDiversityFASOP {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin L → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    {γBar : ℝ} (hγBar : 0 < γBar) (γTh : ℝ) :
    (fasBranchPortMeasure L m Ω μSq).real {ω | fasSNR γBar (fasGain ω) ≤ γTh} =
      nonDiversityFASOP L m Ω μSq γBar γTh := by
  have hmeas_fas : Measurable (fasGain (L := L)) :=
    measurable_fasGain fun i ↦ measurable_pi_apply i
  have hset : {ω : Fin L → ℝ | fasSNR γBar (fasGain ω) ≤ γTh} =
      fasGain ⁻¹' Iic (γTh / γBar) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic,
      fasSNR_of_nonneg γBar (fasGain_nonneg ω), mul_comm γBar, ← le_div_iff₀ hγBar]
  rw [hset, ← map_measureReal_apply hmeas_fas measurableSet_Iic, ← cdf_eq_real,
    cdf_fasGain_fasBranchPortMeasure hL hm hΩ hμ0 hμ1,
    nonDiversityFASOP_eq_branchFASCDF L m Ω μSq hγBar]

/-! ### Brennan's exact MGC-FAS simplex integral (`\eqref{eqs8}`, `Main.tex:250`) -/

/-- Nonnegative $M$-dimensional simplex `{u | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ x}` supporting the
iterated Brennan MGC-FAS CDF integral (`\eqref{eqs8}`). -/
def mgcSimplex (M : ℕ) (x : ℝ) : Set (Fin M → ℝ) :=
  {u | (∀ j : Fin M, 0 ≤ u j) ∧ ∑ j : Fin M, u j ≤ x}

/-- Definitional unfolding of `mgcSimplex`. -/
theorem mgcSimplex_def (M : ℕ) (x : ℝ) :
    mgcSimplex M x = {u | (∀ j : Fin M, 0 ≤ u j) ∧ ∑ j : Fin M, u j ≤ x} := by
  rfl

/-- Equivalence between `mgcSimplex M x` and the iterated integration limits
`0 ≤ x_M ≤ x`, `0 ≤ x_{M-1} ≤ x - x_M`, ..., `0 ≤ x_1 ≤ x - ∑_{i=2}^M x_i` of `\eqref{eqs8}`
(`Main.tex:243-246`) for `0 < M`. -/
theorem mgcSimplex_eq_iteratedBounds {M : ℕ} (hM : 0 < M) (x : ℝ) :
    mgcSimplex M x =
      {u : Fin M → ℝ | ∀ j : Fin M,
        0 ≤ u j ∧ u j ≤ x - ∑ i ∈ Finset.univ.filter (j < ·), u i} := by
  ext u
  rw [mgcSimplex_def]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hnn, hsum⟩ j
    refine ⟨hnn j, le_sub_iff_add_le.mpr ?_⟩
    have hnot : j ∉ Finset.univ.filter (j < ·) := by simp
    have hle : ∑ i ∈ insert j (Finset.univ.filter (j < ·)), u i ≤ ∑ i : Fin M, u i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hnn i
    rw [Finset.sum_insert hnot] at hle
    exact hle.trans hsum
  · intro h
    refine ⟨fun j ↦ (h j).1, ?_⟩
    let j₀ : Fin M := ⟨0, hM⟩
    have hj₀ := le_sub_iff_add_le.mp (h j₀).2
    have hfilter : Finset.univ.filter (j₀ < ·) = Finset.univ.erase j₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      exact ⟨fun h ↦ ne_of_gt h,
        fun h ↦ Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦ h (Fin.ext hz))⟩
    rw [hfilter, Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hj₀
    exact hj₀

/-- **Brennan's exact MGC-FAS CDF simplex integral (`\eqref{eqs8}`)**: on any probability space
`(Ω₀, P)`, if `g : Ω₀ → Fin M → Fin K → ℝ` has measurable port gains and the correlated branch-gain
vector `fun ω j ↦ mgcBranchGain (g ω) j` admits joint probability density `f : (Fin M → ℝ) → ℝ`,
then for every `x : ℝ`, the exact CDF of `mgcFasGain (g ω)` equals `∫ u in mgcSimplex M x, f u`. -/
theorem cdf_mgcFasGain_eq_setIntegral_simplex {M K : ℕ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {g : Ω₀ → Fin M → Fin K → ℝ} (hg : ∀ j k, Measurable fun ω ↦ g ω j k)
    {f : (Fin M → ℝ) → ℝ} (hf_int : Integrable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hjoint : P.map (fun ω j ↦ mgcBranchGain (g ω) j) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (f u)))
    (x : ℝ) :
    cdf (P.map fun ω ↦ mgcFasGain (g ω)) x = ∫ u in mgcSimplex M x, f u := by
  let B : Ω₀ → Fin M → ℝ := fun ω j ↦ mgcBranchGain (g ω) j
  have hB_meas : Measurable B := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    have heq : (fun ω ↦ B ω j) = fun ω ↦ fasGain (fun k ↦ g ω j k) :=
      funext fun ω ↦ mgcBranchGain_def (g ω) j
    rw [heq]
    exact measurable_fasGain fun k ↦ hg j k
  have hsum_meas : Measurable fun u : Fin M → ℝ ↦ ∑ j : Fin M, u j :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hMGC_eq : (fun ω ↦ mgcFasGain (g ω)) = (fun u : Fin M → ℝ ↦ ∑ j : Fin M, u j) ∘ B :=
    funext fun ω ↦ mgcFasGain_def (g ω)
  have hMGC_meas : Measurable fun ω ↦ mgcFasGain (g ω) := by
    rw [hMGC_eq]
    exact hsum_meas.comp hB_meas
  have : IsProbabilityMeasure (P.map fun ω ↦ mgcFasGain (g ω)) :=
    (Measure.isProbabilityMeasure_map_iff hMGC_meas.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply hMGC_meas measurableSet_Iic]
  have hpre : ((fun ω ↦ mgcFasGain (g ω)) ⁻¹' Iic x) = B ⁻¹' (mgcSimplex M x) := by
    ext ω
    simp only [mem_preimage, mem_Iic, mgcSimplex_def, Set.mem_ofPred_eq, B, mgcFasGain_def]
    exact ⟨fun h ↦ ⟨fun j ↦ mgcBranchGain_nonneg (g ω) j, h⟩, fun h ↦ h.2⟩
  have hS_meas : MeasurableSet (mgcSimplex M x) := by
    have hS_eq : mgcSimplex M x =
        (⋂ j : Fin M, {u : Fin M → ℝ | 0 ≤ u j}) ∩ {u : Fin M → ℝ | ∑ j, u j ≤ x} := by
      ext u
      simp [mgcSimplex_def]
    rw [hS_eq]
    exact (MeasurableSet.iInter fun j ↦
      measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le hsum_meas measurable_const)
  rw [hpre, ← map_measureReal_apply hB_meas hS_meas, hjoint, measureReal_def,
    withDensity_apply _ hS_meas,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun u _ ↦ hf_nonneg u)]

/-- **Exact MGC-FAS outage probability scaling relation (`Main.tex:250`)**: for `0 < γBar`,
`P.real {ω | mgcFasSNR γBar (mgcFasGain (g ω)) ≤ γTh} =
cdf (P.map fun ω ↦ mgcFasGain (g ω)) (γTh / γBar)`. -/
theorem mgcOutageProb_eq_cdf_mgcFasGain {M K : ℕ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {g : Ω₀ → Fin M → Fin K → ℝ} (hg : ∀ j k, Measurable fun ω ↦ g ω j k)
    {γBar : ℝ} (hγBar : 0 < γBar) (γTh : ℝ) :
    P.real {ω | mgcFasSNR γBar (mgcFasGain (g ω)) ≤ γTh} =
      cdf (P.map fun ω ↦ mgcFasGain (g ω)) (γTh / γBar) := by
  have hB_meas : Measurable fun ω j ↦ mgcBranchGain (g ω) j := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    have heq : (fun ω ↦ mgcBranchGain (g ω) j) = fun ω ↦ fasGain (fun k ↦ g ω j k) :=
      funext fun ω ↦ mgcBranchGain_def (g ω) j
    rw [heq]
    exact measurable_fasGain fun k ↦ hg j k
  have hMGC_meas : Measurable fun ω ↦ mgcFasGain (g ω) := by
    have heq : (fun ω ↦ mgcFasGain (g ω)) =
        (fun u : Fin M → ℝ ↦ ∑ j : Fin M, u j) ∘ (fun ω j ↦ mgcBranchGain (g ω) j) :=
      funext fun ω ↦ mgcFasGain_def (g ω)
    rw [heq]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).comp hB_meas
  have : IsProbabilityMeasure (P.map fun ω ↦ mgcFasGain (g ω)) :=
    (Measure.isProbabilityMeasure_map_iff hMGC_meas.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply hMGC_meas measurableSet_Iic]
  congr 1
  ext ω
  exact mgcFasSNR_le_iff hγBar (mgcFasGain_nonneg (g ω))

/-! ### Multi-branch MGC-FAS product port measure -/

/-- Canonical $M$-branch product port-gain measure on `Fin M → Fin K → ℝ`, modeling $M$ mutually
independent sub-FAS tubes whose $K$ ports within tube `j` follow the spatially-correlated
Nakagami-`m_j` law `fasBranchPortMeasure K (m j) (Ω j) (μSq j)`. -/
def mgcPortMeasure {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) :
    Measure (Fin M → Fin K → ℝ) :=
  Measure.pi fun j : Fin M ↦ fasBranchPortMeasure K (m j) (Ω j) (μSq j)

/-- Definitional unfolding of `mgcPortMeasure`. -/
theorem mgcPortMeasure_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) :
    mgcPortMeasure K m Ω μSq =
      Measure.pi fun j : Fin M ↦ fasBranchPortMeasure K (m j) (Ω j) (μSq j) := by
  rfl

/-- `mgcPortMeasure` is a probability measure. -/
instance isProbabilityMeasure_mgcPortMeasure {M : ℕ} (K : ℕ) (m : Fin M → ℝ)
    (Ω μSq : Fin M → Fin K → ℝ) :
    IsProbabilityMeasure (mgcPortMeasure K m Ω μSq) := by
  rw [mgcPortMeasure_def]
  infer_instance

/-- Under `mgcPortMeasure`, the $M$ sub-FAS branch gains `fun ω ↦ mgcBranchGain ω j` are mutually
independent. -/
theorem iIndepFun_mgcBranchGain_mgcPortMeasure {M : ℕ} (K : ℕ) (m : Fin M → ℝ)
    (Ω μSq : Fin M → Fin K → ℝ) :
    iIndepFun (fun j (ω : Fin M → Fin K → ℝ) ↦ mgcBranchGain ω j)
      (mgcPortMeasure K m Ω μSq) := by
  rw [mgcPortMeasure_def]
  have heq : (fun j (ω : Fin M → Fin K → ℝ) ↦ mgcBranchGain ω j) =
      fun j (ω : Fin M → Fin K → ℝ) ↦ fasGain (ω j) :=
    funext₂ fun j ω ↦ mgcBranchGain_def ω j
  rw [heq]
  exact ProbabilityTheory.iIndepFun_pi
    (μ := fun j : Fin M ↦ fasBranchPortMeasure K (m j) (Ω j) (μSq j))
    (X := fun _ (u : Fin K → ℝ) ↦ fasGain u)
    fun _ ↦ (measurable_fasGain fun k ↦ measurable_pi_apply k).aemeasurable

/-- Under `mgcPortMeasure`, branch `j`'s gain `mgcBranchGain · j` has pushforward distribution
`(fasBranchPortMeasure K (m j) (Ω j) (μSq j)).map fasGain`. -/
theorem map_mgcBranchGain_mgcPortMeasure {M : ℕ} (K : ℕ) (m : Fin M → ℝ)
    (Ω μSq : Fin M → Fin K → ℝ) (j : Fin M) :
    (mgcPortMeasure K m Ω μSq).map (fun ω ↦ mgcBranchGain ω j) =
      (fasBranchPortMeasure K (m j) (Ω j) (μSq j)).map fasGain := by
  have hmeas_fas : Measurable (fasGain (L := K)) :=
    measurable_fasGain fun k ↦ measurable_pi_apply k
  have heval : (mgcPortMeasure K m Ω μSq).map (fun ω : Fin M → Fin K → ℝ ↦ ω j) =
      fasBranchPortMeasure K (m j) (Ω j) (μSq j) := by
    rw [mgcPortMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun i : Fin M ↦ fasBranchPortMeasure K (m i) (Ω i) (μSq i)) j).map_eq
  have hcomp : (fun ω : Fin M → Fin K → ℝ ↦ mgcBranchGain ω j) =
      fasGain ∘ fun ω : Fin M → Fin K → ℝ ↦ ω j :=
    funext fun ω ↦ mgcBranchGain_def ω j
  rw [← heval, Measure.map_map hmeas_fas (measurable_pi_apply j), hcomp]

/-- Under `mgcPortMeasure`, branch `j`'s gain has exact CDF `branchFASCDF K (m j) (Ω j) (μSq j)`
(`\eqref{eq7}`). -/
theorem cdf_mgcBranchGain_mgcPortMeasure {M K : ℕ} (hK : 0 < K) {m : Fin M → ℝ}
    {Ω μSq : Fin M → Fin K → ℝ} {j : Fin M} (hm : 0 < m j)
    (hΩ : ∀ k, 0 < Ω j k) (hμ0 : ∀ k, 0 ≤ μSq j k) (hμ1 : ∀ k, μSq j k < 1) (x : ℝ) :
    cdf ((mgcPortMeasure K m Ω μSq).map (fun ω ↦ mgcBranchGain ω j)) x =
      branchFASCDF K (m j) (Ω j) (μSq j) x := by
  rw [map_mgcBranchGain_mgcPortMeasure, cdf_fasGain_fasBranchPortMeasure hK hm hΩ hμ0 hμ1]

end Papers.arxiv_2309_08441

end
