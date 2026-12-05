module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10021.SelectionEvents

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Structural Bounds, Asymptotics, and Limiting Regimes of HRS Coverage

This module proves the structural sanity and asymptotic properties of the hybrid relay selection
(HRS) coverage probability formulas (`hrsCoverageWholePlane`, `hrsCoverageTruncated`, and
`hrsCoverageDisc`) derived in Theorem 1 (`\label{theorem}`, Eqs. (21)--(22)) of
`arXiv:2303.10021v1`:

1. **Probability bounds (`[0, 1]`)**: both `hrsCoverageWholePlane net` and `hrsCoverageDisc net`
   lie in `[0, 1]` for every positive network configuration. Because a Poisson point process with
   finite total reliable-relay intensity admits a positive void probability of having zero
   reliable relays, the proof completes the nearest-relay radial laws on `ℝ ⊕ Unit` with the void
   atom at `Sum.inr ()` ($\infty$) and applies subadditivity of the product probability measure on
   the disjoint association regions.
2. **Asymptotic convergence as $R_C \to \infty$**: both the truncated whole-plane integral
   `hrsCoverageTruncated` and the exact finite-disc coverage `hrsCoverageDisc` converge to
   `hrsCoverageWholePlane` as $R_C \to \infty$.
3. **Limiting single-tier and zero-density regimes**: setting $\lambda_{\mathrm{THz}} = 0$ or
   $\lambda_{\mathrm{RF}} = 0$ reduces `hrsCoverageWholePlane` to the single-tier RF or THz
   coverage integral, and setting both densities to zero yields `0`.

## Main declarations

- `Papers.«arxiv-2303.10021».hrsCoverageWholePlane_nonneg`,
  `Papers.«arxiv-2303.10021».hrsCoverageWholePlane_le_one`,
  `Papers.«arxiv-2303.10021».hrsCoverageDisc_nonneg`,
  `Papers.«arxiv-2303.10021».hrsCoverageDisc_le_one`: `[0, 1]` probability bounds.
- `Papers.«arxiv-2303.10021».tendsto_hrsCoverageTruncated_atTop`,
  `Papers.«arxiv-2303.10021».tendsto_hrsCoverageDisc_atTop`: $R_C \to \infty$ limits.
- `Papers.«arxiv-2303.10021».hrsCoverageWholePlane_of_thz_density_zero`,
  `Papers.«arxiv-2303.10021».hrsCoverageWholePlane_of_rf_density_zero`,
  `Papers.«arxiv-2303.10021».hrsCoverageWholePlane_of_both_density_zero`: limiting regimes.

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Section III
  (`\label{theorem}`, Eqs. (21)--(22)) and Section IV (`\label{Num}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2303_10021

private lemma prod_le_one_of_bounds {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

private lemma continuousOn_rfLinkSuccessProbProp (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (rfLinkSuccessProb net) (Ioi 0) := by
  have hβ : 0 < net.rf.beta :=
    (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1 |>.2.2.2.1
  rw [funext (rfLinkSuccessProb_def net)]
  refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.mul ?_ continuousOn_const
  exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le)

private lemma continuousOn_thzLinkSuccessProbProp (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (thzLinkSuccessProb net) (Ioi 0) := by
  have hα : 0 < net.thz.alpha :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.1
  rw [funext (thzLinkSuccessProb_def net)]
  refine (Real.continuous_regularizedUpperGamma net.thz.mu).continuousOn.comp ?_ (mapsTo_univ _ _)
  refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (half_pos hα).le)
  refine ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const).div ?_ ?_
  · exact continuousOn_const.mul
      (Real.continuous_exp.continuousOn.comp (continuousOn_const.mul continuousOn_id)
        (mapsTo_univ _ _))
  · intro ρ _
    rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨_, hthz, _, _, _⟩
    rcases (THzParams.positive_iff net.thz).mp hthz with ⟨heps, hgain, _, _, _, _, _, _, _⟩
    have hgam : 0 < net.thz.gamma := net.thz.gamma_pos hthz
    positivity

/-! ### `[0, 1]` bounds on `hrsCoverageWholePlane` and `hrsCoverageDisc` -/

private noncomputable def rfDistCCDFInf (net : HybridRelayNetwork) : ℝ :=
  ⨅ r : ℝ, rfDistCCDF net (max r 0)

private noncomputable def thzDistCCDFInf (net : HybridRelayNetwork) : ℝ :=
  ⨅ r : ℝ, thzDistCCDF net (max r 0)

private lemma rfDistCCDFInf_nonneg (net : HybridRelayNetwork) : 0 ≤ rfDistCCDFInf net :=
  le_ciInf fun r ↦ (rfDistCCDF_pos net (max r 0)).le

private lemma thzDistCCDFInf_nonneg (net : HybridRelayNetwork) : 0 ≤ thzDistCCDFInf net :=
  le_ciInf fun r ↦ (thzDistCCDF_pos net (max r 0)).le

private lemma rfDistCCDFInf_le (net : HybridRelayNetwork) {a : ℝ} (ha : 0 ≤ a) :
    rfDistCCDFInf net ≤ rfDistCCDF net a := by
  have hbdd : BddBelow (range fun r : ℝ ↦ rfDistCCDF net (max r 0)) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact (rfDistCCDF_pos net _).le⟩
  simpa [rfDistCCDFInf, max_eq_left ha] using ciInf_le hbdd a

private lemma thzDistCCDFInf_le (net : HybridRelayNetwork) {a : ℝ} (ha : 0 ≤ a) :
    thzDistCCDFInf net ≤ thzDistCCDF net a := by
  have hbdd : BddBelow (range fun r : ℝ ↦ thzDistCCDF net (max r 0)) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact (thzDistCCDF_pos net _).le⟩
  simpa [thzDistCCDFInf, max_eq_left ha] using ciInf_le hbdd a

private lemma integral_Ioi_rfDistPDF_eq (net : HybridRelayNetwork) (hpos : net.Positive)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ ρ in Ioi a, rfDistPDF net ρ = rfDistCCDF net a - rfDistCCDFInf net := by
  let g : ℝ → ℝ := fun r ↦ rfDistCCDF net (max r 0)
  have hg_anti : Antitone g := fun r₁ r₂ h12 ↦
    antitoneOn_rfDistCCDF net hpos (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 h12)
  have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨r, rfl⟩; exact (rfDistCCDF_pos net _).le⟩
  have htend_ccdf : Tendsto (rfDistCCDF net) atTop (𝓝 (rfDistCCDFInf net)) :=
    (tendsto_atTop_ciInf hg_anti hg_bdd).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by simp [g, max_eq_left hr])
  have htend_int : Tendsto (fun b : ℝ ↦ ∫ ρ in a..b, rfDistPDF net ρ) atTop
      (𝓝 (∫ ρ in Ioi a, rfDistPDF net ρ)) :=
    intervalIntegral_tendsto_integral_Ioi a
      ((integrableOn_rfDistPDF_Ioi net hpos).mono_set (Ioi_subset_Ioi ha)) tendsto_id
  have htend_sub : Tendsto (fun b : ℝ ↦ ∫ ρ in a..b, rfDistPDF net ρ) atTop
      (𝓝 (rfDistCCDF net a - rfDistCCDFInf net)) := by
    have hfun : (fun b : ℝ ↦ ∫ ρ in a..b, rfDistPDF net ρ) =
        fun b : ℝ ↦ rfDistCCDF net a - rfDistCCDF net b := by
      ext b
      exact intervalIntegral_rfDistPDF net hpos a b
    rw [hfun]
    exact tendsto_const_nhds.sub htend_ccdf
  exact tendsto_nhds_unique htend_int htend_sub

private lemma integral_Ioi_thzDistPDF_eq (net : HybridRelayNetwork) (hpos : net.Positive)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Ioi a, thzDistPDF net r = thzDistCCDF net a - thzDistCCDFInf net := by
  let g : ℝ → ℝ := fun r ↦ thzDistCCDF net (max r 0)
  have hg_anti : Antitone g := fun r₁ r₂ h12 ↦
    antitoneOn_thzDistCCDF net hpos (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 h12)
  have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨r, rfl⟩; exact (thzDistCCDF_pos net _).le⟩
  have htend_ccdf : Tendsto (thzDistCCDF net) atTop (𝓝 (thzDistCCDFInf net)) :=
    (tendsto_atTop_ciInf hg_anti hg_bdd).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by simp [g, max_eq_left hr])
  have htend_int : Tendsto (fun b : ℝ ↦ ∫ r in a..b, thzDistPDF net r) atTop
      (𝓝 (∫ r in Ioi a, thzDistPDF net r)) :=
    intervalIntegral_tendsto_integral_Ioi a
      ((integrableOn_thzDistPDF_Ioi net hpos).mono_set (Ioi_subset_Ioi ha)) tendsto_id
  have htend_sub : Tendsto (fun b : ℝ ↦ ∫ r in a..b, thzDistPDF net r) atTop
      (𝓝 (thzDistCCDF net a - thzDistCCDFInf net)) := by
    have hfun : (fun b : ℝ ↦ ∫ r in a..b, thzDistPDF net r) =
        fun b : ℝ ↦ thzDistCCDF net a - thzDistCCDF net b := by
      ext b
      exact intervalIntegral_thzDistPDF net hpos a b
    rw [hfun]
    exact tendsto_const_nhds.sub htend_ccdf
  exact tendsto_nhds_unique htend_int htend_sub

private noncomputable def rR2TExt (net : HybridRelayNetwork) : ℝ ⊕ Unit → ℝ :=
  Sum.elim (fun ρ ↦ if 0 < ρ then rR2T net ρ else 0) (fun _ ↦ 0)

private noncomputable def rT2RExt (net : HybridRelayNetwork) : ℝ ⊕ Unit → ℝ :=
  Sum.elim (fun r ↦ if 0 < r then rT2R net r else 0) (fun _ ↦ 0)

private noncomputable def ofRealExt : ℝ ⊕ Unit → ℝ≥0∞ :=
  Sum.elim (fun r ↦ ENNReal.ofReal r) (fun _ ↦ ⊤)

private lemma measurable_rR2TExt (net : HybridRelayNetwork) (hpos : net.Positive) :
    Measurable (rR2TExt net) := by
  have hmono : Monotone fun ρ : ℝ ↦ if 0 < ρ then rR2T net ρ else 0 := by
    intro r₁ r₂ h12
    by_cases h1 : 0 < r₁
    · have h2 : 0 < r₂ := h1.trans_le h12
      simp only [h1, h2, ↓reduceIte]
      exact (rR2T_strictMonoOn net hpos).monotoneOn h1 h2 h12
    · by_cases h2 : 0 < r₂
      · simp only [h1, h2, ↓reduceIte]
        exact (rR2T_pos net hpos h2).le
      · simp [h1, h2]
  exact Measurable.sumElim hmono.measurable measurable_const

private lemma measurable_rT2RExt (net : HybridRelayNetwork) (hpos : net.Positive) :
    Measurable (rT2RExt net) := by
  have hmono : Monotone fun r : ℝ ↦ if 0 < r then rT2R net r else 0 := by
    intro r₁ r₂ h12
    by_cases h1 : 0 < r₁
    · have h2 : 0 < r₂ := h1.trans_le h12
      simp only [h1, h2, ↓reduceIte]
      exact (rT2R_strictMonoOn net hpos).monotoneOn h1 h2 h12
    · by_cases h2 : 0 < r₂
      · simp only [h1, h2, ↓reduceIte]
        exact (rT2R_pos net hpos h2).le
      · simp [h1, h2]
  exact Measurable.sumElim hmono.measurable measurable_const

private lemma measurable_ofRealExt : Measurable ofRealExt :=
  Measurable.sumElim ENNReal.measurable_ofReal measurable_const

private def extRFAssocSet (net : HybridRelayNetwork) (S : Set ℝ) :
    Set ((ℝ ⊕ Unit) × (ℝ ⊕ Unit)) :=
  {p | p.1 ∈ Sum.inl '' S ∧ ENNReal.ofReal (rR2TExt net p.1) < ofRealExt p.2}

private def extTHzAssocSet (net : HybridRelayNetwork) (S : Set ℝ) :
    Set ((ℝ ⊕ Unit) × (ℝ ⊕ Unit)) :=
  {p | p.2 ∈ Sum.inl '' S ∧ ENNReal.ofReal (rT2RExt net p.2) < ofRealExt p.1}

private lemma measurableSet_inl_image {S : Set ℝ} (hS : MeasurableSet S) (h0 : (0 : ℝ) ∉ S) :
    MeasurableSet (Sum.inl '' S : Set (ℝ ⊕ Unit)) := by
  have heq : (Sum.inl '' S : Set (ℝ ⊕ Unit)) =
      (Sum.elim (fun _ : ℝ ↦ True) (fun _ : Unit ↦ False) ⁻¹' {True}) ∩
        ((Sum.elim id (fun _ : Unit ↦ (0 : ℝ))) ⁻¹' S) := by
    ext x
    cases x with
    | inl r => simp
    | inr u => cases u; simp [h0]
  rw [heq]
  have h1 : MeasurableSet (Sum.elim (fun _ : ℝ ↦ True) (fun _ : Unit ↦ False) ⁻¹' {True}) :=
    (Measurable.sumElim measurable_const measurable_const) (measurableSet_singleton True)
  exact h1.inter ((Measurable.sumElim measurable_id measurable_const) hS)

private lemma measurableSet_singleton_inr :
    MeasurableSet ({Sum.inr ()} : Set (ℝ ⊕ Unit)) := by
  have heq : ({Sum.inr ()} : Set (ℝ ⊕ Unit)) =
      Sum.elim (fun _ : ℝ ↦ False) (fun _ : Unit ↦ True) ⁻¹' {True} := by
    ext x
    cases x with
    | inl r => simp
    | inr u => cases u; simp
  rw [heq]
  exact (Measurable.sumElim measurable_const measurable_const) (measurableSet_singleton True)

private lemma measurableSet_extRFAssocSet (net : HybridRelayNetwork) (hpos : net.Positive)
    {S : Set ℝ} (hS : MeasurableSet S) (h0 : (0 : ℝ) ∉ S) :
    MeasurableSet (extRFAssocSet net S) := by
  have h1 : MeasurableSet {p : (ℝ ⊕ Unit) × (ℝ ⊕ Unit) | p.1 ∈ Sum.inl '' S} :=
    (measurableSet_inl_image hS h0).preimage measurable_fst
  have h2 : MeasurableSet
      {p : (ℝ ⊕ Unit) × (ℝ ⊕ Unit) | ENNReal.ofReal (rR2TExt net p.1) < ofRealExt p.2} :=
    measurableSet_lt
      ((ENNReal.measurable_ofReal.comp (measurable_rR2TExt net hpos)).comp measurable_fst)
      (measurable_ofRealExt.comp measurable_snd)
  exact h1.inter h2

private lemma measurableSet_extTHzAssocSet (net : HybridRelayNetwork) (hpos : net.Positive)
    {S : Set ℝ} (hS : MeasurableSet S) (h0 : (0 : ℝ) ∉ S) :
    MeasurableSet (extTHzAssocSet net S) := by
  have h1 : MeasurableSet {p : (ℝ ⊕ Unit) × (ℝ ⊕ Unit) | p.2 ∈ Sum.inl '' S} :=
    (measurableSet_inl_image hS h0).preimage measurable_snd
  have h2 : MeasurableSet
      {p : (ℝ ⊕ Unit) × (ℝ ⊕ Unit) | ENNReal.ofReal (rT2RExt net p.2) < ofRealExt p.1} :=
    measurableSet_lt
      ((ENNReal.measurable_ofReal.comp (measurable_rT2RExt net hpos)).comp measurable_snd)
      (measurable_ofRealExt.comp measurable_fst)
  exact h1.inter h2

private lemma disjoint_extAssocSet (net : HybridRelayNetwork) (hpos : net.Positive)
    {S₁ S₂ : Set ℝ} (hS₁ : S₁ ⊆ Ioi 0) (hS₂ : S₂ ⊆ Ioi 0) :
    Disjoint (extRFAssocSet net S₁) (extTHzAssocSet net S₂) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨ρ, hρS, rfl⟩, hlt1⟩ ⟨⟨r, hrS, rfl⟩, hlt2⟩
  have hρ : 0 < ρ := hS₁ hρS
  have hr : 0 < r := hS₂ hrS
  simp only [rR2TExt, rT2RExt, ofRealExt, Sum.elim_inl, hρ, hr, ↓reduceIte] at hlt1 hlt2
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (rR2T_pos net hpos hρ).le] at hlt1
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (rT2R_pos net hpos hr).le] at hlt2
  have hmono := (rR2T_strictMonoOn net hpos) (rT2R_pos net hpos hr) hρ hlt2
  rw [rR2T_rT2R net hpos hr] at hmono
  linarith

private lemma preimage_extRFAssocSet (net : HybridRelayNetwork) (hpos : net.Positive)
    {S : Set ℝ} {ρ : ℝ} (hρS : ρ ∈ S) (hρ : 0 < ρ) :
    Prod.mk (Sum.inl ρ) ⁻¹' extRFAssocSet net S =
      (Sum.inl '' Ioi (rR2T net ρ)) ∪ {Sum.inr ()} := by
  ext y
  cases y with
  | inl r =>
    simp only [extRFAssocSet, mem_preimage, mem_ofPred_eq, mem_image, Sum.inl.injEq,
      exists_eq_right, hρS, true_and, rR2TExt, ofRealExt, Sum.elim_inl, hρ, ↓reduceIte,
      mem_union, mem_Ioi, mem_singleton_iff, reduceCtorEq, or_false]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (rR2T_pos net hpos hρ).le
  | inr u =>
    cases u
    simp only [extRFAssocSet, mem_preimage, mem_ofPred_eq, mem_image, Sum.inl.injEq,
      exists_eq_right, hρS, true_and, rR2TExt, ofRealExt, Sum.elim_inl, Sum.elim_inr, hρ,
      ↓reduceIte, ENNReal.ofReal_lt_top, mem_union, reduceCtorEq, and_false, exists_false,
      mem_singleton_iff, or_true]

private lemma preimage_extTHzAssocSet (net : HybridRelayNetwork) (hpos : net.Positive)
    {S : Set ℝ} {r : ℝ} (hrS : r ∈ S) (hr : 0 < r) :
    (fun x ↦ (x, Sum.inl r)) ⁻¹' extTHzAssocSet net S =
      (Sum.inl '' Ioi (rT2R net r)) ∪ {Sum.inr ()} := by
  ext x
  cases x with
  | inl ρ =>
    simp only [extTHzAssocSet, mem_preimage, mem_ofPred_eq, mem_image, Sum.inl.injEq,
      exists_eq_right, hrS, true_and, rT2RExt, ofRealExt, Sum.elim_inl, hr, ↓reduceIte,
      mem_union, mem_Ioi, mem_singleton_iff, reduceCtorEq, or_false]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (rT2R_pos net hpos hr).le
  | inr u =>
    cases u
    simp only [extTHzAssocSet, mem_preimage, mem_ofPred_eq, mem_image, Sum.inl.injEq,
      exists_eq_right, hrS, true_and, rT2RExt, ofRealExt, Sum.elim_inl, Sum.elim_inr, hr,
      ↓reduceIte, ENNReal.ofReal_lt_top, mem_union, reduceCtorEq, and_false, exists_false,
      mem_singleton_iff, or_true]

private noncomputable def completeMeasure (ν : Measure ℝ) (w : ℝ≥0∞) : Measure (ℝ ⊕ Unit) :=
  ν.map Sum.inl + w • Measure.dirac (Sum.inr ())

private lemma completeMeasure_univ (ν : Measure ℝ) (w : ℝ≥0∞) :
    completeMeasure ν w Set.univ = ν Set.univ + w := by
  simp [completeMeasure, Measure.map_apply measurable_inl MeasurableSet.univ]

private lemma completeMeasure_tail_union_inr (ν : Measure ℝ) (w : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    completeMeasure ν w ((Sum.inl '' Ioi a) ∪ {Sum.inr ()}) = ν (Ioi a) + w := by
  have hdisj : Disjoint (Sum.inl '' Ioi a) ({Sum.inr ()} : Set (ℝ ⊕ Unit)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ h
    simp at h
  have hsing : MeasurableSet ({Sum.inr ()} : Set (ℝ ⊕ Unit)) := measurableSet_singleton_inr
  have himg : MeasurableSet (Sum.inl '' Ioi a : Set (ℝ ⊕ Unit)) :=
    measurableSet_inl_image measurableSet_Ioi (not_lt.mpr ha)
  rw [completeMeasure, add_apply, measure_union hdisj hsing,
    measure_union hdisj hsing, Measure.map_apply measurable_inl himg,
    Set.preimage_image_eq _ Sum.inl_injective,
    Measure.map_apply measurable_inl hsing, smul_apply, smul_apply,
    Measure.dirac_apply' _ hsing, Measure.dirac_apply' _ himg]
  have hpre_inr : (Sum.inl ⁻¹' ({Sum.inr ()} : Set (ℝ ⊕ Unit))) = ∅ := by ext; simp
  have hnot_inr : (Sum.inr () : ℝ ⊕ Unit) ∉ Sum.inl '' Ioi a := by simp
  simp [hpre_inr, hnot_inr]

private lemma setLIntegral_le_lintegral_completeMeasure (ν : Measure ℝ) (w : ℝ≥0∞)
    (S : Set ℝ) {h : ℝ ⊕ Unit → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ ρ in S, h (Sum.inl ρ) ∂ν) ≤ ∫⁻ x, h x ∂completeMeasure ν w := by
  calc (∫⁻ ρ in S, h (Sum.inl ρ) ∂ν)
      ≤ ∫⁻ ρ, h (Sum.inl ρ) ∂ν := setLIntegral_le_lintegral S _
    _ = ∫⁻ x, h x ∂(ν.map Sum.inl) := (lintegral_map hh measurable_inl).symm
    _ ≤ ∫⁻ x, h x ∂completeMeasure ν w := by
        simp only [completeMeasure, lintegral_add_measure]
        exact le_self_add

/-- Nonnegativity `0 ≤ hrsCoverageWholePlane net`. -/
theorem hrsCoverageWholePlane_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) :
    0 ≤ hrsCoverageWholePlane net := by
  rw [hrsCoverageWholePlane_def]
  refine add_nonneg (setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦ ?_)
    (setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦ ?_)
  · exact mul_nonneg (mul_nonneg (rfDistPDF_nonneg net hpos hρ.le)
      (rfLinkSuccessProb_nonneg net ρ)) (rfAssocProb_nonneg net hpos ρ)
  · exact mul_nonneg (mul_nonneg (thzDistPDF_nonneg net hpos hρ.le)
      (thzAssocProb_nonneg net hpos ρ)) (thzLinkSuccessProb_nonneg net ρ)

/-- Unit upper bound `hrsCoverageWholePlane net ≤ 1`. -/
theorem hrsCoverageWholePlane_le_one (net : HybridRelayNetwork) (hpos : net.Positive) :
    hrsCoverageWholePlane net ≤ 1 := by
  let ν₁ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
    fun ρ ↦ ENNReal.ofReal (rfDistPDF net ρ)
  let ν₂ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
    fun r ↦ ENNReal.ofReal (thzDistPDF net r)
  let μ₁ : Measure (ℝ ⊕ Unit) := completeMeasure ν₁ (ENNReal.ofReal (rfDistCCDFInf net))
  let μ₂ : Measure (ℝ ⊕ Unit) := completeMeasure ν₂ (ENNReal.ofReal (thzDistCCDFInf net))
  have h0_rf : rfDistCCDFInf net ≤ 1 := by
    simpa [rfDistCCDF_zero] using rfDistCCDFInf_le net le_rfl
  have h0_thz : thzDistCCDFInf net ≤ 1 := by
    simpa [thzDistCCDF_zero] using thzDistCCDFInf_le net le_rfl
  have hν₁_univ : ν₁ Set.univ = ENNReal.ofReal (1 - rfDistCCDFInf net) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rfDistPDF_Ioi net hpos)
        (ae_restrict_mem measurableSet_Ioi |>.mono fun _ hρ ↦ rfDistPDF_nonneg net hpos hρ.le),
      integral_Ioi_rfDistPDF_eq net hpos le_rfl, rfDistCCDF_zero]
  have hν₂_univ : ν₂ Set.univ = ENNReal.ofReal (1 - thzDistCCDFInf net) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_thzDistPDF_Ioi net hpos)
        (ae_restrict_mem measurableSet_Ioi |>.mono fun _ hr ↦ thzDistPDF_nonneg net hpos hr.le),
      integral_Ioi_thzDistPDF_eq net hpos le_rfl, thzDistCCDF_zero]
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    rw [completeMeasure_univ, hν₁_univ,
      ← ENNReal.ofReal_add (sub_nonneg.mpr h0_rf) (rfDistCCDFInf_nonneg net),
      sub_add_cancel, ENNReal.ofReal_one]
  have hμ₂_univ : μ₂ Set.univ = 1 := by
    rw [completeMeasure_univ, hν₂_univ,
      ← ENNReal.ofReal_add (sub_nonneg.mpr h0_thz) (thzDistCCDFInf_nonneg net),
      sub_add_cancel, ENNReal.ofReal_one]
  have _ : IsFiniteMeasure μ₁ := ⟨hμ₁_univ ▸ ENNReal.one_lt_top⟩
  have _ : IsFiniteMeasure μ₂ := ⟨hμ₂_univ ▸ ENNReal.one_lt_top⟩
  let A₁ := extRFAssocSet net (Ioi 0)
  let A₂ := extTHzAssocSet net (Ioi 0)
  have hA₁_m : MeasurableSet A₁ :=
    measurableSet_extRFAssocSet net hpos measurableSet_Ioi (lt_irrefl 0)
  have hA₂_m : MeasurableSet A₂ :=
    measurableSet_extTHzAssocSet net hpos measurableSet_Ioi (lt_irrefl 0)
  have hprod_le : (μ₁.prod μ₂) A₁ + (μ₁.prod μ₂) A₂ ≤ 1 := by
    rw [← measure_union (disjoint_extAssocSet net hpos Subset.rfl Subset.rfl) hA₂_m]
    calc (μ₁.prod μ₂) (A₁ ∪ A₂) ≤ (μ₁.prod μ₂) Set.univ := measure_mono (subset_univ _)
      _ = μ₁ Set.univ * μ₂ Set.univ := by rw [← univ_prod_univ, Measure.prod_prod]
      _ = 1 := by rw [hμ₁_univ, hμ₂_univ, mul_one]
  have h1_bound : ENNReal.ofReal (∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfAssocProb net ρ) ≤
      (μ₁.prod μ₂) A₁ := by
    have hint1 : IntegrableOn (fun ρ ↦ rfDistPDF net ρ * rfAssocProb net ρ) (Ioi 0) := by
      have heq : (fun ρ ↦ rfDistPDF net ρ * rfAssocProb net ρ) =
          fun ρ ↦ rfAssocProb net ρ * rfDistPDF net ρ := by ext ρ; ring
      rw [heq]
      refine (integrableOn_rfDistPDF_Ioi net hpos).bdd_mul (c := 1)
        ((continuousOn_rfAssocProb net hpos).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      rw [Real.norm_of_nonneg (rfAssocProb_nonneg net hpos ρ)]
      exact rfAssocProb_le_one net hpos hρ.out
    rw [ofReal_integral_eq_lintegral_ofReal hint1
      (ae_restrict_mem measurableSet_Ioi |>.mono fun ρ hρ ↦
        mul_nonneg (rfDistPDF_nonneg net hpos hρ.le) (rfAssocProb_nonneg net hpos ρ)),
      Measure.prod_apply hA₁_m]
    refine (setLIntegral_le_lintegral_completeMeasure ν₁ (ENNReal.ofReal (rfDistCCDFInf net))
      (Ioi 0) (measurable_measure_prodMk_left hA₁_m)).trans' ?_
    dsimp only [ν₁]
    rw [← lintegral_indicator measurableSet_Ioi (f := fun ρ ↦ μ₂ (Prod.mk (Sum.inl ρ) ⁻¹' A₁)),
      lintegral_withDensity_eq_lintegral_mul _ (f := fun ρ ↦ ENNReal.ofReal (rfDistPDF net ρ))
        (g := (Ioi 0).indicator fun ρ ↦ μ₂ (Prod.mk (Sum.inl ρ) ⁻¹' A₁))
        (ENNReal.measurable_ofReal.comp (continuous_rfDistPDF net hpos).measurable)
        (((measurable_measure_prodMk_left hA₁_m).comp measurable_inl).indicator measurableSet_Ioi)]
    refine setLIntegral_mono' measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    simp only [Pi.mul_apply, indicator_of_mem hρ]
    rw [ENNReal.ofReal_mul (rfDistPDF_nonneg net hpos hρ_pos.le)]
    refine mul_le_mul_right ?_ _
    rw [preimage_extRFAssocSet net hpos hρ hρ_pos,
      completeMeasure_tail_union_inr _ _ (rR2T_pos net hpos hρ_pos).le,
      withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (rR2T_pos net hpos hρ_pos).le),
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_thzDistPDF_Ioi net hpos).mono_set
          (Ioi_subset_Ioi (rR2T_pos net hpos hρ_pos).le))
        (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦
          thzDistPDF_nonneg net hpos ((rR2T_pos net hpos hρ_pos).trans hr).le),
      integral_Ioi_thzDistPDF_eq net hpos (rR2T_pos net hpos hρ_pos).le,
      ← ENNReal.ofReal_add
        (sub_nonneg.mpr (thzDistCCDFInf_le net (rR2T_pos net hpos hρ_pos).le))
        (thzDistCCDFInf_nonneg net),
      sub_add_cancel, rfAssocProb_eq_thzDistCCDF net hpos]
  have h2_bound : ENNReal.ofReal (∫ r in Ioi (0 : ℝ), thzDistPDF net r * thzAssocProb net r) ≤
      (μ₁.prod μ₂) A₂ := by
    have hint2 : IntegrableOn (fun r ↦ thzDistPDF net r * thzAssocProb net r) (Ioi 0) := by
      have heq : (fun r ↦ thzDistPDF net r * thzAssocProb net r) =
          fun r ↦ thzAssocProb net r * thzDistPDF net r := by ext r; ring
      rw [heq]
      refine (integrableOn_thzDistPDF_Ioi net hpos).bdd_mul (c := 1)
        ((continuousOn_thzAssocProb net hpos).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (thzAssocProb_nonneg net hpos r)]
      exact thzAssocProb_le_one net hpos hr.out
    rw [ofReal_integral_eq_lintegral_ofReal hint2
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦
        mul_nonneg (thzDistPDF_nonneg net hpos hr.le) (thzAssocProb_nonneg net hpos r)),
      Measure.prod_apply_symm hA₂_m]
    refine (setLIntegral_le_lintegral_completeMeasure ν₂ (ENNReal.ofReal (thzDistCCDFInf net))
      (Ioi 0) (measurable_measure_prodMk_right hA₂_m)).trans' ?_
    dsimp only [ν₂]
    rw [← lintegral_indicator measurableSet_Ioi
        (f := fun r ↦ μ₁ ((fun x ↦ (x, Sum.inl r)) ⁻¹' A₂)),
      lintegral_withDensity_eq_lintegral_mul _ (f := fun r ↦ ENNReal.ofReal (thzDistPDF net r))
        (g := (Ioi 0).indicator fun r ↦ μ₁ ((fun x ↦ (x, Sum.inl r)) ⁻¹' A₂))
        (ENNReal.measurable_ofReal.comp (continuous_thzDistPDF net hpos).measurable)
        (((measurable_measure_prodMk_right hA₂_m).comp measurable_inl).indicator
          measurableSet_Ioi)]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    simp only [Pi.mul_apply, indicator_of_mem hr]
    rw [ENNReal.ofReal_mul (thzDistPDF_nonneg net hpos hr_pos.le)]
    refine mul_le_mul_right ?_ _
    rw [preimage_extTHzAssocSet net hpos hr hr_pos,
      completeMeasure_tail_union_inr _ _ (rT2R_pos net hpos hr_pos).le,
      withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (rT2R_pos net hpos hr_pos).le),
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_rfDistPDF_Ioi net hpos).mono_set
          (Ioi_subset_Ioi (rT2R_pos net hpos hr_pos).le))
        (ae_restrict_mem measurableSet_Ioi |>.mono fun ρ hρ ↦
          rfDistPDF_nonneg net hpos ((rT2R_pos net hpos hr_pos).trans hρ).le),
      integral_Ioi_rfDistPDF_eq net hpos (rT2R_pos net hpos hr_pos).le,
      ← ENNReal.ofReal_add
        (sub_nonneg.mpr (rfDistCCDFInf_le net (rT2R_pos net hpos hr_pos).le))
        (rfDistCCDFInf_nonneg net),
      sub_add_cancel, thzAssocProb_eq_rfDistCCDF net hpos]
  have hsum_nn1 : 0 ≤ ∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfAssocProb net ρ :=
    setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦
      mul_nonneg (rfDistPDF_nonneg net hpos hρ.le) (rfAssocProb_nonneg net hpos ρ)
  have hsum_nn2 : 0 ≤ ∫ r in Ioi (0 : ℝ), thzDistPDF net r * thzAssocProb net r :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (thzDistPDF_nonneg net hpos hr.le) (thzAssocProb_nonneg net hpos r)
  have hsum_le1 : (∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfAssocProb net ρ) +
      (∫ r in Ioi (0 : ℝ), thzDistPDF net r * thzAssocProb net r) ≤ 1 := by
    rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_add hsum_nn1 hsum_nn2]
    exact (add_le_add h1_bound h2_bound).trans hprod_le
  have hint_rf_le : (∫ ρ in Ioi (0 : ℝ),
      rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) ≤
      ∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfAssocProb net ρ := by
    have hint1 : IntegrableOn (fun ρ ↦ rfDistPDF net ρ * rfAssocProb net ρ) (Ioi 0) := by
      have heq : (fun ρ ↦ rfDistPDF net ρ * rfAssocProb net ρ) =
          fun ρ ↦ rfAssocProb net ρ * rfDistPDF net ρ := by ext ρ; ring
      rw [heq]
      refine (integrableOn_rfDistPDF_Ioi net hpos).bdd_mul (c := 1)
        ((continuousOn_rfAssocProb net hpos).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      rw [Real.norm_of_nonneg (rfAssocProb_nonneg net hpos ρ)]
      exact rfAssocProb_le_one net hpos hρ.out
    refine setIntegral_mono_on (integrableOn_rfCoverageBranch_Ioi net hpos) hint1
      measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    calc rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ
        = (rfDistPDF net ρ * rfAssocProb net ρ) * rfLinkSuccessProb net ρ := by ring
      _ ≤ (rfDistPDF net ρ * rfAssocProb net ρ) * 1 :=
          mul_le_mul_of_nonneg_left (rfLinkSuccessProb_le_one net hpos hρ_pos.le)
            (mul_nonneg (rfDistPDF_nonneg net hpos hρ_pos.le) (rfAssocProb_nonneg net hpos ρ))
      _ = rfDistPDF net ρ * rfAssocProb net ρ := mul_one _
  have hint_thz_le : (∫ r in Ioi (0 : ℝ),
      thzDistPDF net r * thzAssocProb net r * thzLinkSuccessProb net r) ≤
      ∫ r in Ioi (0 : ℝ), thzDistPDF net r * thzAssocProb net r := by
    have hint2 : IntegrableOn (fun r ↦ thzDistPDF net r * thzAssocProb net r) (Ioi 0) := by
      have heq : (fun r ↦ thzDistPDF net r * thzAssocProb net r) =
          fun r ↦ thzAssocProb net r * thzDistPDF net r := by ext r; ring
      rw [heq]
      refine (integrableOn_thzDistPDF_Ioi net hpos).bdd_mul (c := 1)
        ((continuousOn_thzAssocProb net hpos).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (thzAssocProb_nonneg net hpos r)]
      exact thzAssocProb_le_one net hpos hr.out
    refine setIntegral_mono_on (integrableOn_thzCoverageBranch_Ioi net hpos) hint2
      measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    exact mul_le_of_le_one_right
      (mul_nonneg (thzDistPDF_nonneg net hpos hr_pos.le) (thzAssocProb_nonneg net hpos r))
      (thzLinkSuccessProb_le_one net r)
  rw [hrsCoverageWholePlane_def]
  linarith

/-- Nonnegativity `0 ≤ hrsCoverageDisc net`. -/
theorem hrsCoverageDisc_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) :
    0 ≤ hrsCoverageDisc net := by
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  rw [hrsCoverageDisc_def]
  refine add_nonneg (intervalIntegral.integral_nonneg hrC.le fun ρ hρ ↦ ?_)
    (intervalIntegral.integral_nonneg hrC.le fun ρ hρ ↦ ?_)
  · exact mul_nonneg (mul_nonneg (rfDistPDF_nonneg net hpos hρ.1)
      (rfLinkSuccessProb_nonneg net ρ)) (rfAssocProbDisc_nonneg net hpos ρ)
  · exact mul_nonneg (mul_nonneg (thzDistPDF_nonneg net hpos hρ.1)
      (thzAssocProbDisc_nonneg net hpos ρ)) (thzLinkSuccessProb_nonneg net ρ)

private lemma integrableOn_rfDistPDF_mul_rfAssocProbDisc_Ioc (net : HybridRelayNetwork)
    (hpos : net.Positive) :
    IntegrableOn (fun ρ ↦ rfDistPDF net ρ * rfAssocProbDisc net ρ) (Ioc 0 net.rC) := by
  have heq : (fun ρ ↦ rfDistPDF net ρ * rfAssocProbDisc net ρ) =
      fun ρ ↦ rfAssocProbDisc net ρ * rfDistPDF net ρ := by ext ρ; ring
  rw [heq]
  exact ((integrableOn_rfDistPDF_Ioi net hpos).mono_set Ioc_subset_Ioi_self).bdd_mul (c := 1)
    ((continuousOn_rfAssocProbDisc net hpos).mono Ioc_subset_Ioi_self
      |>.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_mem measurableSet_Ioc |>.mono fun ρ hρ ↦ by
      rw [Real.norm_of_nonneg (rfAssocProbDisc_nonneg net hpos ρ)]
      exact rfAssocProbDisc_le_one net hpos hρ.1)

private lemma integrableOn_thzDistPDF_mul_thzAssocProbDisc_Ioc (net : HybridRelayNetwork)
    (hpos : net.Positive) :
    IntegrableOn (fun r ↦ thzDistPDF net r * thzAssocProbDisc net r) (Ioc 0 net.rC) := by
  have heq : (fun r ↦ thzDistPDF net r * thzAssocProbDisc net r) =
      fun r ↦ thzAssocProbDisc net r * thzDistPDF net r := by ext r; ring
  rw [heq]
  exact ((integrableOn_thzDistPDF_Ioi net hpos).mono_set Ioc_subset_Ioi_self).bdd_mul (c := 1)
    ((continuousOn_thzAssocProbDisc net hpos).mono Ioc_subset_Ioi_self
      |>.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦ by
      rw [Real.norm_of_nonneg (thzAssocProbDisc_nonneg net hpos r)]
      exact thzAssocProbDisc_le_one net hpos hr.1)

/-- Unit upper bound `hrsCoverageDisc net ≤ 1`. -/
theorem hrsCoverageDisc_le_one (net : HybridRelayNetwork) (hpos : net.Positive) :
    hrsCoverageDisc net ≤ 1 := by
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  let ν₁ : Measure ℝ := (volume.restrict (Ioc 0 net.rC)).withDensity
    fun ρ ↦ ENNReal.ofReal (rfDistPDF net ρ)
  let ν₂ : Measure ℝ := (volume.restrict (Ioc 0 net.rC)).withDensity
    fun r ↦ ENNReal.ofReal (thzDistPDF net r)
  let μ₁ : Measure (ℝ ⊕ Unit) := completeMeasure ν₁ (ENNReal.ofReal (rfDistCCDF net net.rC))
  let μ₂ : Measure (ℝ ⊕ Unit) := completeMeasure ν₂ (ENNReal.ofReal (thzDistCCDF net net.rC))
  have hν₁_univ : ν₁ Set.univ = ENNReal.ofReal (1 - rfDistCCDF net net.rC) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((continuous_rfDistPDF net hpos).integrableOn_Ioc)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun _ hρ ↦ rfDistPDF_nonneg net hpos hρ.1.le),
      ← intervalIntegral.integral_of_le hrC.le,
      intervalIntegral_rfDistPDF_zero net hpos net.rC]
  have hν₂_univ : ν₂ Set.univ = ENNReal.ofReal (1 - thzDistCCDF net net.rC) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((continuous_thzDistPDF net hpos).integrableOn_Ioc)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun _ hr ↦ thzDistPDF_nonneg net hpos hr.1.le),
      ← intervalIntegral.integral_of_le hrC.le,
      intervalIntegral_thzDistPDF_zero net hpos net.rC]
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    rw [completeMeasure_univ, hν₁_univ,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (rfDistCCDF_le_one net hpos hrC.le))
        (rfDistCCDF_pos net net.rC).le, sub_add_cancel, ENNReal.ofReal_one]
  have hμ₂_univ : μ₂ Set.univ = 1 := by
    rw [completeMeasure_univ, hν₂_univ,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (thzDistCCDF_le_one net hpos hrC.le))
        (thzDistCCDF_pos net net.rC).le, sub_add_cancel, ENNReal.ofReal_one]
  have _ : IsFiniteMeasure μ₁ := ⟨hμ₁_univ ▸ ENNReal.one_lt_top⟩
  have _ : IsFiniteMeasure μ₂ := ⟨hμ₂_univ ▸ ENNReal.one_lt_top⟩
  let A₁ := extRFAssocSet net (Ioc 0 net.rC)
  let A₂ := extTHzAssocSet net (Ioc 0 net.rC)
  have hA₁_m : MeasurableSet A₁ :=
    measurableSet_extRFAssocSet net hpos measurableSet_Ioc (by simp)
  have hA₂_m : MeasurableSet A₂ :=
    measurableSet_extTHzAssocSet net hpos measurableSet_Ioc (by simp)
  have hprod_le : (μ₁.prod μ₂) A₁ + (μ₁.prod μ₂) A₂ ≤ 1 := by
    rw [← measure_union
      (disjoint_extAssocSet net hpos Ioc_subset_Ioi_self Ioc_subset_Ioi_self) hA₂_m]
    calc (μ₁.prod μ₂) (A₁ ∪ A₂) ≤ (μ₁.prod μ₂) Set.univ := measure_mono (subset_univ _)
      _ = μ₁ Set.univ * μ₂ Set.univ := by rw [← univ_prod_univ, Measure.prod_prod]
      _ = 1 := by rw [hμ₁_univ, hμ₂_univ, mul_one]
  have h1_bound : ENNReal.ofReal (∫ ρ in (0 : ℝ)..net.rC,
      rfDistPDF net ρ * rfAssocProbDisc net ρ) ≤ (μ₁.prod μ₂) A₁ := by
    rw [intervalIntegral.integral_of_le hrC.le,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_rfDistPDF_mul_rfAssocProbDisc_Ioc net hpos)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun ρ hρ ↦
          mul_nonneg (rfDistPDF_nonneg net hpos hρ.1.le) (rfAssocProbDisc_nonneg net hpos ρ)),
      Measure.prod_apply hA₁_m]
    refine (setLIntegral_le_lintegral_completeMeasure ν₁ (ENNReal.ofReal (rfDistCCDF net net.rC))
      (Ioc 0 net.rC) (measurable_measure_prodMk_left hA₁_m)).trans' ?_
    dsimp only [ν₁]
    rw [← lintegral_indicator measurableSet_Ioc (f := fun ρ ↦ μ₂ (Prod.mk (Sum.inl ρ) ⁻¹' A₁)),
      lintegral_withDensity_eq_lintegral_mul _ (f := fun ρ ↦ ENNReal.ofReal (rfDistPDF net ρ))
        (g := (Ioc 0 net.rC).indicator fun ρ ↦ μ₂ (Prod.mk (Sum.inl ρ) ⁻¹' A₁))
        (ENNReal.measurable_ofReal.comp (continuous_rfDistPDF net hpos).measurable)
        (((measurable_measure_prodMk_left hA₁_m).comp measurable_inl).indicator measurableSet_Ioc)]
    refine setLIntegral_mono' measurableSet_Ioc fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ.1
    simp only [Pi.mul_apply, indicator_of_mem hρ]
    rw [ENNReal.ofReal_mul (rfDistPDF_nonneg net hpos hρ_pos.le)]
    refine mul_le_mul_right ?_ _
    rw [preimage_extRFAssocSet net hpos hρ hρ_pos,
      completeMeasure_tail_union_inr _ _ (rR2T_pos net hpos hρ_pos).le,
      withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, rfAssocProbDisc_eq_thzDistCCDF net hpos]
    by_cases hlt : rR2T net ρ < net.rC
    · have hinter : Ioi (rR2T net ρ) ∩ Ioc 0 net.rC = Ioc (rR2T net ρ) net.rC := by
        ext r
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, (rR2T_pos net hpos hρ_pos).trans h1, h2⟩⟩
      rw [hinter,
        ← ofReal_integral_eq_lintegral_ofReal
          ((continuous_thzDistPDF net hpos).integrableOn_Ioc)
          (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦
            thzDistPDF_nonneg net hpos ((rR2T_pos net hpos hρ_pos).trans hr.1).le),
        ← intervalIntegral.integral_of_le hlt.le,
        intervalIntegral_thzDistPDF net hpos (rR2T net ρ) net.rC,
        min_eq_left hlt.le,
        ← ENNReal.ofReal_add
          (sub_nonneg.mpr ((antitoneOn_thzDistCCDF net hpos) (rR2T_pos net hpos hρ_pos).le
            hrC.le hlt.le))
          (thzDistCCDF_pos net net.rC).le,
        sub_add_cancel]
    · push Not at hlt
      have hemp : Ioi (rR2T net ρ) ∩ Ioc 0 net.rC = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro h1 _ h2
        linarith
      rw [hemp, setLIntegral_empty, zero_add, min_eq_right hlt]
  have h2_bound : ENNReal.ofReal (∫ r in (0 : ℝ)..net.rC,
      thzDistPDF net r * thzAssocProbDisc net r) ≤ (μ₁.prod μ₂) A₂ := by
    rw [intervalIntegral.integral_of_le hrC.le,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_thzDistPDF_mul_thzAssocProbDisc_Ioc net hpos)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦
          mul_nonneg (thzDistPDF_nonneg net hpos hr.1.le) (thzAssocProbDisc_nonneg net hpos r)),
      Measure.prod_apply_symm hA₂_m]
    refine (setLIntegral_le_lintegral_completeMeasure ν₂ (ENNReal.ofReal (thzDistCCDF net net.rC))
      (Ioc 0 net.rC) (measurable_measure_prodMk_right hA₂_m)).trans' ?_
    dsimp only [ν₂]
    rw [← lintegral_indicator measurableSet_Ioc
        (f := fun r ↦ μ₁ ((fun x ↦ (x, Sum.inl r)) ⁻¹' A₂)),
      lintegral_withDensity_eq_lintegral_mul _ (f := fun r ↦ ENNReal.ofReal (thzDistPDF net r))
        (g := (Ioc 0 net.rC).indicator fun r ↦ μ₁ ((fun x ↦ (x, Sum.inl r)) ⁻¹' A₂))
        (ENNReal.measurable_ofReal.comp (continuous_thzDistPDF net hpos).measurable)
        (((measurable_measure_prodMk_right hA₂_m).comp measurable_inl).indicator
          measurableSet_Ioc)]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
    have hr_pos : 0 < r := hr.1
    simp only [Pi.mul_apply, indicator_of_mem hr]
    rw [ENNReal.ofReal_mul (thzDistPDF_nonneg net hpos hr_pos.le)]
    refine mul_le_mul_right ?_ _
    rw [preimage_extTHzAssocSet net hpos hr hr_pos,
      completeMeasure_tail_union_inr _ _ (rT2R_pos net hpos hr_pos).le,
      withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, thzAssocProbDisc_eq_rfDistCCDF net hpos]
    by_cases hlt : rT2R net r < net.rC
    · have hinter : Ioi (rT2R net r) ∩ Ioc 0 net.rC = Ioc (rT2R net r) net.rC := by
        ext ρ
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, (rT2R_pos net hpos hr_pos).trans h1, h2⟩⟩
      rw [hinter,
        ← ofReal_integral_eq_lintegral_ofReal
          ((continuous_rfDistPDF net hpos).integrableOn_Ioc)
          (ae_restrict_mem measurableSet_Ioc |>.mono fun ρ hρ ↦
            rfDistPDF_nonneg net hpos ((rT2R_pos net hpos hr_pos).trans hρ.1).le),
        ← intervalIntegral.integral_of_le hlt.le,
        intervalIntegral_rfDistPDF net hpos (rT2R net r) net.rC,
        min_eq_left hlt.le,
        ← ENNReal.ofReal_add
          (sub_nonneg.mpr ((antitoneOn_rfDistCCDF net hpos) (rT2R_pos net hpos hr_pos).le
            hrC.le hlt.le))
          (rfDistCCDF_pos net net.rC).le,
        sub_add_cancel]
    · push Not at hlt
      have hemp : Ioi (rT2R net r) ∩ Ioc 0 net.rC = ∅ := by
        ext ρ
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro h1 _ h2
        linarith
      rw [hemp, setLIntegral_empty, zero_add, min_eq_right hlt]
  have hsum_nn1 : 0 ≤ ∫ ρ in (0 : ℝ)..net.rC, rfDistPDF net ρ * rfAssocProbDisc net ρ :=
    intervalIntegral.integral_nonneg hrC.le fun ρ hρ ↦
      mul_nonneg (rfDistPDF_nonneg net hpos hρ.1) (rfAssocProbDisc_nonneg net hpos ρ)
  have hsum_nn2 : 0 ≤ ∫ r in (0 : ℝ)..net.rC, thzDistPDF net r * thzAssocProbDisc net r :=
    intervalIntegral.integral_nonneg hrC.le fun r hr ↦
      mul_nonneg (thzDistPDF_nonneg net hpos hr.1) (thzAssocProbDisc_nonneg net hpos r)
  have hsum_le1 : (∫ ρ in (0 : ℝ)..net.rC, rfDistPDF net ρ * rfAssocProbDisc net ρ) +
      (∫ r in (0 : ℝ)..net.rC, thzDistPDF net r * thzAssocProbDisc net r) ≤ 1 := by
    rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_add hsum_nn1 hsum_nn2]
    exact (add_le_add h1_bound h2_bound).trans hprod_le
  have hint_rf_le : (∫ ρ in (0 : ℝ)..net.rC,
      rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ) ≤
      ∫ ρ in (0 : ℝ)..net.rC, rfDistPDF net ρ * rfAssocProbDisc net ρ := by
    refine intervalIntegral.integral_mono_on hrC.le
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrC.le |>.mpr
        ((integrableOn_rfCoverageDiscBranch_Ioi net hpos).mono_set Ioc_subset_Ioi_self))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrC.le |>.mpr
        (integrableOn_rfDistPDF_mul_rfAssocProbDisc_Ioc net hpos))
      fun ρ hρ ↦ ?_
    calc rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ
        = (rfDistPDF net ρ * rfAssocProbDisc net ρ) * rfLinkSuccessProb net ρ := by ring
      _ ≤ (rfDistPDF net ρ * rfAssocProbDisc net ρ) * 1 :=
          mul_le_mul_of_nonneg_left (rfLinkSuccessProb_le_one net hpos hρ.1)
            (mul_nonneg (rfDistPDF_nonneg net hpos hρ.1) (rfAssocProbDisc_nonneg net hpos ρ))
      _ = rfDistPDF net ρ * rfAssocProbDisc net ρ := mul_one _
  have hint_thz_le : (∫ r in (0 : ℝ)..net.rC,
      thzDistPDF net r * thzAssocProbDisc net r * thzLinkSuccessProb net r) ≤
      ∫ r in (0 : ℝ)..net.rC, thzDistPDF net r * thzAssocProbDisc net r := by
    refine intervalIntegral.integral_mono_on hrC.le
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrC.le |>.mpr
        ((integrableOn_thzCoverageDiscBranch_Ioi net hpos).mono_set Ioc_subset_Ioi_self))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrC.le |>.mpr
        (integrableOn_thzDistPDF_mul_thzAssocProbDisc_Ioc net hpos))
      fun r hr ↦ ?_
    exact mul_le_of_le_one_right
      (mul_nonneg (thzDistPDF_nonneg net hpos hr.1) (thzAssocProbDisc_nonneg net hpos r))
      (thzLinkSuccessProb_le_one net r)
  rw [hrsCoverageDisc_def]
  linarith

/-! ### Asymptotic $R_C \to \infty$ limits and $\lambda_Q = 0$ limiting regimes -/

/-- Convergence of the truncated whole-plane integral `hrsCoverageTruncated` to
`hrsCoverageWholePlane` as $R_C \to \infty$. -/
theorem tendsto_hrsCoverageTruncated_atTop (net : HybridRelayNetwork) (hpos : net.Positive) :
    Tendsto (fun R : ℝ ↦ hrsCoverageTruncated { net with rC := R }) atTop
      (𝓝 (hrsCoverageWholePlane net)) := by
  have heq : (fun R : ℝ ↦ hrsCoverageTruncated { net with rC := R }) =
      fun R : ℝ ↦
        (∫ ρ in (0 : ℝ)..R,
            rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) +
          (∫ ρ in (0 : ℝ)..R,
            thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ) := by
    ext R
    simp [hrsCoverageTruncated_def, rfDistPDF_def, rfMeanCount_def, rfDistCCDF_def,
      rfThinnedDensityPolar_def, rfLinkSuccessProb_def, rfAssocProb_def, rR2T_def,
      thzDistPDF_def, thzMeanCount_def, thzDistCCDF_def, thzThinnedDensityPolar_def,
      thzLinkSuccessProb_def, thzAssocProb_def, rT2R_def]
  rw [heq, hrsCoverageWholePlane_def]
  exact (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_rfCoverageBranch_Ioi net hpos) tendsto_id).add
    (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_thzCoverageBranch_Ioi net hpos) tendsto_id)

/-- Convergence of the exact finite-disc coverage probability `hrsCoverageDisc` to
`hrsCoverageWholePlane` as $R_C \to \infty$. -/
theorem tendsto_hrsCoverageDisc_atTop (net : HybridRelayNetwork) (hpos : net.Positive) :
    Tendsto (fun R : ℝ ↦ hrsCoverageDisc { net with rC := R }) atTop
      (𝓝 (hrsCoverageWholePlane net)) := by
  let gRF : ℝ → ℝ → ℝ := fun R ρ ↦ (Ioc 0 R).indicator
    (fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ *
      (1 - ∫ r in (0 : ℝ)..(min (rR2T net ρ) R), thzDistPDF net r)) ρ
  let fRF : ℝ → ℝ := fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ
  have hRF_tend : Tendsto
      (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R,
        rfDistPDF { net with rC := R } ρ * rfLinkSuccessProb { net with rC := R } ρ *
          rfAssocProbDisc { net with rC := R } ρ)
      atTop (𝓝 (∫ ρ in Ioi (0 : ℝ), fRF ρ)) := by
    have hev : (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R,
          rfDistPDF { net with rC := R } ρ * rfLinkSuccessProb { net with rC := R } ρ *
            rfAssocProbDisc { net with rC := R } ρ) =ᶠ[atTop]
        fun R : ℝ ↦ ∫ ρ in Ioi (0 : ℝ), gRF R ρ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [intervalIntegral.integral_of_le hR,
        ← integral_indicator (f := fun ρ ↦
          rfDistPDF { net with rC := R } ρ * rfLinkSuccessProb { net with rC := R } ρ *
            rfAssocProbDisc { net with rC := R } ρ) measurableSet_Ioc,
        ← integral_indicator (f := gRF R) measurableSet_Ioi]
      congr 1
      ext ρ
      by_cases hρR : ρ ∈ Ioc 0 R
      · have hρIoi : ρ ∈ Ioi 0 := Ioc_subset_Ioi_self hρR
        simp [gRF, hρR, hρIoi, rfDistPDF_def, rfMeanCount_def, rfDistCCDF_def,
          rfThinnedDensityPolar_def, rfLinkSuccessProb_def, rfAssocProbDisc_def,
          thzDistPDF_def, thzMeanCount_def, thzDistCCDF_def, thzThinnedDensityPolar_def, rR2T_def]
      · by_cases hρIoi : ρ ∈ Ioi 0 <;> simp [gRF, hρR, hρIoi]
    rw [tendsto_congr' hev]
    refine tendsto_integral_filter_of_dominated_convergence (rfDistPDF net) ?_ ?_
      (integrableOn_rfDistPDF_Ioi net hpos) ?_
    · refine Eventually.of_forall fun R ↦ ?_
      have hmeas : AEMeasurable
          (fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ *
            (1 - ∫ r in (0 : ℝ)..(min (rR2T net ρ) R), thzDistPDF net r))
          (volume.restrict (Ioi 0)) := by
        have h1 : ContinuousOn
            (fun ρ ↦ 1 - ∫ r in (0 : ℝ)..(min (rR2T net ρ) R), thzDistPDF net r) (Ioi 0) := by
          have heq' : EqOn
              (fun ρ ↦ 1 - ∫ r in (0 : ℝ)..(min (rR2T net ρ) R), thzDistPDF net r)
              (fun ρ ↦ thzDistCCDF net (min (rR2T net ρ) R)) (Ioi 0) := fun ρ _ ↦ by
            dsimp only
            rw [intervalIntegral_thzDistPDF_zero net hpos]
            ring
          exact ((continuous_thzDistCCDF net hpos).comp_continuousOn
            (ContinuousOn.inf (continuousOn_rR2T net hpos) continuousOn_const)).congr heq'
        exact (((continuous_rfDistPDF net hpos).continuousOn.mul
          (continuousOn_rfLinkSuccessProbProp net hpos)).mul h1).aemeasurable measurableSet_Ioi
      exact (hmeas.indicator measurableSet_Ioc).aestronglyMeasurable
    · refine Eventually.of_forall fun R ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ_pos : 0 < ρ := hρ
      by_cases hρR : ρ ∈ Ioc 0 R
      · have hR0 : 0 ≤ R := hρ_pos.le.trans hρR.2
        dsimp [gRF]
        rw [indicator_of_mem hρR, intervalIntegral_thzDistPDF_zero net hpos]
        have hsub : 1 - (1 - thzDistCCDF net (min (rR2T net ρ) R)) =
            thzDistCCDF net (min (rR2T net ρ) R) := by ring
        rw [hsub, abs_of_nonneg (mul_nonneg
          (mul_nonneg (rfDistPDF_nonneg net hpos hρ_pos.le) (rfLinkSuccessProb_nonneg net ρ))
          (thzDistCCDF_pos net _).le)]
        calc rfDistPDF net ρ * rfLinkSuccessProb net ρ * thzDistCCDF net (min (rR2T net ρ) R)
            = rfDistPDF net ρ *
                (rfLinkSuccessProb net ρ * thzDistCCDF net (min (rR2T net ρ) R)) := by ring
          _ ≤ rfDistPDF net ρ * 1 :=
              mul_le_mul_of_nonneg_left
                (prod_le_one_of_bounds (rfLinkSuccessProb_le_one net hpos hρ_pos.le)
                  (thzDistCCDF_pos net _).le
                  (thzDistCCDF_le_one net hpos (le_min (rR2T_pos net hpos hρ_pos).le hR0)))
                (rfDistPDF_nonneg net hpos hρ_pos.le)
          _ = rfDistPDF net ρ := mul_one _
      · dsimp [gRF]
        rw [indicator_of_notMem hρR, abs_zero]
        exact rfDistPDF_nonneg net hpos hρ_pos.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ_pos : 0 < ρ := hρ
      have hev_pt : (fun R ↦ gRF R ρ) =ᶠ[atTop] fun _ ↦ fRF ρ := by
        filter_upwards [eventually_ge_atTop (max ρ (rR2T net ρ))] with R hR
        have hρR : ρ ∈ Ioc 0 R := ⟨hρ_pos, (le_max_left _ _).trans hR⟩
        have hrR : rR2T net ρ ≤ R := (le_max_right _ _).trans hR
        dsimp [gRF, fRF]
        rw [indicator_of_mem hρR, min_eq_left hrR, rfAssocProb_def]
      exact tendsto_const_nhds.congr' hev_pt.symm
  let gTHz : ℝ → ℝ → ℝ := fun R ρ ↦ (Ioc 0 R).indicator
    (fun ρ ↦ thzDistPDF net ρ *
      (1 - ∫ r in (0 : ℝ)..(min (rT2R net ρ) R), rfDistPDF net r) *
      thzLinkSuccessProb net ρ) ρ
  let fTHz : ℝ → ℝ := fun ρ ↦ thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ
  have hTHz_tend : Tendsto
      (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R,
        thzDistPDF { net with rC := R } ρ * thzAssocProbDisc { net with rC := R } ρ *
          thzLinkSuccessProb { net with rC := R } ρ)
      atTop (𝓝 (∫ ρ in Ioi (0 : ℝ), fTHz ρ)) := by
    have hev : (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R,
          thzDistPDF { net with rC := R } ρ * thzAssocProbDisc { net with rC := R } ρ *
            thzLinkSuccessProb { net with rC := R } ρ) =ᶠ[atTop]
        fun R : ℝ ↦ ∫ ρ in Ioi (0 : ℝ), gTHz R ρ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [intervalIntegral.integral_of_le hR,
        ← integral_indicator (f := fun ρ ↦
          thzDistPDF { net with rC := R } ρ * thzAssocProbDisc { net with rC := R } ρ *
            thzLinkSuccessProb { net with rC := R } ρ) measurableSet_Ioc,
        ← integral_indicator (f := gTHz R) measurableSet_Ioi]
      congr 1
      ext ρ
      by_cases hρR : ρ ∈ Ioc 0 R
      · have hρIoi : ρ ∈ Ioi 0 := Ioc_subset_Ioi_self hρR
        simp [gTHz, hρR, hρIoi, thzDistPDF_def, thzMeanCount_def, thzDistCCDF_def,
          thzThinnedDensityPolar_def, thzLinkSuccessProb_def, thzAssocProbDisc_def,
          rfDistPDF_def, rfMeanCount_def, rfDistCCDF_def, rfThinnedDensityPolar_def, rT2R_def]
      · by_cases hρIoi : ρ ∈ Ioi 0 <;> simp [gTHz, hρR, hρIoi]
    rw [tendsto_congr' hev]
    refine tendsto_integral_filter_of_dominated_convergence (thzDistPDF net) ?_ ?_
      (integrableOn_thzDistPDF_Ioi net hpos) ?_
    · refine Eventually.of_forall fun R ↦ ?_
      have hmeas : AEMeasurable
          (fun ρ ↦ thzDistPDF net ρ *
            (1 - ∫ r in (0 : ℝ)..(min (rT2R net ρ) R), rfDistPDF net r) *
            thzLinkSuccessProb net ρ)
          (volume.restrict (Ioi 0)) := by
        have h1 : ContinuousOn
            (fun ρ ↦ 1 - ∫ r in (0 : ℝ)..(min (rT2R net ρ) R), rfDistPDF net r) (Ioi 0) := by
          have heq' : EqOn
              (fun ρ ↦ 1 - ∫ r in (0 : ℝ)..(min (rT2R net ρ) R), rfDistPDF net r)
              (fun ρ ↦ rfDistCCDF net (min (rT2R net ρ) R)) (Ioi 0) := fun ρ _ ↦ by
            dsimp only
            rw [intervalIntegral_rfDistPDF_zero net hpos]
            ring
          exact ((continuous_rfDistCCDF net hpos).comp_continuousOn
            (ContinuousOn.inf (continuousOn_rT2R net hpos) continuousOn_const)).congr heq'
        exact (((continuous_thzDistPDF net hpos).continuousOn.mul h1).mul
          (continuousOn_thzLinkSuccessProbProp net hpos)).aemeasurable measurableSet_Ioi
      exact (hmeas.indicator measurableSet_Ioc).aestronglyMeasurable
    · refine Eventually.of_forall fun R ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ_pos : 0 < ρ := hρ
      by_cases hρR : ρ ∈ Ioc 0 R
      · have hR0 : 0 ≤ R := hρ_pos.le.trans hρR.2
        dsimp [gTHz]
        rw [indicator_of_mem hρR, intervalIntegral_rfDistPDF_zero net hpos]
        have hsub : 1 - (1 - rfDistCCDF net (min (rT2R net ρ) R)) =
            rfDistCCDF net (min (rT2R net ρ) R) := by ring
        rw [hsub, abs_of_nonneg (mul_nonneg
          (mul_nonneg (thzDistPDF_nonneg net hpos hρ_pos.le) (rfDistCCDF_pos net _).le)
          (thzLinkSuccessProb_nonneg net ρ))]
        calc thzDistPDF net ρ * rfDistCCDF net (min (rT2R net ρ) R) * thzLinkSuccessProb net ρ
            = thzDistPDF net ρ *
                (rfDistCCDF net (min (rT2R net ρ) R) * thzLinkSuccessProb net ρ) := by ring
          _ ≤ thzDistPDF net ρ * 1 :=
              mul_le_mul_of_nonneg_left
                (prod_le_one_of_bounds
                  (rfDistCCDF_le_one net hpos (le_min (rT2R_pos net hpos hρ_pos).le hR0))
                  (thzLinkSuccessProb_nonneg net ρ) (thzLinkSuccessProb_le_one net ρ))
                (thzDistPDF_nonneg net hpos hρ_pos.le)
          _ = thzDistPDF net ρ := mul_one _
      · dsimp [gTHz]
        rw [indicator_of_notMem hρR, abs_zero]
        exact thzDistPDF_nonneg net hpos hρ_pos.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ_pos : 0 < ρ := hρ
      have hev_pt : (fun R ↦ gTHz R ρ) =ᶠ[atTop] fun _ ↦ fTHz ρ := by
        filter_upwards [eventually_ge_atTop (max ρ (rT2R net ρ))] with R hR
        have hρR : ρ ∈ Ioc 0 R := ⟨hρ_pos, (le_max_left _ _).trans hR⟩
        have hrR : rT2R net ρ ≤ R := (le_max_right _ _).trans hR
        dsimp [gTHz, fTHz]
        rw [indicator_of_mem hρR, min_eq_left hrR, thzAssocProb_def]
      exact tendsto_const_nhds.congr' hev_pt.symm
  have heq_disc : (fun R : ℝ ↦ hrsCoverageDisc { net with rC := R }) =
      fun R : ℝ ↦
        (∫ ρ in (0 : ℝ)..R,
          rfDistPDF { net with rC := R } ρ * rfLinkSuccessProb { net with rC := R } ρ *
            rfAssocProbDisc { net with rC := R } ρ) +
        (∫ ρ in (0 : ℝ)..R,
          thzDistPDF { net with rC := R } ρ * thzAssocProbDisc { net with rC := R } ρ *
            thzLinkSuccessProb { net with rC := R } ρ) := by
    ext R
    simp [hrsCoverageDisc_def, rfDistPDF_def, rfMeanCount_def, rfDistCCDF_def,
      rfThinnedDensityPolar_def, rfLinkSuccessProb_def, rfAssocProbDisc_def,
      thzDistPDF_def, thzMeanCount_def, thzDistCCDF_def, thzThinnedDensityPolar_def,
      thzLinkSuccessProb_def, thzAssocProbDisc_def, rR2T_def, rT2R_def]
  rw [heq_disc, hrsCoverageWholePlane_def]
  exact hRF_tend.add hTHz_tend

/-- Pure-RF limiting regime ($\lambda_{\mathrm{THz}} = 0$): `hrsCoverageWholePlane` reduces to the
single-tier RF coverage integral $\int_0^\infty f_{R_D,\mathrm{RF}}(\rho)
\mathbb{P}[\mathrm{SNR}_{\mathrm{RF},D} > \tau_{\mathrm{RF}} \mid \rho]\,d\rho$. -/
theorem hrsCoverageWholePlane_of_thz_density_zero (net : HybridRelayNetwork)
    (h0 : net.thz.density = 0) :
    hrsCoverageWholePlane net =
      ∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfLinkSuccessProb net ρ := by
  have hpdf0 : ∀ r : ℝ, thzDistPDF net r = 0 := by
    intro r
    rw [thzDistPDF_def, intervalIntegral.integral_of_le (by positivity)]
    have hzero : ∫ θ in Ioc (0 : ℝ) (2 * π), thzThinnedDensityPolar net r θ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
      rw [thzThinnedDensityPolar_def, h0, zero_mul]
    rw [hzero, mul_zero, zero_mul]
  have hassoc1 : ∀ ρ : ℝ, rfAssocProb net ρ = 1 := by
    intro ρ
    rw [rfAssocProb_def]
    simp_rw [hpdf0]
    simp
  rw [hrsCoverageWholePlane_def]
  simp_rw [hassoc1, hpdf0, mul_one, zero_mul]
  simp

/-- Pure-THz limiting regime ($\lambda_{\mathrm{RF}} = 0$): `hrsCoverageWholePlane` reduces to the
single-tier THz coverage integral $\int_0^\infty f_{R_D,\mathrm{THz}}(\rho)
\mathbb{P}[\mathrm{SNR}_{\mathrm{THz},D} > \tau_{\mathrm{THz}} \mid \rho]\,d\rho$. -/
theorem hrsCoverageWholePlane_of_rf_density_zero (net : HybridRelayNetwork)
    (h0 : net.rf.density = 0) :
    hrsCoverageWholePlane net =
      ∫ ρ in Ioi (0 : ℝ), thzDistPDF net ρ * thzLinkSuccessProb net ρ := by
  have hpdf0 : ∀ r : ℝ, rfDistPDF net r = 0 := by
    intro r
    rw [rfDistPDF_def, intervalIntegral.integral_of_le (by positivity)]
    have hzero : ∫ θ in Ioc (0 : ℝ) (2 * π), rfThinnedDensityPolar net r θ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
      rw [rfThinnedDensityPolar_def, h0, zero_mul]
    rw [hzero, mul_zero, zero_mul]
  have hassoc1 : ∀ ρ : ℝ, thzAssocProb net ρ = 1 := by
    intro ρ
    rw [thzAssocProb_def]
    simp_rw [hpdf0]
    simp
  rw [hrsCoverageWholePlane_def]
  simp_rw [hassoc1, hpdf0, mul_one, zero_mul]
  simp

/-- Zero-relay limiting regime ($\lambda_{\mathrm{RF}} = \lambda_{\mathrm{THz}} = 0$):
`hrsCoverageWholePlane net = 0`. -/
theorem hrsCoverageWholePlane_of_both_density_zero (net : HybridRelayNetwork)
    (hrf : net.rf.density = 0) (hthz : net.thz.density = 0) :
    hrsCoverageWholePlane net = 0 := by
  rw [hrsCoverageWholePlane_of_thz_density_zero net hthz]
  have hpdf0 : ∀ r : ℝ, rfDistPDF net r = 0 := by
    intro r
    rw [rfDistPDF_def, intervalIntegral.integral_of_le (by positivity)]
    have hzero : ∫ θ in Ioc (0 : ℝ) (2 * π), rfThinnedDensityPolar net r θ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
      rw [rfThinnedDensityPolar_def, hrf, zero_mul]
    rw [hzero, mul_zero, zero_mul]
  simp_rw [hpdf0, zero_mul]
  simp

end Papers.arxiv_2303_10021
