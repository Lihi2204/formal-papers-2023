module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13243.RegionalDecomposition

import Papers.arxiv_2301_13243.RegionDoubleIntegrals

/-!
# Super Region II Conditional Expectations

This module derives the conditional-on-$\eta$ expectation upper bounds for Subregions II.A,
II.B, II.C, and II.D in Appendices A–B of Almasi and Jafarkhani (`arXiv:2301.13243v1`).

## Main declarations

* `Papers.arxiv_2301_13243.regionIIA_cond_expected_le`,
  `Papers.arxiv_2301_13243.regionIIB_cond_expected_le`,
  `Papers.arxiv_2301_13243.regionIIC_cond_expected_le`,
  `Papers.arxiv_2301_13243.regionIID_cond_expected_le`: conditional-on-$\eta$ expectation
  bounds across Subregions II.A–II.D.

## Source correspondence

* `main.tex`:
  - Section IV.B and Appendices A–B (lines 265–277, 361–442).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Real
open scoped ENNReal NNReal Topology

/-- Conditional-on-$\eta$ expectation upper bound for Subregion II.A. -/
theorem regionIIA_cond_expected_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    (∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIIA B δ) P eps B δ p.1 p.2 (η * p.2)
      ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
      ≤ constC6' N L1 L2 Lg * ((1 - η) / Real.sqrt η) * Real.sqrt D +
          constC9' N L1 L2 Lg * (1 / Real.sqrt η) * (δ * Real.sqrt D) := by
  intro D
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul_delta hB hδ)
  have hrec := setIntegral_Ioi_Ioi_rect_le hN hNeven hL1 hL2 hLg
    (fun h1 h2 ↦ (1 - η) * h1 + δ * (h1 / h2))
    (measurable_regional_uncurry P eps B δ η (measurableSet_regionIIA B δ))
    (integrable_regional_prod12 hN hNeven hL1 hL2 hLg hP heps hδ hB hη0 hη1
      (measurableSet_regionIIA B δ))
    (fun h1 h2 _ _ ↦ regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _)
    (fun h1 h2 hh1 hh2 ↦ by
      by_cases h : RegionIIA B δ h1 h2 (η * h2)
      · rw [regionalSnrLossPos_of_pos h]
        exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2.le hη1)
      · rw [regionalSnrLossPos_of_neg h]; linarith)
    (s2 := Set.Ioc (δ / η) (D / η)) measurableSet_Ioc
    (fun _ hh2 ↦ (div_pos hδ hη0).trans hh2.1)
    (s1 := fun h2 ↦ Set.Ioi h2) (fun _ _ ↦ measurableSet_Ioi)
    (fun _ hh2 _ hh1 ↦ ((div_pos hδ hη0).trans hh2.1).trans hh1)
    (by
      have hae_ne : ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h2 ≠ δ / η :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h2 (hh2 : 0 < h2) hne hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
      refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
      have hb := regionIIA_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
        hδ hB hreg
      rw [rvqRatio_mul_self hh2] at hb
      exact hnot ⟨lt_of_le_of_ne hb.2.1.1 (Ne.symm hne), hb.2.1.2⟩)
    (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have hae_ne : ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h1 ≠ h2 :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton h2))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h1 (hh1 : 0 < h1) hne
      rw [Set.indicator_apply]
      split_ifs with h1_gt
      · by_cases hreg : RegionIIA B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos hreg]
          have hb := snrLossPos_le_regionIIA hP heps hδ hB hh1.le (by positivity)
            (mul_le_of_le_one_left hh2_pos.le hη1) hreg
          rwa [rvqRatio_mul_self hh2_pos] at hb
        · rw [regionalSnrLossPos_of_neg hreg]
          exact add_nonneg (mul_nonneg (sub_nonneg.2 hη1) hh1.le)
            (mul_nonneg hδ.le (div_nonneg hh1.le hh2_pos.le))
      · exact le_of_eq (regionalSnrLossPos_of_neg fun hreg ↦
          h1_gt (lt_of_le_of_ne hreg.2 (Ne.symm hne))))
    (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have hrew : (fun h1 : ℝ ↦ ((1 - η) * h1 + δ * (h1 / h2)) *
          ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          fun h1 : ℝ ↦ ((1 - η + δ / h2) * risMaxGainPDF N L2 Lg h2) *
            (h1 * ((1 / L1) * Real.exp (-h1 / L1))) := funext fun h1 ↦ by ring
      rw [hrew]
      exact (integrableOn_Ioi_mul_exp_pdf hL1 hh2_pos.le).const_mul _)
    (by
      have hrew : (fun h2 : ℝ ↦ ∫ h1 in Set.Ioi h2, ((1 - η) * h1 + δ * (h1 / h2)) *
          ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          fun h2 : ℝ ↦ ((1 - η) * (h2 * risMaxGainPDF N L2 Lg h2) +
            (1 - η) * L1 * risMaxGainPDF N L2 Lg h2 +
            (δ * risMaxGainPDF N L2 Lg h2 + δ * L1 * (h2⁻¹ * risMaxGainPDF N L2 Lg h2))) *
            Real.exp (-h2 / L1) := funext fun h2 ↦ by
        by_cases hh2_pos : 0 < h2
        · rw [show (fun h1 : ℝ ↦ ((1 - η) * h1 + δ * (h1 / h2)) *
              ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
              fun h1 : ℝ ↦ ((1 - η + δ / h2) * risMaxGainPDF N L2 Lg h2) *
                (h1 * ((1 / L1) * Real.exp (-h1 / L1))) by funext h1; ring,
            integral_const_mul, integral_Ioi_mul_exp_pdf hL1 hh2_pos.le]
          field_simp [hh2_pos.ne']
        · simp [risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hh2_pos)]
      rw [hrew]
      have h0 : IntegrableOn (risMaxGainPDF N L2 Lg) (Set.Ioc (δ / η) (D / η)) := by
        simpa using (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ D / η) (p := 0) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos hδ hη0).trans hh.1, hh.2⟩
      have h1 : IntegrableOn (fun h2 : ℝ ↦ h2 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioc (δ / η) (D / η)) := by
        simpa using (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ D / η) (p := 1) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos hδ hη0).trans hh.1, hh.2⟩
      have hm1 : IntegrableOn (fun h2 : ℝ ↦ h2⁻¹ * risMaxGainPDF N L2 Lg h2)
          (Set.Ioc (δ / η) (D / η)) :=
        IntegrableOn.congr_fun ((integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ D / η) (p := -1) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos hδ hη0).trans hh.1, hh.2⟩)
          (fun _ _ ↦ by rw [zpow_neg_one]) measurableSet_Ioc
      have hsum := (((h1.const_mul (1 - η)).add (h0.const_mul ((1 - η) * L1))).add
        ((h0.const_mul δ).add (hm1.const_mul (δ * L1))))
      refine hsum.mono' (hsum.aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h2 hh2
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have hf2 : 0 ≤ risMaxGainPDF N L2 Lg h2 := risMaxGainPDF_nonneg N hL2 hLg h2
      have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη1
      have hexp : Real.exp (-h2 / L1) ≤ 1 := Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hh2_pos.le) hL1.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
        abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hexp)
  exact hrec.trans (regionIIA_double_integral_le hN hNeven hL1 hL2 hLg hδ hB hη0 hη1)

/-- Conditional-on-$\eta$ expectation upper bound for Subregion II.B. -/
theorem regionIIB_cond_expected_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    (∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIIB B δ) P eps B δ p.1 p.2 (η * p.2)
      ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
      ≤ constC7' N L1 L2 Lg * ((1 - η) / Real.sqrt η) * Real.sqrt D := by
  intro D
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul_delta hB hδ)
  have hrec := setIntegral_Ioi_Ioi_rect_le hN hNeven hL1 hL2 hLg
    (fun _ h2 ↦ h2)
    (measurable_regional_uncurry P eps B δ η (measurableSet_regionIIB B δ))
    (integrable_regional_prod12 hN hNeven hL1 hL2 hLg hP heps hδ hB hη0 hη1
      (measurableSet_regionIIB B δ))
    (fun h1 h2 _ _ ↦ regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _)
    (fun h1 h2 hh1 hh2 ↦ by
      by_cases h : RegionIIB B δ h1 h2 (η * h2)
      · rw [regionalSnrLossPos_of_pos h]
        exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2.le hη1)
      · rw [regionalSnrLossPos_of_neg h]; linarith)
    (s2 := Set.Ioc (δ / η) (D / η)) measurableSet_Ioc
    (fun _ hh2 ↦ (div_pos hδ hη0).trans hh2.1)
    (s1 := fun h2 ↦ Set.Ioc (η * h2) h2) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ hh2 _ hh1 ↦ (mul_pos hη0 ((div_pos hδ hη0).trans hh2.1)).trans hh1.1)
    (by
      have hae_ne : ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h2 ≠ δ / η :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h2 (hh2 : 0 < h2) hne hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
      refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
      have hb := regionIIB_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
        hδ hB hreg
      rw [rvqRatio_mul_self hh2] at hb
      exact hnot ⟨lt_of_le_of_ne hb.2.1.1 (Ne.symm hne), hb.2.1.2⟩)
    (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have hae_ne : ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h1 ≠ η * h2 :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h1 (hh1 : 0 < h1) hne
      rw [Set.indicator_apply]
      split_ifs with h1_mem
      · by_cases hreg : RegionIIB B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos hreg]
          exact snrLossPos_le_regionIIB hP heps hδ hB hh1.le (by positivity)
            (mul_le_of_le_one_left hh2_pos.le hη1) hreg
        · rw [regionalSnrLossPos_of_neg hreg]; exact hh2_pos.le
      · refine le_of_eq (regionalSnrLossPos_of_neg fun hreg ↦ h1_mem ?_)
        have hb := regionIIB_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2_pos.le hη1)
          hδ hB hreg
        rw [rvqRatio_mul_self hh2_pos] at hb
        exact ⟨lt_of_le_of_ne hb.2.2.1 (Ne.symm hne), hb.2.2.2⟩)
    (fun h2 _ ↦ IntegrableOn.congr_fun
      (((integrableOn_exp_pdf_Ioc L1 (η * h2) h2).const_mul h2).const_mul
        (risMaxGainPDF N L2 Lg h2)) (fun h1 _ ↦ by ring) measurableSet_Ioc)
    (by
      have h1 : IntegrableOn (fun h2 : ℝ ↦ h2 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioc (δ / η) (D / η)) := by
        simpa using (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ D / η) (p := 1) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos hδ hη0).trans hh.1, hh.2⟩
      have hm : AEStronglyMeasurable
          (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc (η * h2) h2,
            h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2)
          (volume.restrict (Set.Ioc (δ / η) (D / η))) := by
        have hrew : (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc (η * h2) h2,
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
            fun h2 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
              (Real.exp (-(η * h2) / L1) - Real.exp (-h2 / L1)) := funext fun h2 ↦ by
          by_cases hh2_pos : 0 < h2
          · rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
                  risMaxGainPDF N L2 Lg h2) =
                fun h1 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
                  ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
              integral_const_mul,
              integral_Ioc_exp_pdf hL1 (by positivity) (mul_le_of_le_one_left hh2_pos.le hη1)]
          · simp [risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hh2_pos)]
        rw [hrew]
        exact h1.aestronglyMeasurable.mul (by fun_prop)
      refine h1.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h2 hh2
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have hrew : (∫ h1 in Set.Ioc (η * h2) h2,
            h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          (h2 * risMaxGainPDF N L2 Lg h2) *
            (∫ h1 in Set.Ioc (η * h2) h2, (1 / L1) * Real.exp (-h1 / L1)) := by
        rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
              risMaxGainPDF N L2 Lg h2) =
            fun h1 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
              ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
          integral_const_mul]
      have hf2 : 0 ≤ risMaxGainPDF N L2 Lg h2 := risMaxGainPDF_nonneg N hL2 hLg h2
      rw [hrew, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc fun h1 _ ↦ by positivity))]
      exact mul_le_of_le_one_right (by positivity)
        (integral_Ioc_exp_pdf_le_one hL1 (by positivity) (mul_le_of_le_one_left hh2_pos.le hη1)))
  exact hrec.trans (regionIIB_double_integral_le hN hNeven hL1 hL2 hLg hδ hB hη0 hη1)

/-- Conditional-on-$\eta$ expectation upper bound for Subregion II.C. -/
theorem regionIIC_cond_expected_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    (∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIIC B δ) P eps B δ p.1 p.2 (η * p.2)
      ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
      ≤ constC10' N L1 L2 Lg * (1 / Real.sqrt η) * (δ * Real.sqrt D) +
          constC5' N L2 Lg * (1 / Real.sqrt η) * Real.sqrt (2 * δ) := by
  intro D
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul_delta hB hδ)
  let gA : ℝ → ℝ → ℝ := fun h1 h2 ↦
    if h2 ≤ 2 * δ / η then regionalSnrLossPos (RegionIIC B δ) P eps B δ h1 h2 (η * h2) else 0
  let gB : ℝ → ℝ → ℝ := fun h1 h2 ↦
    if 2 * δ / η < h2 then regionalSnrLossPos (RegionIIC B δ) P eps B δ h1 h2 (η * h2) else 0
  have hsplit : (fun p : ℝ × ℝ ↦ regionalSnrLossPos (RegionIIC B δ) P eps B δ p.1 p.2 (η * p.2)) =
      fun p : ℝ × ℝ ↦ gA p.1 p.2 + gB p.1 p.2 := by
    funext p; dsimp only [gA, gB]
    by_cases c1 : p.2 ≤ 2 * δ / η
    · have c2 : ¬(2 * δ / η < p.2) := not_lt.2 c1
      simp [c1, c2]
    · have c2 : 2 * δ / η < p.2 := lt_of_not_ge c1
      simp [c1, c2]
  have hgA_meas : Measurable (Function.uncurry gA) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (measurable_regional_uncurry P eps B δ η (measurableSet_regionIIC B δ)) measurable_const
  have hgB_meas : Measurable (Function.uncurry gB) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_regional_uncurry P eps B δ η (measurableSet_regionIIC B δ)) measurable_const
  have hbase_int := integrable_regional_prod12 hN hNeven hL1 hL2 hLg hP heps hδ hB hη0 hη1
    (measurableSet_regionIIC B δ)
  have hgA_int : Integrable (Function.uncurry gA)
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)) := by
    refine hbase_int.mono' hgA_meas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Function.uncurry, gA]
    have hnn := regionalSnrLossPos_nonneg (RegionIIC B δ) P eps B δ p.1 p.2 (η * p.2)
    split_ifs
    · rw [Real.norm_of_nonneg hnn]
    · rw [norm_zero]; exact hnn
  have hgB_int : Integrable (Function.uncurry gB)
      ((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)) := by
    refine hbase_int.mono' hgB_meas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Function.uncurry, gB]
    have hnn := regionalSnrLossPos_nonneg (RegionIIC B δ) P eps B δ p.1 p.2 (η * p.2)
    split_ifs
    · rw [Real.norm_of_nonneg hnn]
    · rw [norm_zero]; exact hnn
  have hrecA := setIntegral_Ioi_Ioi_rect_le hN hNeven hL1 hL2 hLg
    (fun _ h2 ↦ h2) hgA_meas hgA_int
    (fun h1 h2 _ _ ↦ by
      dsimp only [gA]
      split_ifs <;> [exact regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _; exact le_rfl])
    (fun h1 h2 hh1 hh2 ↦ by
      dsimp only [gA]; split_ifs
      · by_cases h : RegionIIC B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos h]
          exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
            (mul_le_of_le_one_left hh2.le hη1)
        · rw [regionalSnrLossPos_of_neg h]; linarith
      · linarith)
    (s2 := Set.Ioc (δ / η) (2 * δ / η)) measurableSet_Ioc
    (fun _ hh2 ↦ (div_pos hδ hη0).trans hh2.1)
    (s1 := fun h2 ↦ Set.Ioc δ (η * h2)) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ _ _ hh1 ↦ hδ.trans hh1.1)
    (by
      have hae_ne : ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h2 ≠ δ / η :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h2 (hh2 : 0 < h2) hne hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
      dsimp only [gA]
      split_ifs with hle2
      · refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
        have hb := regionIIC_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
          hδ hB hreg
        rw [rvqRatio_mul_self hh2] at hb
        rcases hb.2 with ⟨hlow, _⟩ | ⟨hlow, _⟩
        · exact hnot ⟨lt_of_le_of_ne hlow.1 (Ne.symm hne), hle2⟩
        · have hmid : δ / η < 2 * δ / η := div_lt_div_of_pos_right (by linarith) hη0
          exact hnot ⟨hmid.trans_le hlow.1, hle2⟩
      · rfl)
    (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have hae_ne : ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h1 ≠ δ :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h1 (hh1 : 0 < h1) hne
      rw [Set.indicator_apply]
      dsimp only [gA]
      by_cases hreg : RegionIIC B δ h1 h2 (η * h2)
      · have h1_mem : h1 ∈ Set.Ioc δ (η * h2) := by
          have hb := regionIIC_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2_pos.le hη1)
            hδ hB hreg
          rw [rvqRatio_mul_self hh2_pos] at hb
          rcases hb.2 with ⟨_, h1_icc⟩ | ⟨h2_icc, h1_icc⟩
          · exact ⟨lt_of_le_of_ne h1_icc.1 (Ne.symm hne), h1_icc.2⟩
          · have h2eq : h2 = 2 * δ / η := le_antisymm hh2.2 h2_icc.1
            have hsub : η * h2 - δ = δ := by rw [h2eq, mul_div_cancel₀ _ hη0.ne']; ring
            rw [hsub] at h1_icc
            exact ⟨lt_of_le_of_ne h1_icc.1 (Ne.symm hne), h1_icc.2⟩
        rw [ite_eq_left h1_mem, ite_eq_left hh2.2, regionalSnrLossPos_of_pos hreg]
        exact snrLossPos_le_regionIIC hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2_pos.le hη1) hreg
      · rw [regionalSnrLossPos_of_neg hreg, ite_self]
        split_ifs <;> [exact hh2_pos.le; exact le_rfl])
    (fun h2 _ ↦ IntegrableOn.congr_fun
      (((integrableOn_exp_pdf_Ioc L1 δ (η * h2)).const_mul h2).const_mul
        (risMaxGainPDF N L2 Lg h2)) (fun h1 _ ↦ by ring) measurableSet_Ioc)
    (by
      have h1 : IntegrableOn (fun h2 : ℝ ↦ h2 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioc (δ / η) (2 * δ / η)) := by
        simpa using (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ 2 * δ / η) (p := 1) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos hδ hη0).trans hh.1, hh.2⟩
      refine h1.mono' (by
        have hm2 : Measurable (Function.uncurry fun h2 h1 : ℝ ↦
            (Set.Ioc δ (η * h2)).indicator (fun h1 ↦
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) h1) := by
          have mset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc δ (η * p.1)} :=
            (measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd (measurable_fst.const_mul η))
          exact Measurable.ite mset
            ((measurable_fst.mul (by fun_prop)).mul
              ((measurable_risMaxGainPDF N L2 Lg).comp measurable_fst))
            measurable_const
        have heq : (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc δ (η * h2),
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
            fun h2 : ℝ ↦ ∫ h1 : ℝ, (Set.Ioc δ (η * h2)).indicator (fun h1 ↦
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) h1 :=
          funext fun h2 ↦ (integral_indicator measurableSet_Ioc).symm
        rw [heq]
        exact hm2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h2 hh2
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have hrew : (∫ h1 in Set.Ioc δ (η * h2),
            h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          (h2 * risMaxGainPDF N L2 Lg h2) *
            (∫ h1 in Set.Ioc δ (η * h2), (1 / L1) * Real.exp (-h1 / L1)) := by
        rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
              risMaxGainPDF N L2 Lg h2) =
            fun h1 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
              ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
          integral_const_mul]
      have hf2 : 0 ≤ risMaxGainPDF N L2 Lg h2 := risMaxGainPDF_nonneg N hL2 hLg h2
      rw [hrew, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc fun h1 _ ↦ by positivity))]
      exact mul_le_of_le_one_right (by positivity)
        (integral_Ioc_exp_pdf_le_one hL1 hδ.le ((div_lt_iff₀' hη0).1 hh2.1).le))
  have hrecB := setIntegral_Ioi_Ioi_rect_le hN hNeven hL1 hL2 hLg
    (fun _ h2 ↦ h2) hgB_meas hgB_int
    (fun h1 h2 _ _ ↦ by
      dsimp only [gB]
      split_ifs <;> [exact regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _; exact le_rfl])
    (fun h1 h2 hh1 hh2 ↦ by
      dsimp only [gB]; split_ifs
      · by_cases h : RegionIIC B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos h]
          exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
            (mul_le_of_le_one_left hh2.le hη1)
        · rw [regionalSnrLossPos_of_neg h]; linarith
      · linarith)
    (s2 := Set.Ioc (2 * δ / η) (D / η)) measurableSet_Ioc
    (fun _ hh2 ↦ (div_pos (by positivity) hη0).trans hh2.1)
    (s1 := fun h2 ↦ Set.Ioc (η * h2 - δ) (η * h2)) (fun _ _ ↦ measurableSet_Ioc)
    (fun h2 hh2 h1 hh1 ↦ by
      have h2δ : 2 * δ < η * h2 := (div_lt_iff₀' hη0).1 hh2.1
      have h1gt : η * h2 - δ < h1 := hh1.1
      change 0 < h1
      linarith)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : 0 < h2) hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
      dsimp only [gB]
      split_ifs with hgt2
      · refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
        have hb := regionIIC_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
          hδ hB hreg
        rw [rvqRatio_mul_self hh2] at hb
        rcases hb.2 with ⟨hlow, _⟩ | ⟨hlow, _⟩
        · linarith [hlow.2]
        · exact hnot ⟨hgt2, hlow.2⟩
      · rfl)
    (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos (by positivity) hη0).trans hh2.1
      have hae_ne : ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h1 ≠ η * h2 - δ :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h1 (hh1 : 0 < h1) hne
      rw [Set.indicator_apply]
      dsimp only [gB]
      by_cases hreg : RegionIIC B δ h1 h2 (η * h2)
      · have h1_mem : h1 ∈ Set.Ioc (η * h2 - δ) (η * h2) := by
          have hb := regionIIC_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2_pos.le hη1)
            hδ hB hreg
          rw [rvqRatio_mul_self hh2_pos] at hb
          rcases hb.2 with ⟨hlow, _⟩ | ⟨_, h1_icc⟩
          · exfalso; linarith [hh2.1, hlow.2]
          · exact ⟨lt_of_le_of_ne h1_icc.1 (Ne.symm hne), h1_icc.2⟩
        rw [ite_eq_left h1_mem, ite_eq_left hh2.1, regionalSnrLossPos_of_pos hreg]
        exact snrLossPos_le_regionIIC hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2_pos.le hη1) hreg
      · rw [regionalSnrLossPos_of_neg hreg, ite_self]
        split_ifs <;> [exact hh2_pos.le; exact le_rfl])
    (fun h2 _ ↦ IntegrableOn.congr_fun
      (((integrableOn_exp_pdf_Ioc L1 (η * h2 - δ) (η * h2)).const_mul h2).const_mul
        (risMaxGainPDF N L2 Lg h2)) (fun h1 _ ↦ by ring) measurableSet_Ioc)
    (by
      have h1 : IntegrableOn (fun h2 : ℝ ↦ h2 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioc (2 * δ / η) (D / η)) := by
        simpa using (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ D / η) (p := 1) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos (by positivity) hη0).trans hh.1, hh.2⟩
      refine h1.mono' (by
        have hm2 : Measurable (Function.uncurry fun h2 h1 : ℝ ↦
            (Set.Ioc (η * h2 - δ) (η * h2)).indicator (fun h1 ↦
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) h1) := by
          have mset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (η * p.1 - δ) (η * p.1)} :=
            (measurableSet_lt ((measurable_fst.const_mul η).sub measurable_const)
              measurable_snd).inter
              (measurableSet_le measurable_snd (measurable_fst.const_mul η))
          exact Measurable.ite mset
            ((measurable_fst.mul (by fun_prop)).mul
              ((measurable_risMaxGainPDF N L2 Lg).comp measurable_fst))
            measurable_const
        have heq : (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc (η * h2 - δ) (η * h2),
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
            fun h2 : ℝ ↦ ∫ h1 : ℝ, (Set.Ioc (η * h2 - δ) (η * h2)).indicator (fun h1 ↦
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) h1 :=
          funext fun h2 ↦ (integral_indicator measurableSet_Ioc).symm
        rw [heq]
        exact hm2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h2 hh2
      have hh2_pos : 0 < h2 := (div_pos (by positivity) hη0).trans hh2.1
      have h2δ : 2 * δ < η * h2 := (div_lt_iff₀' hη0).1 hh2.1
      have hrew : (∫ h1 in Set.Ioc (η * h2 - δ) (η * h2),
            h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          (h2 * risMaxGainPDF N L2 Lg h2) *
            (∫ h1 in Set.Ioc (η * h2 - δ) (η * h2), (1 / L1) * Real.exp (-h1 / L1)) := by
        rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
              risMaxGainPDF N L2 Lg h2) =
            fun h1 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
              ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
          integral_const_mul]
      have hf2 : 0 ≤ risMaxGainPDF N L2 Lg h2 := risMaxGainPDF_nonneg N hL2 hLg h2
      rw [hrew, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc fun h1 _ ↦ by positivity))]
      exact mul_le_of_le_one_right (by positivity)
        (integral_Ioc_exp_pdf_le_one hL1 (by linarith) (by linarith)))
  rw [hsplit]
  refine (integral_add hgA_int hgB_int).trans_le ?_
  change (∫ p : ℝ × ℝ, gA p.1 p.2 ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) +
      (∫ p : ℝ × ℝ, gB p.1 p.2 ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) ≤ _
  linarith [hrecA, hrecB, regionIIC_double_integral_le hN hNeven hL1 hL2 hLg hδ hB hη0]

/-- Conditional-on-$\eta$ expectation upper bound for Subregion II.D. -/
theorem regionIID_cond_expected_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    (∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIID B δ) P eps B δ p.1 p.2 (η * p.2)
      ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
      ≤ constC7' N L1 L2 Lg * ((1 - η) * Real.sqrt η) * Real.sqrt D +
          (constC5' N L2 Lg / L1) * (1 / Real.sqrt η) *
            (δ * Real.sqrt D * Real.expIntegralE1 (δ / L1)) := by
  intro D
  have hδD : δ ≤ D := le_two_pow_sub_one_mul_delta hB hδ
  have hD_pos : 0 < D := hδ.trans_le hδD
  have hrec := setIntegral_Ioi_Ioi_rect_h1_h2_le hN hNeven hL1 hL2 hLg
    (fun h1 h2 ↦ (1 - η) * h2 + δ * (h2 / h1))
    (measurable_regional_uncurry P eps B δ η (measurableSet_regionIID B δ))
    (integrable_regional_prod12 hN hNeven hL1 hL2 hLg hP heps hδ hB hη0 hη1
      (measurableSet_regionIID B δ))
    (fun h1 h2 _ _ ↦ regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _)
    (fun h1 h2 hh1 hh2 ↦ by
      by_cases h : RegionIID B δ h1 h2 (η * h2)
      · rw [regionalSnrLossPos_of_pos h]
        exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2.le hη1)
      · rw [regionalSnrLossPos_of_neg h]; linarith)
    (s1 := Set.Ioc δ D) measurableSet_Ioc
    (fun _ hh1 ↦ hδ.trans hh1.1)
    (s2 := fun h1 ↦ Set.Ioc (h1 / η) (D / η)) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ hh1 _ hh2 ↦ (div_pos (hδ.trans hh1.1) hη0).trans hh2.1)
    (by
      have hae_ne : ∀ᵐ h1 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h1 ≠ δ :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h1 (hh1 : 0 < h1) hne hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : 0 < h2)
      refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
      have hb := regionIID_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
        hδ hB hreg
      exact hnot ⟨lt_of_le_of_ne hb.2.1.1 (Ne.symm hne), hb.2.1.2⟩)
    (fun h1 hh1 ↦ by
      have hh1_pos : 0 < h1 := hδ.trans hh1.1
      have hae_ne : ∀ᵐ h2 ∂(volume.restrict (Set.Ioi (0 : ℝ))), h2 ≠ h1 / η :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with h2 (hh2 : 0 < h2) hne
      rw [Set.indicator_apply]
      split_ifs with h2_mem
      · by_cases hreg : RegionIID B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos hreg]
          have hb := snrLossPos_le_regionIID hP heps hδ hB hh1_pos.le (by positivity)
            (mul_le_of_le_one_left hh2.le hη1) hreg
          rwa [rvqRatio_mul_self hh2] at hb
        · rw [regionalSnrLossPos_of_neg hreg]
          exact add_nonneg (mul_nonneg (sub_nonneg.2 hη1) hh2.le)
            (mul_nonneg hδ.le (div_nonneg hh2.le hh1_pos.le))
      · refine le_of_eq (regionalSnrLossPos_of_neg fun hreg ↦ h2_mem ?_)
        have hb := regionIID_bounds hh1_pos.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
          hδ hB hreg
        rw [rvqRatio_mul_self hh2] at hb
        exact ⟨lt_of_le_of_ne hb.2.2.1 (Ne.symm hne), hb.2.2.2⟩)
    (fun h1 hh1 ↦ by
      have hh1_pos : 0 < h1 := hδ.trans hh1.1
      have hrew : (fun h2 : ℝ ↦ ((1 - η) * h2 + δ * (h2 / h1)) *
          ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          fun h2 : ℝ ↦ ((1 - η + δ / h1) * ((1 / L1) * Real.exp (-h1 / L1))) *
            (h2 * risMaxGainPDF N L2 Lg h2) := funext fun h2 ↦ by ring
      rw [hrew]
      have h1_int : IntegrableOn (fun h2 : ℝ ↦ h2 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioc (h1 / η) (D / η)) := by
        simpa using (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ D / η) (p := 1) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos hh1_pos hη0).trans hh.1, hh.2⟩
      exact h1_int.const_mul _)
    (by
      have h0 : IntegrableOn (fun h1 : ℝ ↦ (1 / L1) * Real.exp (-h1 / L1)) (Set.Ioc δ D) :=
        integrableOn_exp_pdf_Ioc L1 δ D
      have hm1 : IntegrableOn (fun h1 : ℝ ↦ h1⁻¹ * ((1 / L1) * Real.exp (-h1 / L1)))
          (Set.Ioc δ D) := by
        have hcont : ContinuousOn (fun h1 : ℝ ↦ h1⁻¹ * ((1 / L1) * Real.exp (-h1 / L1)))
            (Set.uIcc δ D) := by
          rw [Set.uIcc_of_le hδD]
          exact (continuousOn_id.inv₀ fun x (hx : x ∈ Set.Icc δ D) ↦
            (hδ.trans_le hx.1).ne').mul (by fun_prop)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδD).1 hcont.intervalIntegrable
      let C_int : ℝ := ∫ h2 in Set.Ioc (δ / η) (D / η), h2 * risMaxGainPDF N L2 Lg h2
      have hC_nn : 0 ≤ C_int := setIntegral_nonneg measurableSet_Ioc fun h2 hh2 ↦
        mul_nonneg ((div_pos hδ hη0).trans hh2.1).le (risMaxGainPDF_nonneg N hL2 hLg h2)
      have hdom := ((h0.const_mul ((1 - η) * C_int)).add (hm1.const_mul (δ * C_int)))
      refine hdom.mono' (by
        have hm2 : Measurable (Function.uncurry fun h1 h2 : ℝ ↦
            (Set.Ioc (h1 / η) (D / η)).indicator (fun h2 ↦
              ((1 - η) * h2 + δ * (h2 / h1)) * ((1 / L1) * Real.exp (-h1 / L1)) *
                risMaxGainPDF N L2 Lg h2) h2) := by
          have mset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (p.1 / η) (D / η)} :=
            (measurableSet_lt (measurable_fst.div_const η) measurable_snd).inter
              (measurableSet_le measurable_snd measurable_const)
          exact Measurable.ite mset
            ((((measurable_snd.const_mul (1 - η)).add
              ((measurable_snd.div measurable_fst).const_mul δ)).mul (by fun_prop)).mul
              ((measurable_risMaxGainPDF N L2 Lg).comp measurable_snd))
            measurable_const
        have heq : (fun h1 : ℝ ↦ ∫ h2 in Set.Ioc (h1 / η) (D / η),
              ((1 - η) * h2 + δ * (h2 / h1)) * ((1 / L1) * Real.exp (-h1 / L1)) *
                risMaxGainPDF N L2 Lg h2) =
            fun h1 : ℝ ↦ ∫ h2 : ℝ, (Set.Ioc (h1 / η) (D / η)).indicator (fun h2 ↦
              ((1 - η) * h2 + δ * (h2 / h1)) * ((1 / L1) * Real.exp (-h1 / L1)) *
                risMaxGainPDF N L2 Lg h2) h2 :=
          funext fun h1 ↦ (integral_indicator measurableSet_Ioc).symm
        rw [heq]
        exact hm2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h1 hh1
      have hh1_pos : 0 < h1 := hδ.trans hh1.1
      have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη1
      have hf1 : 0 ≤ (1 / L1) * Real.exp (-h1 / L1) := by positivity
      have hrew : (∫ h2 in Set.Ioc (h1 / η) (D / η),
            ((1 - η) * h2 + δ * (h2 / h1)) * ((1 / L1) * Real.exp (-h1 / L1)) *
              risMaxGainPDF N L2 Lg h2) =
          ((1 - η + δ / h1) * ((1 / L1) * Real.exp (-h1 / L1))) *
            (∫ h2 in Set.Ioc (h1 / η) (D / η), h2 * risMaxGainPDF N L2 Lg h2) := by
        rw [show (fun h2 : ℝ ↦ ((1 - η) * h2 + δ * (h2 / h1)) *
              ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
            fun h2 : ℝ ↦ ((1 - η + δ / h1) * ((1 / L1) * Real.exp (-h1 / L1))) *
              (h2 * risMaxGainPDF N L2 Lg h2) by funext h2; ring,
          integral_const_mul]
      rw [hrew, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc fun h2 hh2 ↦
          mul_nonneg ((div_pos hh1_pos hη0).trans hh2.1).le
            (risMaxGainPDF_nonneg N hL2 hLg h2)))]
      have h1_all : IntegrableOn (fun h2 : ℝ ↦ h2 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioc (δ / η) (D / η)) := by
        simpa using (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (by positivity : 0 ≤ D / η) (p := 1) (by omega)).mono_set
          fun (_ : ℝ) (hh : _ ∈ Set.Ioc _ _) ↦ ⟨(div_pos hδ hη0).trans hh.1, hh.2⟩
      have hsub_le : (∫ h2 in Set.Ioc (h1 / η) (D / η), h2 * risMaxGainPDF N L2 Lg h2) ≤
          C_int :=
        setIntegral_mono_set h1_all
          (ae_restrict_of_ae (Filter.Eventually.of_forall fun h2 ↦ by
            by_cases hh2_pos : 0 < h2
            · exact mul_nonneg hh2_pos.le (risMaxGainPDF_nonneg N hL2 hLg h2)
            · simp [risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hh2_pos)]))
          (Filter.Eventually.of_forall fun h2 hh2 ↦
            ⟨(div_lt_div_of_pos_right hh1.1 hη0).trans hh2.1, hh2.2⟩)
      calc ((1 - η + δ / h1) * ((1 / L1) * Real.exp (-h1 / L1))) *
            (∫ h2 in Set.Ioc (h1 / η) (D / η), h2 * risMaxGainPDF N L2 Lg h2)
          ≤ ((1 - η + δ / h1) * ((1 / L1) * Real.exp (-h1 / L1))) * C_int :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (1 - η) * C_int * ((1 / L1) * Real.exp (-h1 / L1)) +
              δ * C_int * (h1⁻¹ * ((1 / L1) * Real.exp (-h1 / L1))) := by
            rw [div_eq_mul_inv]; ring)
  exact hrec.trans (regionIID_double_integral_le hN hNeven hL1 hL2 hLg hδ hB hη0 hη1)

end Papers.arxiv_2301_13243
