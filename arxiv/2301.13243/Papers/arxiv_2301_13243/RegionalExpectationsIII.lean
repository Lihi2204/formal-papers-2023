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

public import Papers.arxiv_2301_13243.RegionalExpectationsII

import Papers.arxiv_2301_13243.RegionDoubleIntegrals

/-!
# Super Region III Conditional Expectations

This module derives the conditional-on-$\eta$ expectation upper bounds for Subregions III.A,
III.B, and III.C in Appendix C of Almasi and Jafarkhani (`arXiv:2301.13243v1`).

## Main declarations

* `Papers.arxiv_2301_13243.regionIIIA_cond_expected_le`,
  `Papers.arxiv_2301_13243.regionIIIB_cond_expected_le`,
  `Papers.arxiv_2301_13243.regionIIIC_cond_expected_le`: conditional-on-$\eta$ expectation
  bounds across Subregions III.A–III.C.

## Source correspondence

* `main.tex`:
  - Section IV.C and Appendix C (lines 278–291, 443–464).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Real
open scoped ENNReal NNReal Topology

private lemma ae_ne_Ioi_zero (c : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ≠ c :=
  ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton c))

/-- Conditional-on-$\eta$ expectation upper bound for Subregion III.A. -/
theorem regionIIIA_cond_expected_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    (∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIIIA B δ) P eps B δ p.1 p.2 (η * p.2)
      ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
      ≤ constC11 N L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
            ∑ k ∈ Finset.range ((3 * N + 4) / 2),
              (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) +
          constC12Repaired N L1 L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
            ∑ k ∈ Finset.range (3 * N / 2),
              (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro D
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul_delta hB hδ)
  have hrec := setIntegral_Ioi_Ioi_rect_le hN hNeven hL1 hL2 hLg
    (fun h1 _ ↦ h1)
    (measurable_regional_uncurry P eps B δ η (measurableSet_regionIIIA B δ))
    (integrable_regional_prod12 hN hNeven hL1 hL2 hLg hP heps hδ hB hη0 hη1
      (measurableSet_regionIIIA B δ))
    (fun h1 h2 _ _ ↦ regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _)
    (fun h1 h2 hh1 hh2 ↦ by
      by_cases h : RegionIIIA B δ h1 h2 (η * h2)
      · rw [regionalSnrLossPos_of_pos h]
        exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2.le hη1)
      · rw [regionalSnrLossPos_of_neg h]; linarith)
    (s2 := Set.Ioi (D / η)) measurableSet_Ioi
    (fun _ hh2 ↦ (div_pos hD_pos hη0).trans hh2)
    (s1 := fun h2 ↦ Set.Ioi h2) (fun _ _ ↦ measurableSet_Ioi)
    (fun _ hh2 _ hh1 ↦ ((div_pos hD_pos hη0).trans hh2).trans hh1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_Ioi_zero (D / η)]
        with h2 (hh2 : 0 < h2) hne hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
      refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
      have hb := regionIIIA_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
        hδ hB hreg
      rw [rvqRatio_mul_self hh2] at hb
      exact hnot (lt_of_le_of_ne hb.2.1 (Ne.symm hne)))
    (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_Ioi_zero h2]
        with h1 (hh1 : 0 < h1) hne
      rw [Set.indicator_apply]
      split_ifs with h1_gt
      · by_cases hreg : RegionIIIA B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos hreg]
          exact snrLossPos_le_regionIIIA hP heps hδ hB hh1.le (by positivity)
            (mul_le_of_le_one_left hh2_pos.le hη1) hreg
        · rw [regionalSnrLossPos_of_neg hreg]; exact hh1.le
      · exact le_of_eq (regionalSnrLossPos_of_neg fun hreg ↦
          h1_gt (lt_of_le_of_ne hreg.2 (Ne.symm hne))))
    (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
      have hrew : (fun h1 : ℝ ↦ h1 * ((1 / L1) * Real.exp (-h1 / L1)) *
          risMaxGainPDF N L2 Lg h2) =
          fun h1 : ℝ ↦ risMaxGainPDF N L2 Lg h2 * (h1 * ((1 / L1) * Real.exp (-h1 / L1))) :=
        funext fun h1 ↦ by ring
      rw [hrew]
      exact (integrableOn_Ioi_mul_exp_pdf hL1 hh2_pos.le).const_mul _)
    (by
      have hrew : (fun h2 : ℝ ↦ ∫ h1 in Set.Ioi h2, h1 * ((1 / L1) * Real.exp (-h1 / L1)) *
          risMaxGainPDF N L2 Lg h2) =
          fun h2 : ℝ ↦ (h2 ^ 1 * risMaxGainPDF N L2 Lg h2 +
            L1 * (h2 ^ 0 * risMaxGainPDF N L2 Lg h2)) * Real.exp (-h2 / L1) := funext fun h2 ↦ by
        by_cases hh2_pos : 0 < h2
        · rw [show (fun h1 : ℝ ↦ h1 * ((1 / L1) * Real.exp (-h1 / L1)) *
                risMaxGainPDF N L2 Lg h2) =
              fun h1 : ℝ ↦ risMaxGainPDF N L2 Lg h2 * (h1 * ((1 / L1) * Real.exp (-h1 / L1))) by
                funext h1; ring,
            integral_const_mul, integral_Ioi_mul_exp_pdf hL1 hh2_pos.le]
          simp only [pow_one, pow_zero, one_mul]; ring
        · simp [risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hh2_pos)]
      rw [hrew]
      have hsum := (integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg
        (div_pos hD_pos hη0) 1).add
        ((integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg
          (div_pos hD_pos hη0) 0).const_mul L1)
      refine hsum.mono' (hsum.aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : D / η < h2)
      have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
      have hf2 : 0 ≤ risMaxGainPDF N L2 Lg h2 := risMaxGainPDF_nonneg N hL2 hLg h2
      have hexp : Real.exp (-h2 / L1) ≤ 1 := Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hh2_pos.le) hL1.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
        abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hexp)
  exact hrec.trans (regionIIIA_double_integral_le hN hNeven hL1 hL2 hLg hδ hB hη0 hη1)

/-- Conditional-on-$\eta$ expectation upper bound for Subregion III.B. -/
theorem regionIIIB_cond_expected_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    (∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIIIB B δ) P eps B δ p.1 p.2 (η * p.2)
      ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
      ≤ constC11 N L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro D
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul_delta hB hδ)
  have hD_le : D ≤ D / η := by rw [le_div_iff₀ hη0]; nlinarith
  have hrec := setIntegral_Ioi_Ioi_rect_le hN hNeven hL1 hL2 hLg
    (fun _ h2 ↦ h2)
    (measurable_regional_uncurry P eps B δ η (measurableSet_regionIIIB B δ))
    (integrable_regional_prod12 hN hNeven hL1 hL2 hLg hP heps hδ hB hη0 hη1
      (measurableSet_regionIIIB B δ))
    (fun h1 h2 _ _ ↦ regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _)
    (fun h1 h2 hh1 hh2 ↦ by
      by_cases h : RegionIIIB B δ h1 h2 (η * h2)
      · rw [regionalSnrLossPos_of_pos h]
        exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2.le hη1)
      · rw [regionalSnrLossPos_of_neg h]; linarith)
    (s2 := Set.Ioi (D / η)) measurableSet_Ioi
    (fun _ hh2 ↦ (div_pos hD_pos hη0).trans hh2)
    (s1 := fun h2 ↦ Set.Ioc D h2) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ _ _ hh1 ↦ hD_pos.trans hh1.1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_Ioi_zero (D / η)]
        with h2 (hh2 : 0 < h2) hne hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
      refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
      have hb := regionIIIB_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
        hδ hB hreg
      rw [rvqRatio_mul_self hh2] at hb
      exact hnot (lt_of_le_of_ne hb.2.2.2 (Ne.symm hne)))
    (fun h2 (hh2 : D / η < h2) ↦ by
      have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_Ioi_zero D]
        with h1 (hh1 : 0 < h1) hne
      rw [Set.indicator_apply]
      split_ifs with h1_mem
      · by_cases hreg : RegionIIIB B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos hreg]
          exact snrLossPos_le_regionIIIB hP heps hδ hB hh1.le (by positivity)
            (mul_le_of_le_one_left hh2_pos.le hη1) hreg
        · rw [regionalSnrLossPos_of_neg hreg]; exact hh2_pos.le
      · refine le_of_eq (regionalSnrLossPos_of_neg fun hreg ↦ h1_mem ?_)
        have hb := regionIIIB_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2_pos.le hη1)
          hδ hB hreg
        exact ⟨lt_of_le_of_ne hb.2.1 (Ne.symm hne), hb.2.2.1⟩)
    (fun h2 _ ↦ IntegrableOn.congr_fun
      (((integrableOn_exp_pdf_Ioc L1 D h2).const_mul h2).const_mul
        (risMaxGainPDF N L2 Lg h2)) (fun h1 _ ↦ by ring) measurableSet_Ioc)
    (by
      have h1 : IntegrableOn (fun h2 : ℝ ↦ h2 ^ 1 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioi (D / η)) :=
        integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg (div_pos hD_pos hη0) 1
      have hm : AEStronglyMeasurable
          (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc D h2,
            h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2)
          (volume.restrict (Set.Ioi (D / η))) := by
        have hae : (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc D h2,
              h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2)
            =ᶠ[ae (volume.restrict (Set.Ioi (D / η)))]
            fun h2 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
              (Real.exp (-D / L1) - Real.exp (-h2 / L1)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : D / η < h2)
          have hDh2 : D < h2 := hD_le.trans_lt hh2
          rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
                risMaxGainPDF N L2 Lg h2) =
              fun h1 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
                ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
            integral_const_mul, integral_Ioc_exp_pdf hL1 hD_pos.le hDh2.le]
        exact ((IntegrableOn.congr_fun h1 (fun _ _ ↦ by rw [pow_one])
          measurableSet_Ioi).aestronglyMeasurable.mul (by fun_prop)).congr hae.symm
      refine h1.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : D / η < h2)
      have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
      have hrew : (∫ h1 in Set.Ioc D h2,
            h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          (h2 * risMaxGainPDF N L2 Lg h2) *
            (∫ h1 in Set.Ioc D h2, (1 / L1) * Real.exp (-h1 / L1)) := by
        rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
              risMaxGainPDF N L2 Lg h2) =
            fun h1 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) *
              ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
          integral_const_mul]
      have hf2 : 0 ≤ risMaxGainPDF N L2 Lg h2 := risMaxGainPDF_nonneg N hL2 hLg h2
      rw [hrew, pow_one, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc fun h1 _ ↦ by positivity))]
      exact mul_le_of_le_one_right (by positivity)
        (integral_Ioc_exp_pdf_le_one hL1 hD_pos.le (hD_le.trans hh2.le)))
  exact hrec.trans (regionIIIB_double_integral_le hN hNeven hL1 hL2 hLg hδ hB hη0 hη1)

/-- Conditional-on-$\eta$ expectation upper bound for Subregion III.C. -/
theorem regionIIIC_cond_expected_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    (∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIIIC B δ) P eps B δ p.1 p.2 (η * p.2)
      ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)))
      ≤ 2 * (constC11 N L2 Lg / L1) * D * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro D
  have hδD : δ ≤ D := le_two_pow_sub_one_mul_delta hB hδ
  have hD_pos : 0 < D := hδ.trans_le hδD
  have hrec := setIntegral_Ioi_Ioi_rect_le hN hNeven hL1 hL2 hLg
    (fun _ h2 ↦ 2 * h2)
    (measurable_regional_uncurry P eps B δ η (measurableSet_regionIIIC B δ))
    (integrable_regional_prod12 hN hNeven hL1 hL2 hLg hP heps hδ hB hη0 hη1
      (measurableSet_regionIIIC B δ))
    (fun h1 h2 _ _ ↦ regionalSnrLossPos_nonneg _ _ _ _ _ h1 h2 _)
    (fun h1 h2 hh1 hh2 ↦ by
      by_cases h : RegionIIIC B δ h1 h2 (η * h2)
      · rw [regionalSnrLossPos_of_pos h]
        exact snrLossPos_le_two_mul_add hP heps hδ hB hh1.le (by positivity)
          (mul_le_of_le_one_left hh2.le hη1)
      · rw [regionalSnrLossPos_of_neg h]; linarith)
    (s2 := Set.Ioi (D / η)) measurableSet_Ioi
    (fun _ hh2 ↦ (div_pos hD_pos hη0).trans hh2)
    (s1 := fun _ ↦ Set.Ioc δ D) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ _ _ hh1 ↦ hδ.trans hh1.1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_Ioi_zero (D / η)]
        with h2 (hh2 : 0 < h2) hne hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : 0 < h1)
      refine regionalSnrLossPos_of_neg fun hreg ↦ ?_
      have hb := regionIIIC_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2.le hη1)
        hδ hB hreg
      rw [rvqRatio_mul_self hh2] at hb
      exact hnot (lt_of_le_of_ne hb.2.2 (Ne.symm hne)))
    (fun h2 (hh2 : D / η < h2) ↦ by
      have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_Ioi_zero δ]
        with h1 (hh1 : 0 < h1) hne
      rw [Set.indicator_apply]
      split_ifs with h1_mem
      · by_cases hreg : RegionIIIC B δ h1 h2 (η * h2)
        · rw [regionalSnrLossPos_of_pos hreg]
          exact snrLossPos_le_regionIIIC hP heps hδ hB hh1.le (by positivity)
            (mul_le_of_le_one_left hh2_pos.le hη1) hreg
        · rw [regionalSnrLossPos_of_neg hreg]; linarith
      · refine le_of_eq (regionalSnrLossPos_of_neg fun hreg ↦ h1_mem ?_)
        have hb := regionIIIC_bounds hh1.le (by positivity) (mul_le_of_le_one_left hh2_pos.le hη1)
          hδ hB hreg
        exact ⟨lt_of_le_of_ne hb.2.1.1 (Ne.symm hne), hb.2.1.2⟩)
    (fun h2 _ ↦ IntegrableOn.congr_fun
      (((integrableOn_exp_pdf_Ioc L1 δ D).const_mul (2 * h2)).const_mul
        (risMaxGainPDF N L2 Lg h2)) (fun h1 _ ↦ by ring) measurableSet_Ioc)
    (by
      have h1 : IntegrableOn (fun h2 : ℝ ↦ h2 ^ 1 * risMaxGainPDF N L2 Lg h2)
          (Set.Ioi (D / η)) :=
        integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg (div_pos hD_pos hη0) 1
      have hm : AEStronglyMeasurable
          (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc δ D,
            2 * h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2)
          (volume.restrict (Set.Ioi (D / η))) := by
        have hrew : (fun h2 : ℝ ↦ ∫ h1 in Set.Ioc δ D,
              2 * h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
            fun h2 : ℝ ↦ (2 * (Real.exp (-δ / L1) - Real.exp (-D / L1))) *
              (h2 ^ 1 * risMaxGainPDF N L2 Lg h2) := funext fun h2 ↦ by
          rw [show (fun h1 : ℝ ↦ 2 * h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
                  risMaxGainPDF N L2 Lg h2) =
                fun h1 : ℝ ↦ (2 * h2 * risMaxGainPDF N L2 Lg h2) *
                  ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
            integral_const_mul, integral_Ioc_exp_pdf hL1 hδ.le hδD, pow_one]
          ring
        rw [hrew]
        exact h1.aestronglyMeasurable.const_mul _
      refine (h1.const_mul (2 * (D / L1))).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h2 (hh2 : D / η < h2)
      have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
      have hrew : (∫ h1 in Set.Ioc δ D,
            2 * h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
          (2 * h2 * risMaxGainPDF N L2 Lg h2) *
            (∫ h1 in Set.Ioc δ D, (1 / L1) * Real.exp (-h1 / L1)) := by
        rw [show (fun h1 : ℝ ↦ 2 * h2 * ((1 / L1) * Real.exp (-h1 / L1)) *
              risMaxGainPDF N L2 Lg h2) =
            fun h1 : ℝ ↦ (2 * h2 * risMaxGainPDF N L2 Lg h2) *
              ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
          integral_const_mul]
      have hf2 : 0 ≤ risMaxGainPDF N L2 Lg h2 := risMaxGainPDF_nonneg N hL2 hLg h2
      rw [hrew, pow_one, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc fun h1 _ ↦ by positivity))]
      have hf1_le := (integral_Ioc_exp_pdf_le_div hL1 hδ.le hδD).trans
        (div_le_div_of_nonneg_right (sub_le_self D hδ.le) hL1.le)
      exact (mul_le_mul_of_nonneg_left hf1_le (by positivity)).trans_eq (by ring))
  have h2 : (∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioc δ D,
        (2 * h2) * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
      2 * ∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioc δ D,
        h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun h2 _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun h1 _ ↦ by ring
  rw [h2] at hrec
  exact hrec.trans ((mul_le_mul_of_nonneg_left
    (regionIIIC_double_integral_h2_le hN hNeven hL1 hL2 hLg hδ hB hη0 hη1)
    (by norm_num)).trans_eq (by ring))

end Papers.arxiv_2301_13243
