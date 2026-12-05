module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Vexler, Alan D. Hutson, "A
   Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric
   Applications", arXiv:2303.07986, https://arxiv.org/abs/2303.07986. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07986.Characterization

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Joint-Calibration Characterization, Randomized-Test Expectations, and Two-Measure Sufficiency

Formalizes Propositions 2.2, 2.3, 2.4, and 2.5, Remark 2.1 (`Paper.tex:274-280`), and the
ancillarity corollary
(`Paper.tex:288-293`) of Section 2.2 (`\label{sc22}`, together with Appendix proofs at
`Paper.tex:1001-1055`) of Albert Vexler and Alan D. Hutson, *A Characterization of Most(More)
Powerful Test Statistics with Simple Nonparametric Applications* (`arXiv:2303.07986`), under
standard Lean axioms:

## Main declarations

- **Joint-calibration characterization and almost-everywhere uniqueness (Proposition 2.2)**:
  `Papers.arxiv_2303_07986.ae_eq_of_isRandomizedMostPowerfulStat_of_isCalibratedStat`,
  `Papers.arxiv_2303_07986.ae_eq_of_mostPowerful_of_isCalibratedStat`,
  `Papers.arxiv_2303_07986.isMostPowerfulStat_of_forall_isJointlyCalibratedStat`,
  `Papers.arxiv_2303_07986.proposition_2_2_randomized_iff`,
  `Papers.arxiv_2303_07986.proposition_2_2_iff`,
  `Papers.arxiv_2303_07986.isJointlyCalibratedStat_of_joint_density_ratio`,
  `Papers.arxiv_2303_07986.proposition_2_2_density_iff`.
- **Randomized-test expectation characterization and idempotent tests (Proposition 2.3 &
  Remark 2.1)**:
  `Papers.arxiv_2303_07986.isMostPowerfulStat_of_forall_test_integral_eq`,
  `Papers.arxiv_2303_07986.ae_eq_iff_forall_test_integral_eq`,
  `Papers.arxiv_2303_07986.proposition_2_3_randomized_iff`,
  `Papers.arxiv_2303_07986.proposition_2_3_iff`,
  `Papers.arxiv_2303_07986.remark_2_1_ae_eq_of_test_integral_eq`,
  `Papers.arxiv_2303_07986.indicator_one_rpow_eq`,
  `Papers.arxiv_2303_07986.ae_zero_or_one_iff_forall_rpow_integral_eq`,
  `Papers.arxiv_2303_07986.remark_2_1_idempotent_rpow_iff`,
  `Papers.arxiv_2303_07986.remark_2_1_idempotent_indicator_iff`.
- **Comparative power ordering and ancillarity under independence (Proposition 2.4)**:
  `Papers.arxiv_2303_07986.proposition_2_4_of_jointlyCalibrated`,
  `Papers.arxiv_2303_07986.proposition_2_4_of_joint_density_ratio`,
  `Papers.arxiv_2303_07986.corollary_ancillary_of_jointlyCalibrated_indep`.
- **Two-measure sufficiency equivalence (Proposition 2.5)**:
  `Papers.arxiv_2303_07986.proposition_2_5_eq_ae_iff`,
  `Papers.arxiv_2303_07986.proposition_2_5_mp_of_sufficient_calibrated`,
  `Papers.arxiv_2303_07986.proposition_2_5_randomized_iff`,
  `Papers.arxiv_2303_07986.proposition_2_5_iff`.

## Source correspondence

- `Paper.tex` lines 258–320 and lines 1001–1055 (Appendix).

## Formalization Notes

In `Paper.tex:258-261` and `Paper.tex:270-273`, the informal
normalization convention of `Paper.tex:167` ($T = W(S) = \Lambda$) is left implicit; pairing
optimality with `IsCalibratedStat` yields the exact `iff` equivalences proved here
(`ErrataVerification.lean`).
-/

public section

namespace Papers.arxiv_2303_07986

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

/-! ### 0. Joint-Calibration Characterization and Almost-Everywhere Uniqueness -/

section Proposition2_2

private lemma exists_statThresholdTest_testPower_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {T : Ω → ℝ} (hT_meas : Measurable T)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∃ γ ∈ Icc (0 : ℝ) 1, testPower (statThresholdTest T C γ) P₀ = α := by
  let μT : Measure ℝ := P₀.map T
  have : IsProbabilityMeasure μT :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  let C : ℝ := μT.quantile (1 - α)
  have hIio := μT.measureReal_Iio_quantile_le (sub_pos.mpr hα.2)
  have hIic : 1 - α ≤ μT.real (Iic C) := by
    have h := μT.le_cdf_quantile (sub_lt_self 1 hα.1); rwa [cdf_eq_real] at h
  have hIoi : μT.real (Ioi C) ≤ α := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; linarith
  have hIci_eq : μT.real (Ici C) = 1 - μT.real (Iio C) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  have hIci_union : Ici C = {C} ∪ Ioi C := by ext y; simp [le_iff_eq_or_lt, eq_comm]
  have hIci_add : μT.real (Ici C) = μT.real {C} + μT.real (Ioi C) := by
    rw [hIci_union, measureReal_union (by simp) measurableSet_Ioi]
  have hα_hi : α ≤ μT.real (Ioi C) + μT.real {C} := by linarith
  let γ : ℝ := if μT.real {C} = 0 then 0 else (α - μT.real (Ioi C)) / μT.real {C}
  have hγ : γ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [γ]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos := lt_of_le_of_ne (measureReal_nonneg (μ := μT)) (Ne.symm h0)
      exact ⟨div_nonneg (sub_nonneg.mpr hIoi) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  refine ⟨C, γ, hγ, ?_⟩
  have hdecomp : statThresholdTest T C γ =
      fun ω ↦ (T ⁻¹' Ioi C).indicator (1 : Ω → ℝ) ω +
        γ * (T ⁻¹' {C}).indicator (1 : Ω → ℝ) ω := by
    ext ω
    rw [statThresholdTest_apply]
    by_cases hgt : C < T ω
    · have hne : T ω ≠ C := hgt.ne'; simp [hgt, hne]
    · by_cases heq : T ω = C
      · simp [heq]
      · simp [hgt, heq]
  have hm_ioi : MeasurableSet (T ⁻¹' Ioi C) := hT_meas measurableSet_Ioi
  have hm_eq : MeasurableSet (T ⁻¹' ({C} : Set ℝ)) := hT_meas (measurableSet_singleton C)
  rw [testPower_def, hdecomp,
    integral_add ((isRandomizedTest_indicator_one hm_ioi).integrable P₀)
      (((isRandomizedTest_indicator_one hm_eq).integrable P₀).const_mul γ),
    integral_indicator_one hm_ioi, integral_const_mul, integral_indicator_one hm_eq,
    ← map_measureReal_apply hT_meas measurableSet_Ioi,
    ← map_measureReal_apply hT_meas (measurableSet_singleton C)]
  dsimp only [μT, γ]
  split_ifs with h0
  · rw [h0, mul_zero, add_zero]
    linarith
  · rw [div_mul_cancel₀ _ h0]
    ring

/-- General almost-everywhere uniqueness of calibrated most powerful statistics: on any probability
space (without atomlessness assumptions), if $P_1 = \Lambda \cdot P_0$ and $T \ge 0$ satisfies
`IsRandomizedMostPowerfulStat` and `IsCalibratedStat`, then $T = \Lambda$ $P_0$-almost everywhere.
-/
theorem ae_eq_of_isRandomizedMostPowerfulStat_of_isCalibratedStat {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T)
    (hrmp : IsRandomizedMostPowerfulStat P₀ P₁ T) (hcal : IsCalibratedStat P₀ P₁ T) :
    T =ᵐ[P₀] Λ := by
  have hT_int : Integrable T P₀ := integrable_of_isCalibratedStat hT_meas hT_nonneg hcal
  have hΛ_int : Integrable Λ P₀ := by
    refine ⟨hΛ_meas.aestronglyMeasurable, ?_⟩
    have hae_enorm : (fun ω ↦ ‖Λ ω‖ₑ) =ᵐ[P₀] fun ω ↦ ENNReal.ofReal (Λ ω) :=
      hΛ_nonneg.mono fun _ hω ↦ by
        dsimp only [Pi.zero_apply] at hω ⊢
        exact Real.eNorm_of_nonneg hω
    have hlint : ∫⁻ ω, ‖Λ ω‖ₑ ∂P₀ = P₁ univ := by
      rw [lintegral_congr_ae hae_enorm, ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ, ← hP₁]
    rw [HasFiniteIntegral, hlint]; exact measure_lt_top P₁ univ
  have hP₁_int : ∀ φ : Ω → ℝ, IsRandomizedTest φ → ∫ ω, φ ω ∂P₁ = ∫ ω, φ ω * Λ ω ∂P₀ := by
    intro φ _
    rw [hP₁, integral_withDensity_eq_integral_toReal_smul hΛ_meas.ennreal_ofReal
      (ae_of_all P₀ fun _ ↦ ENNReal.ofReal_lt_top) φ]
    refine integral_congr_ae (hΛ_nonneg.mono fun ω hω ↦ ?_)
    dsimp only [Pi.zero_apply] at hω ⊢
    rw [ENNReal.toReal_ofReal hω, smul_eq_mul, mul_comm]
  have hint_bdd : ∀ {f : Ω → ℝ}, Integrable f P₀ → ∀ {φ : Ω → ℝ}, IsRandomizedTest φ →
      Integrable (fun ω ↦ φ ω * f ω) P₀ := fun {_} hf {_} hφ ↦
    hf.bdd_mul hφ.measurable.aestronglyMeasurable
      (ae_of_all P₀ fun ω ↦ by rw [Real.norm_of_nonneg (hφ.nonneg ω)]; exact hφ.le_one ω)
  have hrat : ∀ r : ℚ, 0 ≤ (r : ℝ) →
      ∀ᵐ ω ∂P₀, (Λ ω - (r : ℝ)) *
        ((Λ ⁻¹' Ioi (r : ℝ)).indicator (1 : Ω → ℝ) ω -
          (T ⁻¹' Ioi (r : ℝ)).indicator 1 ω) = 0 := by
    intro r _
    set q : ℝ := (r : ℝ)
    let φΛ : Ω → ℝ := (Λ ⁻¹' Ioi q).indicator 1
    let φT : Ω → ℝ := (T ⁻¹' Ioi q).indicator 1
    have hφΛ : IsRandomizedTest φΛ := isRandomizedTest_indicator_one (hΛ_meas measurableSet_Ioi)
    have hφT : IsRandomizedTest φT := isRandomizedTest_indicator_one (hT_meas measurableSet_Ioi)
    have hpt : ∀ ω, 0 ≤ (Λ ω - q) * (φΛ ω - φT ω) := fun ω ↦ by
      have h := sub_mul_indicator_gt_sub_nonneg (Λ ω) q (hφT.mem_Icc ω)
      by_cases hω : q < Λ ω <;> simpa [φΛ, hω] using h
    have hgap_int : Integrable (fun ω ↦ (Λ ω - q) * (φΛ ω - φT ω)) P₀ := by
      have hexp : (fun ω ↦ (Λ ω - q) * (φΛ ω - φT ω)) =
          fun ω ↦ (φΛ ω * Λ ω - φT ω * Λ ω) - q * (φΛ ω - φT ω) := funext fun _ ↦ by ring
      rw [hexp]
      exact ((hint_bdd hΛ_int hφΛ).sub (hint_bdd hΛ_int hφT)).sub
        (((hφΛ.integrable P₀).sub (hφT.integrable P₀)).const_mul q)
    have hgap_eq : ∫ ω, (Λ ω - q) * (φΛ ω - φT ω) ∂P₀ =
        (∫ ω, φΛ ω * (Λ ω - q) ∂P₀) - (∫ ω, φT ω * (T ω - q) ∂P₀) := by
      have hexp : (fun ω ↦ (Λ ω - q) * (φΛ ω - φT ω)) =
          fun ω ↦ (φΛ ω * Λ ω - φΛ ω * q) - (φT ω * Λ ω - φT ω * q) := funext fun _ ↦ by ring
      have h1 : Integrable (fun ω ↦ φΛ ω * Λ ω - φΛ ω * q) P₀ :=
        (hint_bdd hΛ_int hφΛ).sub ((hφΛ.integrable P₀).mul_const q)
      have h2 : Integrable (fun ω ↦ φT ω * Λ ω - φT ω * q) P₀ :=
        (hint_bdd hΛ_int hφT).sub ((hφT.integrable P₀).mul_const q)
      have hφT_cal : ∫ ω, φT ω * Λ ω ∂P₀ = ∫ ω, φT ω * T ω ∂P₀ := by
        rw [← hP₁_int φT hφT]
        have hc := integral_comp_eq_of_isCalibratedStat hT_meas hT_nonneg hcal
          (h := (Ioi q).indicator (1 : ℝ → ℝ)) (measurable_one.indicator measurableSet_Ioi)
        have hcomp_ind : ∀ ω, (Ioi q).indicator (1 : ℝ → ℝ) (T ω) = φT ω := fun ω ↦ by
          by_cases h : q < T ω <;> simp [φT, h]
        simp_rw [hcomp_ind] at hc
        exact hc
      rw [hexp, integral_sub h1 h2,
        integral_sub (hint_bdd hΛ_int hφΛ) ((hφΛ.integrable P₀).mul_const q),
        integral_sub (hint_bdd hΛ_int hφT) ((hφT.integrable P₀).mul_const q),
        hφT_cal,
        ← integral_sub (hint_bdd hT_int hφT) ((hφT.integrable P₀).mul_const q),
        ← integral_sub (hint_bdd hΛ_int hφΛ) ((hφΛ.integrable P₀).mul_const q)]
      congr 1 <;> (congr 1 with ω; ring)
    have hle_excess : ∫ ω, φΛ ω * (Λ ω - q) ∂P₀ ≤ ∫ ω, φT ω * (T ω - q) ∂P₀ := by
      let α : ℝ := testPower φΛ P₀
      have hα_mem : α ∈ Icc (0 : ℝ) 1 := hφΛ.testPower_mem_Icc P₀
      rcases eq_or_lt_of_le hα_mem.1 with hα0 | hα_pos
      · have hα0' : ∫ ω, φΛ ω ∂P₀ = 0 := by
          rw [← testPower_def]; exact hα0.symm
        have hφΛ_zero : φΛ =ᵐ[P₀] 0 :=
          (integral_eq_zero_iff_of_nonneg hφΛ.nonneg (hφΛ.integrable P₀)).mp hα0'
        have hLHS : ∫ ω, φΛ ω * (Λ ω - q) ∂P₀ = 0 :=
          integral_eq_zero_of_ae (hφΛ_zero.mono fun ω hω ↦ by
            dsimp only [Pi.zero_apply] at hω ⊢; rw [hω, zero_mul])
        rw [hLHS]
        refine integral_nonneg fun ω ↦ ?_
        by_cases hω : q < T ω
        · simp [φT, hω, sub_nonneg.mpr hω.le]
        · simp [φT, hω]
      · rcases eq_or_lt_of_le hα_mem.2 with hα1 | hα_lt1
        · have h1_sub : ∫ ω, (1 - φΛ ω) ∂P₀ = 0 := by
            rw [integral_sub (integrable_const 1) (hφΛ.integrable P₀), integral_const,
              probReal_univ, one_smul, ← testPower_def]
            change 1 - α = 0
            rw [hα1, sub_self]
          have hφΛ_one : φΛ =ᵐ[P₀] 1 := by
            have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr (hφΛ.le_one ω))
              ((integrable_const 1).sub (hφΛ.integrable P₀))).mp h1_sub
            filter_upwards [h0] with ω hω
            dsimp at hω ⊢; linarith
          have hLHS : ∫ ω, φΛ ω * (Λ ω - q) ∂P₀ = 1 - q := by
            have hae : (fun ω ↦ φΛ ω * (Λ ω - q)) =ᵐ[P₀] fun ω ↦ Λ ω - q :=
              hφΛ_one.mono fun ω hω ↦ by
                dsimp only [Pi.one_apply] at hω ⊢; rw [hω, one_mul]
            have hΛ1 : ∫ ω, Λ ω ∂P₀ = 1 := by
              have h := hP₁_int (fun _ ↦ 1) (isRandomizedTest_const ⟨zero_le_one, le_rfl⟩)
              simpa using h.symm
            rw [integral_congr_ae hae, integral_sub hΛ_int (integrable_const q), hΛ1,
              integral_const, probReal_univ, one_smul]
          have hT1 : ∫ ω, T ω ∂P₀ = 1 := by
            have h := integral_comp_eq_of_isCalibratedStat hT_meas hT_nonneg hcal
              (h := fun _ ↦ 1) measurable_const
            simpa using h.symm
          have h1_le_φT : ∀ ω, T ω - q ≤ φT ω * (T ω - q) := fun ω ↦ by
            by_cases hω : q < T ω
            · simp [φT, hω]
            · have hz : φT ω = 0 := by simp [φT, hω]
              rw [hz, zero_mul]
              linarith [not_lt.mp hω]
          have hRHS : 1 - q ≤ ∫ ω, φT ω * (T ω - q) ∂P₀ := by
            have hTq_int : Integrable (fun ω ↦ T ω - q) P₀ := hT_int.sub (integrable_const q)
            have hφTq_int : Integrable (fun ω ↦ φT ω * (T ω - q)) P₀ :=
              ((hint_bdd hT_int hφT).sub ((hφT.integrable P₀).mul_const q)).congr
                (ae_of_all _ fun _ ↦ by dsimp; ring)
            have hmono := integral_mono hTq_int hφTq_int h1_le_φT
            rwa [integral_sub hT_int (integrable_const q), hT1, integral_const,
              probReal_univ, one_smul] at hmono
          linarith
        · obtain ⟨C, γ, hγ, hψ_size⟩ :=
            exists_statThresholdTest_testPower_eq (P₀ := P₀) hT_meas ⟨hα_pos, hα_lt1⟩
          let ψ : Ω → ℝ := statThresholdTest T C γ
          have hψ_rand : IsRandomizedTest ψ := isRandomizedTest_statThresholdTest hT_meas C hγ
          have hmp := (isMostPowerfulTest_iff.mp (hrmp C γ hγ)).2.2 φΛ hφΛ (le_of_eq hψ_size.symm)
          have hψ_cal : ∫ ω, ψ ω ∂P₁ = ∫ ω, ψ ω * T ω ∂P₀ := by
            simpa [ψ, statThresholdTest_apply] using
              integral_comp_eq_of_isCalibratedStat hT_meas hT_nonneg hcal
                (h := statThresholdTest id C γ)
                (isRandomizedTest_statThresholdTest measurable_id C hγ).measurable
          have h1 : ∫ ω, φΛ ω * (Λ ω - q) ∂P₀ = testPower φΛ P₁ - q * α := by
            have hexp : (fun ω ↦ φΛ ω * (Λ ω - q)) = fun ω ↦ φΛ ω * Λ ω - q * φΛ ω :=
              funext fun _ ↦ by ring
            rw [hexp, integral_sub (hint_bdd hΛ_int hφΛ) ((hφΛ.integrable P₀).const_mul q),
              ← hP₁_int φΛ hφΛ, integral_const_mul, ← testPower_def, ← testPower_def]
          have h2 : testPower ψ P₁ - q * α = ∫ ω, ψ ω * (T ω - q) ∂P₀ := by
            have hexp : (fun ω ↦ ψ ω * (T ω - q)) = fun ω ↦ ψ ω * T ω - q * ψ ω :=
              funext fun _ ↦ by ring
            rw [hexp, integral_sub (hint_bdd hT_int hψ_rand) ((hψ_rand.integrable P₀).const_mul q),
              ← hψ_cal, integral_const_mul, ← hψ_size, ← testPower_def, ← testPower_def]
          have h3 : ∫ ω, ψ ω * (T ω - q) ∂P₀ ≤ ∫ ω, φT ω * (T ω - q) ∂P₀ := by
            refine integral_mono
              ((hint_bdd hT_int hψ_rand).sub ((hψ_rand.integrable P₀).mul_const q) |>.congr
                (ae_of_all _ fun _ ↦ by dsimp; ring))
              ((hint_bdd hT_int hφT).sub ((hφT.integrable P₀).mul_const q) |>.congr
                (ae_of_all _ fun _ ↦ by dsimp; ring))
              fun ω ↦ ?_
            have h := sub_mul_indicator_gt_sub_nonneg (T ω) q (hψ_rand.mem_Icc ω)
            have h' : 0 ≤ (T ω - q) * (φT ω - ψ ω) := by
              by_cases hω : q < T ω <;> simpa [φT, hω] using h
            linarith [show (T ω - q) * (φT ω - ψ ω) = φT ω * (T ω - q) - ψ ω * (T ω - q) by ring]
          linarith
    have hgap_zero : ∫ ω, (Λ ω - q) * (φΛ ω - φT ω) ∂P₀ = 0 :=
      le_antisymm (by linarith [hgap_eq, hle_excess]) (integral_nonneg hpt)
    exact (integral_eq_zero_iff_of_nonneg hpt hgap_int).mp hgap_zero
  have hall : ∀ᵐ ω ∂P₀, ∀ r : ℚ, 0 ≤ (r : ℝ) →
      (Λ ω - (r : ℝ)) * ((Λ ⁻¹' Ioi (r : ℝ)).indicator (1 : Ω → ℝ) ω -
        (T ⁻¹' Ioi (r : ℝ)).indicator 1 ω) = 0 :=
    ae_all_iff.mpr fun r ↦ by
      by_cases hr : 0 ≤ (r : ℝ)
      · exact (hrat r hr).mono fun _ hω _ ↦ hω
      · exact ae_of_all _ fun _ h ↦ (hr h).elim
  filter_upwards [hΛ_nonneg, hT_nonneg, hall] with ω hΛω hTω hω
  dsimp only [Pi.zero_apply] at hΛω hTω
  rcases lt_trichotomy (T ω) (Λ ω) with hlt | heq | hgt
  · exfalso
    obtain ⟨r, hTr, hrΛ⟩ := exists_rat_btwn hlt
    have hr0 : 0 ≤ (r : ℝ) := le_trans hTω hTr.le
    have hz := hω r hr0
    have hmemΛ : (r : ℝ) < Λ ω := hrΛ
    have hnotT : ¬ (r : ℝ) < T ω := not_lt.mpr hTr.le
    simp only [mem_preimage, mem_Ioi, hmemΛ, indicator_of_mem, Pi.one_apply, hnotT,
      not_false_eq_true, indicator_of_notMem, sub_zero, mul_one] at hz
    linarith
  · exact heq
  · exfalso
    obtain ⟨r, hΛr, hrT⟩ := exists_rat_btwn hgt
    have hr0 : 0 ≤ (r : ℝ) := le_trans hΛω hΛr.le
    have hz := hω r hr0
    have hnotΛ : ¬ (r : ℝ) < Λ ω := not_lt.mpr hΛr.le
    have hmemT : (r : ℝ) < T ω := hrT
    simp only [mem_preimage, mem_Ioi, hnotΛ, not_false_eq_true, indicator_of_notMem, hmemT,
      indicator_of_mem, Pi.one_apply, zero_sub, mul_neg, mul_one, neg_eq_zero] at hz
    linarith

/-- Atomless specialization of almost-everywhere uniqueness: if $T \ge 0$ has no atoms under
$P_0$ and satisfies `IsMostPowerfulStat` and `IsCalibratedStat`, then $T = \Lambda$ $P_0$-almost
everywhere. -/
theorem ae_eq_of_mostPowerful_of_isCalibratedStat {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T)
    (hatom : ∀ c : ℝ, P₀ {ω | T ω = c} = 0)
    (hmp : IsMostPowerfulStat P₀ P₁ T) (hcal : IsCalibratedStat P₀ P₁ T) :
    T =ᵐ[P₀] Λ :=
  ae_eq_of_isRandomizedMostPowerfulStat_of_isCalibratedStat hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg
    (hmp.isRandomizedMostPowerfulStat_of_atomless
      (hP₁ ▸ withDensity_absolutelyContinuous _ _) hT_meas hatom) hcal

private lemma isMostPowerfulStat_of_ae_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hT_ae : T =ᵐ[P₀] Λ) :
    IsMostPowerfulStat P₀ P₁ T := by
  have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) := by
    rw [hP₁]
    refine withDensity_congr_ae (hT_ae.symm.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω]
  exact isMostPowerfulStat_of_withDensity hP₁_T hT_meas hT_nonneg

private lemma isRandomizedMostPowerfulStat_of_ae_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hT_ae : T =ᵐ[P₀] Λ) :
    IsRandomizedMostPowerfulStat P₀ P₁ T := by
  have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) := by
    rw [hP₁]
    refine withDensity_congr_ae (hT_ae.symm.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω]
  exact isRandomizedMostPowerfulStat_of_withDensity hP₁_T hT_meas hT_nonneg

/-- Sufficiency of universal joint calibration for `IsMostPowerfulStat`: if $(T, A)$ is jointly
calibrated for every measurable $A : \Omega \to \mathbb{R}$, then $T$ is most powerful. -/
theorem isMostPowerfulStat_of_forall_isJointlyCalibratedStat {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T)
    (hjoint : ∀ A : Ω → ℝ, Measurable A → IsJointlyCalibratedStat P₀ P₁ T A) :
    IsMostPowerfulStat P₀ P₁ T :=
  isMostPowerfulStat_of_ae_eq_withDensity hP₁ hT_meas hT_nonneg
    (ae_eq_of_isJointlyCalibratedStat_self hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg
      (hjoint Λ hΛ_meas))

/-- General probability-space joint-calibration characterization (without atomlessness): a
measurable $P_0$-almost-everywhere nonnegative statistic $T$ satisfies
`IsRandomizedMostPowerfulStat` and `IsCalibratedStat` if and only if $(T, A)$ is jointly calibrated
for every measurable $A : \Omega \to \mathbb{R}$. -/
theorem proposition_2_2_randomized_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) :
    IsRandomizedMostPowerfulStat P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T ↔
      ∀ A : Ω → ℝ, Measurable A → IsJointlyCalibratedStat P₀ P₁ T A := by
  refine ⟨fun ⟨hrmp, hcal⟩ ↦ ?_, fun hjoint ↦ ?_⟩
  · exact (isJointlyCalibratedStat_iff_ae_eq_of_withDensity hP₁ hΛ_meas hΛ_nonneg hT_meas
      hT_nonneg).mpr (ae_eq_of_isRandomizedMostPowerfulStat_of_isCalibratedStat hP₁ hΛ_meas
      hΛ_nonneg hT_meas hT_nonneg hrmp hcal)
  · have hT_ae := (isJointlyCalibratedStat_iff_ae_eq_of_withDensity hP₁ hΛ_meas hΛ_nonneg hT_meas
      hT_nonneg).mp hjoint
    exact ⟨isRandomizedMostPowerfulStat_of_ae_eq_withDensity hP₁ hT_meas hT_nonneg hT_ae,
      (hjoint (fun _ ↦ 0) measurable_const).isCalibratedStat hT_meas measurable_const⟩

/-- Non-randomized joint-calibration characterization for atomless test statistics: $T$ is most
powerful and calibrated if and only if $(T, A)$ is jointly calibrated for every measurable
$A : \Omega \to \mathbb{R}$. -/
theorem proposition_2_2_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T)
    (hatom : ∀ c : ℝ, P₀ {ω | T ω = c} = 0) :
    IsMostPowerfulStat P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T ↔
      ∀ A : Ω → ℝ, Measurable A → IsJointlyCalibratedStat P₀ P₁ T A := by
  refine ⟨fun ⟨hmp, hcal⟩ ↦ ?_, fun hjoint ↦ ?_⟩
  · exact (isJointlyCalibratedStat_iff_ae_eq_of_withDensity hP₁ hΛ_meas hΛ_nonneg hT_meas
      hT_nonneg).mpr (ae_eq_of_mostPowerful_of_isCalibratedStat hP₁ hΛ_meas hΛ_nonneg hT_meas
      hT_nonneg hatom hmp hcal)
  · exact ⟨isMostPowerfulStat_of_forall_isJointlyCalibratedStat hP₁ hΛ_meas hΛ_nonneg hT_meas
      hT_nonneg hjoint,
      (hjoint (fun _ ↦ 0) measurable_const).isCalibratedStat hT_meas measurable_const⟩

/-- Converse joint-density bridge: if $(T, A)_\ast P_k = f_k^{T, A} \cdot \lambda_2$ with
$T \ge 0$ under $P_0, P_1$ and $f_1^{T, A}(u, v) = u\,f_0^{T, A}(u, v)$ on
$[0, \infty) \times \mathbb{R}$, then $(T, A)$ is jointly calibrated. -/
theorem isJointlyCalibratedStat_of_joint_density_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T A : Ω → ℝ} {f₀_joint f₁_joint : ℝ × ℝ → ℝ}
    (hT_meas : Measurable T) (hA_meas : Measurable A)
    (hT_nonneg₀ : 0 ≤ᵐ[P₀] T) (hT_nonneg₁ : 0 ≤ᵐ[P₁] T)
    (hf₀_j_meas : Measurable f₀_joint) (hf₁_j_meas : Measurable f₁_joint)
    (hf₀_j_nonneg : 0 ≤ f₀_joint) (hf₁_j_nonneg : 0 ≤ f₁_joint)
    (hmap₀ : P₀.map (fun ω ↦ (T ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₀_joint p)))
    (hmap₁ : P₁.map (fun ω ↦ (T ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₁_joint p)))
    (h_eq : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), f₁_joint p = p.1 * f₀_joint p) :
    IsJointlyCalibratedStat P₀ P₁ T A := by
  have hS_meas : MeasurableSet (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have h_ae_zero : ∀ {P : Measure Ω} {f : ℝ × ℝ → ℝ},
      0 ≤ᵐ[P] T → 0 ≤ f → Measurable f →
      P.map (fun ω ↦ (T ω, A ω)) = volume.withDensity (fun p ↦ ENNReal.ofReal (f p)) →
      ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 < 0 → f p = 0 := by
    intro P f hnn hf_nn hf_m hmap
    have hnull : P (T ⁻¹' Iio 0) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hnn.mono fun _ hω hlt ↦ not_lt_of_ge hω hlt)
    have hvol : volume.withDensity (fun p ↦ ENNReal.ofReal (f p))
        (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [← hmap, Measure.map_apply (hT_meas.prodMk hA_meas) hS_meas,
        show (fun ω ↦ (T ω, A ω)) ⁻¹' (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) = T ⁻¹' Iio 0 by ext; simp,
        hnull]
    rw [withDensity_apply _ hS_meas, lintegral_eq_zero_iff hf_m.ennreal_ofReal,
      EventuallyEq, ae_restrict_iff' hS_meas] at hvol
    filter_upwards [hvol] with p hp hlt
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hp ⟨hlt, mem_univ _⟩)) (hf_nn p)
  have hm_pos : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (max p.1 0) :=
    (measurable_fst.max measurable_const).ennreal_ofReal
  rw [isJointlyCalibratedStat_iff, hmap₁, hmap₀,
    ← withDensity_mul volume hf₀_j_meas.ennreal_ofReal hm_pos]
  refine withDensity_congr_ae ?_
  filter_upwards [h_ae_zero hT_nonneg₀ hf₀_j_nonneg hf₀_j_meas hmap₀,
    h_ae_zero hT_nonneg₁ hf₁_j_nonneg hf₁_j_meas hmap₁] with p hp₀ hp₁
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hf₀_j_nonneg p)]
  congr 1
  rcases le_or_gt 0 p.1 with hge | hlt
  · rw [max_eq_left hge, mul_comm, h_eq p ⟨hge, mem_univ _⟩]
  · rw [hp₀ hlt, hp₁ hlt, zero_mul]

/-- Equivalence between `IsJointlyCalibratedStat` and the pointwise Lebesgue density identity
$f_1^{T, A}(u, v) = u\,f_0^{T, A}(u, v)$ on $[0, \infty) \times \mathbb{R}$. -/
theorem proposition_2_2_density_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T A : Ω → ℝ} {f₀_joint f₁_joint : ℝ × ℝ → ℝ}
    (hT_meas : Measurable T) (hA_meas : Measurable A)
    (hT_nonneg₀ : 0 ≤ᵐ[P₀] T) (hT_nonneg₁ : 0 ≤ᵐ[P₁] T)
    (hf₀_j_meas : Measurable f₀_joint) (hf₁_j_meas : Measurable f₁_joint)
    (hf₀_j_nonneg : 0 ≤ f₀_joint) (hf₁_j_nonneg : 0 ≤ f₁_joint)
    (hf₀_j_cont : ContinuousOn f₀_joint (Ici 0 ×ˢ univ))
    (hf₁_j_cont : ContinuousOn f₁_joint (Ici 0 ×ˢ univ))
    (hmap₀ : P₀.map (fun ω ↦ (T ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₀_joint p)))
    (hmap₁ : P₁.map (fun ω ↦ (T ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₁_joint p))) :
    IsJointlyCalibratedStat P₀ P₁ T A ↔
      ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), f₁_joint p = p.1 * f₀_joint p :=
  ⟨fun hjoint ↦ eqOn_Ici_prod_fst_mul_of_isJointlyCalibratedStat_withDensity hjoint
    hf₀_j_meas hf₁_j_meas hf₀_j_nonneg hf₁_j_nonneg hf₀_j_cont hf₁_j_cont hmap₀ hmap₁,
   isJointlyCalibratedStat_of_joint_density_ratio hT_meas hA_meas hT_nonneg₀ hT_nonneg₁
    hf₀_j_meas hf₁_j_meas hf₀_j_nonneg hf₁_j_nonneg hmap₀ hmap₁⟩

end Proposition2_2

/-! ### 1. Randomized-Test Expectation Characterization and Idempotent Tests -/

section Proposition2_3_and_Remark2_1

private lemma integrable_mul_of_isRandomizedTest {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f P) (hg : IsRandomizedTest g) :
    Integrable (fun ω ↦ g ω * f ω) P :=
  hf.bdd_mul hg.measurable.aestronglyMeasurable
    (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hg.nonneg ω)]; exact hg.le_one ω)

private lemma integral_indicator_one_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} (hE : MeasurableSet E) (f : Ω → ℝ) :
    ∫ ω, E.indicator 1 ω * f ω ∂P = ∫ ω in E, f ω ∂P := by
  rw [← integral_indicator hE]; congr 1 with ω; by_cases hω : ω ∈ E <;> simp [hω]

private lemma integral_eq_integral_mul_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {Λ : Ω → ℝ}
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (g : Ω → ℝ) :
    ∫ ω, g ω ∂P₁ = ∫ ω, g ω * Λ ω ∂P₀ := by
  rw [hP₁, integral_withDensity_eq_integral_toReal_smul hΛ_meas.ennreal_ofReal
    (ae_of_all P₀ fun _ ↦ ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (hΛ_nonneg.mono fun ω hω ↦ ?_)
  dsimp only [Pi.zero_apply] at hω ⊢
  rw [ENNReal.toReal_ofReal hω, smul_eq_mul, mul_comm]

private lemma integrable_of_withDensity_prob {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁] {Λ : Ω → ℝ}
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) : Integrable Λ P₀ := by
  refine ⟨hΛ_meas.aestronglyMeasurable, ?_⟩
  have h_enorm : (fun ω ↦ ‖Λ ω‖ₑ) =ᵐ[P₀] fun ω ↦ ENNReal.ofReal (Λ ω) :=
    hΛ_nonneg.mono fun _ hω ↦ by
      dsimp only [Pi.zero_apply] at hω ⊢
      exact Real.eNorm_of_nonneg hω
  have h_lint : ∫⁻ ω, ‖Λ ω‖ₑ ∂P₀ = P₁ univ := by
    rw [lintegral_congr_ae h_enorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hP₁]
  rw [HasFiniteIntegral, h_lint]; exact measure_lt_top P₁ univ

/-- If $\mathbb{E}_1[g(D)] = \mathbb{E}_0[g(D) T(D)]$ holds for every randomized test
$g : \Omega \to [0, 1]$, then $T$ is a most powerful test statistic without requiring atomlessness
or Lebesgue densities. -/
theorem isMostPowerfulStat_of_forall_test_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → ℝ} (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hT_int : Integrable T P₀)
    (h_eq : ∀ g : Ω → ℝ, IsRandomizedTest g → ∫ ω, g ω ∂P₁ = ∫ ω, g ω * T ω ∂P₀) :
    IsMostPowerfulStat P₀ P₁ T := by
  have hac : P₁ ≪ P₀ := Measure.AbsolutelyContinuous.mk fun E hE hE₀ ↦ by
    have h1 := h_eq (E.indicator 1) (isRandomizedTest_indicator_one hE)
    rw [integral_indicator_one hE, integral_indicator_one_mul_eq hE,
      Measure.restrict_eq_zero.mpr hE₀, integral_zero_measure] at h1
    exact (measureReal_eq_zero_iff (measure_ne_top P₁ E)).mp h1
  have h_dom : ∀ {S : Set Ω}, MeasurableSet S → ∀ C : ℝ,
      (∀ φ : Ω → ℝ, IsRandomizedTest φ →
        ∀ ω, 0 ≤ (T ω - C) * (S.indicator (1 : Ω → ℝ) ω - φ ω)) →
      (C < 0 → S.indicator (1 : Ω → ℝ) =ᵐ[P₀] 1) →
      IsMostPowerfulTest P₀ P₁ (testPower (S.indicator 1) P₀) (S.indicator 1) := by
    intro S hS C h_pt h_neg
    rw [isMostPowerfulTest_iff]
    refine ⟨isRandomizedTest_indicator_one hS, le_rfl, fun φ hφ hle ↦ ?_⟩
    rcases le_or_gt 0 C with hC | hC
    · have hnonneg : 0 ≤ ∫ ω, (T ω - C) * (S.indicator (1 : Ω → ℝ) ω - φ ω) ∂P₀ :=
        integral_nonneg (h_pt φ hφ)
      have hS_ind := isRandomizedTest_indicator_one hS
      have hi1 := integrable_mul_of_isRandomizedTest hT_int hS_ind
      have hi2 := integrable_mul_of_isRandomizedTest hT_int hφ
      have hj1 := hS_ind.integrable P₀
      have hj2 := hφ.integrable P₀
      have heq : ∫ ω, (T ω - C) * (S.indicator (1 : Ω → ℝ) ω - φ ω) ∂P₀ =
          (∫ ω, S.indicator 1 ω ∂P₁ - ∫ ω, φ ω ∂P₁) -
            C * (∫ ω, S.indicator 1 ω ∂P₀ - ∫ ω, φ ω ∂P₀) := by
        calc ∫ ω, (T ω - C) * (S.indicator (1 : Ω → ℝ) ω - φ ω) ∂P₀
            = ∫ ω, ((S.indicator 1 ω * T ω - φ ω * T ω) -
                C * (S.indicator 1 ω - φ ω)) ∂P₀ := by congr 1 with ω; ring
          _ = (∫ ω, (S.indicator 1 ω * T ω - φ ω * T ω) ∂P₀) -
                ∫ ω, C * (S.indicator 1 ω - φ ω) ∂P₀ :=
              integral_sub (hi1.sub hi2) ((hj1.sub hj2).const_mul C)
          _ = (∫ ω, S.indicator 1 ω ∂P₁ - ∫ ω, φ ω ∂P₁) -
                C * (∫ ω, S.indicator 1 ω ∂P₀ - ∫ ω, φ ω ∂P₀) := by
              rw [integral_sub hi1 hi2, integral_const_mul, integral_sub hj1 hj2,
                h_eq (S.indicator 1) hS_ind, h_eq φ hφ]
      rw [heq] at hnonneg
      rw [testPower_def, testPower_def] at hle ⊢
      linarith [mul_nonneg hC (sub_nonneg.mpr hle)]
    · have hpow₁ : testPower (S.indicator 1) P₁ = 1 := by
        rw [testPower_def, integral_congr_ae (hac (h_neg hC)), Pi.one_def, integral_const,
          smul_eq_mul, mul_one, probReal_univ]
      rw [hpow₁]; exact hφ.testPower_le_one P₁
  refine ⟨fun C ↦ h_dom (hT_meas measurableSet_Ioi) C (fun φ hφ ω ↦ ?_) (fun hC ↦ ?_),
    fun C ↦ h_dom (hT_meas measurableSet_Ici) C (fun φ hφ ω ↦ ?_) (fun hC ↦ ?_)⟩
  · have h := sub_mul_indicator_gt_sub_nonneg (T ω) C (hφ.mem_Icc ω)
    by_cases hω : C < T ω <;> simpa [hω] using h
  · filter_upwards [hT_nonneg] with ω hω
    have hmem : ω ∈ T ⁻¹' Ioi C := lt_of_lt_of_le hC hω
    simp [hmem]
  · have h := sub_mul_indicator_ge_sub_nonneg (T ω) C (hφ.mem_Icc ω)
    by_cases hω : C ≤ T ω <;> simpa [hω] using h
  · filter_upwards [hT_nonneg] with ω hω
    have hmem : ω ∈ T ⁻¹' Ici C := (lt_of_lt_of_le hC hω).le
    simp [hmem]

/-- Equivalence between $T = \Lambda$ $P_0$-almost everywhere and the expectation identity
$\int g\,\mathrm{d}P_1 = \int g T\,\mathrm{d}P_0$ across all randomized tests
$g : \Omega \to [0, 1]$ (or across all measurable indicator tests $\mathbf{1}_E$). -/
theorem ae_eq_iff_forall_test_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (hT_int : Integrable T P₀) :
    (T =ᵐ[P₀] Λ ↔ ∀ g : Ω → ℝ, IsRandomizedTest g → ∫ ω, g ω ∂P₁ = ∫ ω, g ω * T ω ∂P₀) ∧
    (T =ᵐ[P₀] Λ ↔ ∀ E : Set Ω, MeasurableSet E → ∫ ω in E, Λ ω ∂P₀ = ∫ ω in E, T ω ∂P₀) := by
  have hΛ_int := integrable_of_withDensity_prob hP₁ hΛ_meas hΛ_nonneg
  have hset_iff : T =ᵐ[P₀] Λ ↔
      ∀ E : Set Ω, MeasurableSet E → ∫ ω in E, Λ ω ∂P₀ = ∫ ω in E, T ω ∂P₀ := by
    refine ⟨fun hT_ae E hE ↦ setIntegral_congr_ae hE (hT_ae.symm.mono fun _ h _ ↦ h),
      fun hE ↦ ?_⟩
    let T' : Ω → ℝ := hT_int.aestronglyMeasurable.mk T
    have hT'_meas : Measurable T' := hT_int.aestronglyMeasurable.measurable_mk
    have hTT' : T =ᵐ[P₀] T' := hT_int.aestronglyMeasurable.ae_eq_mk
    have hT'_int : Integrable T' P₀ := hT_int.congr hTT'
    have hE' : ∀ E : Set Ω, MeasurableSet E → ∫ ω in E, Λ ω ∂P₀ = ∫ ω in E, T' ω ∂P₀ :=
      fun E hEm ↦ (hE E hEm).trans (setIntegral_congr_ae hEm (hTT'.mono fun _ h _ ↦ h))
    let S₁ : Set Ω := {ω | T' ω < Λ ω}
    let S₂ : Set Ω := {ω | Λ ω < T' ω}
    have hS₁ : MeasurableSet S₁ := measurableSet_lt hT'_meas hΛ_meas
    have hS₂ : MeasurableSet S₂ := measurableSet_lt hΛ_meas hT'_meas
    have hdiff₁ : ∫ ω in S₁, (Λ ω - T' ω) ∂P₀ = 0 := by
      rw [integral_sub hΛ_int.integrableOn hT'_int.integrableOn]
      exact sub_eq_zero.mpr (hE' S₁ hS₁)
    have hdiff₂ : ∫ ω in S₂, (T' ω - Λ ω) ∂P₀ = 0 := by
      rw [integral_sub hT'_int.integrableOn hΛ_int.integrableOn]
      exact sub_eq_zero.mpr (hE' S₂ hS₂).symm
    have hae₁ : ∀ᵐ ω ∂P₀, ¬ T' ω < Λ ω := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem hS₁).mono fun ω (hω : T' ω < Λ ω) ↦ sub_nonneg.mpr hω.le)
        (hΛ_int.sub hT'_int).integrableOn).mp hdiff₁
      rw [EventuallyEq, ae_restrict_iff' hS₁] at h0
      filter_upwards [h0] with ω hω hlt
      exact (sub_pos.mpr hlt).ne' (hω hlt)
    have hae₂ : ∀ᵐ ω ∂P₀, ¬ Λ ω < T' ω := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem hS₂).mono fun ω (hω : Λ ω < T' ω) ↦ sub_nonneg.mpr hω.le)
        (hT'_int.sub hΛ_int).integrableOn).mp hdiff₂
      rw [EventuallyEq, ae_restrict_iff' hS₂] at h0
      filter_upwards [h0] with ω hω hlt
      exact (sub_pos.mpr hlt).ne' (hω hlt)
    refine hTT'.trans ?_
    filter_upwards [hae₁, hae₂] with ω h₁ h₂
    exact le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
  refine ⟨⟨fun hT_ae g _ ↦ ?_, fun h_eq ↦ hset_iff.mpr fun E hE ↦ ?_⟩, hset_iff⟩
  · rw [integral_eq_integral_mul_of_withDensity hP₁ hΛ_meas hΛ_nonneg g]
    exact integral_congr_ae (hT_ae.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
  · have h1 := h_eq (E.indicator 1) (isRandomizedTest_indicator_one hE)
    rw [integral_eq_integral_mul_of_withDensity hP₁ hΛ_meas hΛ_nonneg (E.indicator 1),
      integral_indicator_one_mul_eq hE, integral_indicator_one_mul_eq hE] at h1
    exact h1

/-- General probability-space expectation characterization (without atomlessness): a measurable
$P_0$-integrable, $P_0$-almost-everywhere nonnegative statistic $T$ satisfies
`IsRandomizedMostPowerfulStat` and `IsCalibratedStat` if and only if
$\mathbb{E}_1[g(D)] = \mathbb{E}_0[g(D) T(D)]$ for every randomized test $g : \Omega \to [0, 1]$. -/
theorem proposition_2_3_randomized_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hT_int : Integrable T P₀) :
    IsRandomizedMostPowerfulStat P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T ↔
      ∀ g : Ω → ℝ, IsRandomizedTest g → ∫ ω, g ω ∂P₁ = ∫ ω, g ω * T ω ∂P₀ := by
  refine ⟨fun ⟨hrmp, hcal⟩ ↦ ?_, fun h_eq ↦ ?_⟩
  · exact (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).1.mp
      (ae_eq_of_isRandomizedMostPowerfulStat_of_isCalibratedStat hP₁ hΛ_meas hΛ_nonneg hT_meas
        hT_nonneg hrmp hcal)
  · have hT_ae := (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).1.mpr h_eq
    have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) := by
      rw [hP₁]; exact withDensity_congr_ae (hT_ae.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
    exact ⟨isRandomizedMostPowerfulStat_of_withDensity hP₁_T hT_meas hT_nonneg,
      isCalibratedStat_of_withDensity hP₁_T hT_meas hT_nonneg⟩

/-- Non-randomized expectation characterization for atomless test statistics: $T$ is most powerful
and calibrated if and only if $\mathbb{E}_1[g(D)] = \mathbb{E}_0[g(D) T(D)]$ for every randomized
test $g : \Omega \to [0, 1]$. -/
theorem proposition_2_3_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hT_int : Integrable T P₀)
    (hatom : ∀ c : ℝ, P₀ {ω | T ω = c} = 0) :
    IsMostPowerfulStat P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T ↔
      ∀ g : Ω → ℝ, IsRandomizedTest g → ∫ ω, g ω ∂P₁ = ∫ ω, g ω * T ω ∂P₀ := by
  refine ⟨fun ⟨hmp, hcal⟩ ↦ ?_, fun h_eq ↦ ?_⟩
  · exact (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).1.mp
      (ae_eq_of_mostPowerful_of_isCalibratedStat hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg hatom
        hmp hcal)
  · have hT_ae := (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).1.mpr h_eq
    have hac : P₁ ≪ P₀ := hP₁ ▸ withDensity_absolutelyContinuous _ _
    refine ⟨isMostPowerfulStat_of_forall_test_integral_eq hT_meas hT_nonneg hT_int h_eq, ?_⟩
    rw [isCalibratedStat_iff, Measure.map_congr hT_ae, Measure.map_congr (hac hT_ae)]
    exact isCalibratedStat_of_withDensity hP₁ hΛ_meas hΛ_nonneg

/-- Orthogonality of $T - \Lambda$ against all randomized tests $g : \Omega \to [0, 1]$ under
$P_0$ implies $T = \Lambda$ $P_0$-almost everywhere. -/
theorem remark_2_1_ae_eq_of_test_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (hT_int : Integrable T P₀)
    (horth : ∀ g : Ω → ℝ, IsRandomizedTest g → ∫ ω, (T ω - Λ ω) * g ω ∂P₀ = 0) :
    T =ᵐ[P₀] Λ := by
  have hΛ_int := integrable_of_withDensity_prob hP₁ hΛ_meas hΛ_nonneg
  have h_test : ∀ g : Ω → ℝ, IsRandomizedTest g → ∫ ω, g ω ∂P₁ = ∫ ω, g ω * T ω ∂P₀ := by
    intro g hg
    have hsub : ∫ ω, (T ω - Λ ω) * g ω ∂P₀ = ∫ ω, g ω * T ω ∂P₀ - ∫ ω, g ω * Λ ω ∂P₀ := by
      rw [show (fun ω ↦ (T ω - Λ ω) * g ω) = fun ω ↦ g ω * T ω - g ω * Λ ω from
          funext fun _ ↦ by ring,
        integral_sub (integrable_mul_of_isRandomizedTest hT_int hg)
          (integrable_mul_of_isRandomizedTest hΛ_int hg)]
    have hP₁_g := integral_eq_integral_mul_of_withDensity hP₁ hΛ_meas hΛ_nonneg g
    linarith [horth g hg]
  exact (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).1.mpr h_test

/-- Every $\{0, 1\}$-valued indicator function satisfies $g(\omega)^m = g(\omega)$ for all real
exponents $m > 0$. -/
theorem indicator_one_rpow_eq {Ω : Type*} (E : Set Ω) (ω : Ω) {m : ℝ} (hm : 0 < m) :
    (E.indicator (1 : Ω → ℝ) ω) ^ m = E.indicator 1 ω := by
  by_cases hω : ω ∈ E <;> simp [hω, Real.one_rpow, Real.zero_rpow hm.ne']

/-- A randomized test $g : \Omega \to [0, 1]$ on a finite measure space satisfies
$\int g(\omega)^m\,\mathrm{d}P(\omega) = \int g(\omega)\,\mathrm{d}P(\omega)$ for all real $m > 0$
if and only if $g(\omega) \in \{0, 1\}$ $P$-almost everywhere. -/
theorem ae_zero_or_one_iff_forall_rpow_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → ℝ} (hg : IsRandomizedTest g) :
    (∀ m : ℝ, 0 < m → ∫ ω, g ω ^ m ∂P = ∫ ω, g ω ∂P) ↔
      (∀ᵐ ω ∂P, g ω = 0 ∨ g ω = 1) := by
  refine ⟨fun hm ↦ ?_, fun hae m hm_pos ↦ ?_⟩
  · have h2 := hm 2 two_pos
    have hrpow2 : (fun ω ↦ g ω ^ (2 : ℝ)) = fun ω ↦ g ω ^ 2 := funext fun ω ↦ Real.rpow_two (g ω)
    rw [hrpow2] at h2
    have hg_int : Integrable g P := hg.integrable P
    have hg2_int : Integrable (fun ω ↦ g ω ^ 2) P := by
      simpa only [sq] using integrable_mul_of_isRandomizedTest hg_int hg
    have hdiff : ∫ ω, (g ω - g ω ^ 2) ∂P = 0 := by
      rw [integral_sub hg_int hg2_int, h2, sub_self]
    have hnn : ∀ ω, 0 ≤ g ω - g ω ^ 2 := fun ω ↦ by
      have hfac : g ω - g ω ^ 2 = g ω * (1 - g ω) := by ring
      rw [hfac]
      exact mul_nonneg (hg.nonneg ω) (sub_nonneg.mpr (hg.le_one ω))
    have hae0 := (integral_eq_zero_iff_of_nonneg hnn (hg_int.sub hg2_int)).mp hdiff
    filter_upwards [hae0] with ω hω
    dsimp only [Pi.zero_apply] at hω
    have hmul : g ω * (1 - g ω) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hg0 | hg1
    · exact Or.inl hg0
    · exact Or.inr (by linarith)
  · refine integral_congr_ae (hae.mono fun ω hω ↦ ?_)
    dsimp only
    rcases hω with h0 | h1
    · rw [h0, Real.zero_rpow hm_pos.ne']
    · rw [h1, Real.one_rpow]

/-- Testing $\mathbb{E}_1[g(D)] = \mathbb{E}_0[g(D) T(D)]$ over the moment-idempotent randomized
tests $\{g \in [0, 1] : \forall m > 0,\, \mathbb{E}_0[g^m] = \mathbb{E}_0[g]\}$ is equivalent to
$T = \Lambda$ $P_0$-almost everywhere. -/
theorem remark_2_1_idempotent_rpow_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (hT_int : Integrable T P₀) :
    (∀ g : Ω → ℝ, IsRandomizedTest g →
        (∀ m : ℝ, 0 < m → ∫ ω, g ω ^ m ∂P₀ = ∫ ω, g ω ∂P₀) →
        ∫ ω, g ω ∂P₁ = ∫ ω, g ω * T ω ∂P₀) ↔
      T =ᵐ[P₀] Λ := by
  refine ⟨fun h ↦ (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).2.mpr
      fun E hE ↦ ?_,
    fun hT_ae g hg _ ↦
      (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).1.mp hT_ae g hg⟩
  have h1 := h (E.indicator 1) (isRandomizedTest_indicator_one hE) fun m hm ↦ by
    simp_rw [indicator_one_rpow_eq E _ hm]
  rw [integral_eq_integral_mul_of_withDensity hP₁ hΛ_meas hΛ_nonneg (E.indicator 1),
    integral_indicator_one_mul_eq hE, integral_indicator_one_mul_eq hE] at h1
  exact h1

/-- Testing $\mathbb{E}_1[g(D)] = \mathbb{E}_0[g(D) T(D)]$ on $\{0, 1\}$-valued indicator tests
$g = \mathbf{1}_E$ is equivalent to $T = \Lambda$ $P_0$-almost everywhere. -/
theorem remark_2_1_idempotent_indicator_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (hT_int : Integrable T P₀) :
    (∀ E : Set Ω, MeasurableSet E →
        ∫ ω, E.indicator 1 ω ∂P₁ = ∫ ω, E.indicator 1 ω * T ω ∂P₀) ↔
      T =ᵐ[P₀] Λ := by
  have hset := (ae_eq_iff_forall_test_integral_eq hP₁ hΛ_meas hΛ_nonneg hT_int).2
  refine ⟨fun h ↦ hset.mpr fun E hE ↦ ?_, fun hT_ae E hE ↦ ?_⟩
  · have hE' := h E hE
    rwa [integral_eq_integral_mul_of_withDensity hP₁ hΛ_meas hΛ_nonneg (E.indicator 1),
      integral_indicator_one_mul_eq hE, integral_indicator_one_mul_eq hE] at hE'
  · rw [integral_eq_integral_mul_of_withDensity hP₁ hΛ_meas hΛ_nonneg (E.indicator 1),
      integral_indicator_one_mul_eq hE, integral_indicator_one_mul_eq hE]
    exact hset.mp hT_ae E hE

end Proposition2_3_and_Remark2_1

/-! ### 2. Comparative Power Ordering, Ancillarity, and Two-Measure Sufficiency -/

section Propositions2_4_and_2_5

/-- Comparative power ordering via joint calibration: if $T_1 \ge 0$ $P_0$-almost everywhere and
$(T_1, T_2)$ is jointly calibrated for $(P_0, P_1)$, then $T_1$ is more powerful than $T_2$. -/
theorem proposition_2_4_of_jointlyCalibrated {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T₁ T₂ : Ω → ℝ} (hT₁_meas : Measurable T₁) (hT₂_meas : Measurable T₂)
    (hT₁_nonneg : 0 ≤ᵐ[P₀] T₁) (hjoint : IsJointlyCalibratedStat P₀ P₁ T₁ T₂) :
    IsMorePowerfulStat P₀ P₁ T₁ T₂ := by
  have hm_pair : Measurable fun ω ↦ (T₁ ω, T₂ ω) := hT₁_meas.prodMk hT₂_meas
  have hm_fst : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (max p.1 0) :=
    (measurable_fst.max measurable_const).ennreal_ofReal
  have hcal₁ : IsCalibratedStat P₀ P₁ T₁ := hjoint.isCalibratedStat hT₁_meas hT₂_meas
  have hT₁_int : Integrable T₁ P₀ := integrable_of_isCalibratedStat hT₁_meas hT₁_nonneg hcal₁
  have hrep : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      P₁.real ((fun ω ↦ (T₁ ω, T₂ ω)) ⁻¹' B) =
        ∫ ω in (fun ω ↦ (T₁ ω, T₂ ω)) ⁻¹' B, T₁ ω ∂P₀ := fun B hB ↦ by
    have hpre : MeasurableSet ((fun ω ↦ (T₁ ω, T₂ ω)) ⁻¹' B) := hm_pair hB
    have hm_int : Measurable fun x : ℝ × ℝ ↦ max x.1 0 * B.indicator 1 x :=
      (measurable_fst.max measurable_const).mul (measurable_one.indicator hB)
    rw [← map_measureReal_apply hm_pair hB, ← integral_indicator_one hB,
      isJointlyCalibratedStat_iff.mp hjoint,
      integral_withDensity_eq_integral_toReal_smul hm_fst
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
    simp_rw [ENNReal.toReal_ofReal (le_max_right _ 0), smul_eq_mul]
    rw [integral_map hm_pair.aemeasurable hm_int.aestronglyMeasurable,
      ← integral_indicator hpre]
    refine integral_congr_ae (hT₁_nonneg.mono fun ω hω ↦ ?_)
    dsimp only [Pi.zero_apply] at hω ⊢
    by_cases hmem : (T₁ ω, T₂ ω) ∈ B <;> simp [hmem, max_eq_left hω]
  have hrep_fst : ∀ S : Set ℝ, MeasurableSet S → P₁.real (T₁ ⁻¹' S) = ∫ ω in T₁ ⁻¹' S, T₁ ω ∂P₀ :=
    fun S hS ↦ by
      have hpre : (fun ω ↦ (T₁ ω, T₂ ω)) ⁻¹' (S ×ˢ (univ : Set ℝ)) = T₁ ⁻¹' S := by ext; simp
      rw [← hpre, hrep _ (hS.prod MeasurableSet.univ), hpre]
  have hrep_snd : ∀ S : Set ℝ, MeasurableSet S → P₁.real (T₂ ⁻¹' S) = ∫ ω in T₂ ⁻¹' S, T₁ ω ∂P₀ :=
    fun S hS ↦ by
      have hpre : (fun ω ↦ (T₁ ω, T₂ ω)) ⁻¹' ((univ : Set ℝ) ×ˢ S) = T₂ ⁻¹' S := by ext; simp
      rw [← hpre, hrep _ (MeasurableSet.univ.prod hS), hpre]
  have hac_T₁ : P₁.map T₁ ≪ P₀.map T₁ :=
    (isCalibratedStat_iff.mp hcal₁) ▸ withDensity_absolutelyContinuous _ _
  have hdom : ∀ (C : ℝ) (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      (∀ ω, 0 ≤ (T₁ ω - C) * ((T₁ ⁻¹' S₁).indicator (1 : Ω → ℝ) ω -
        (T₂ ⁻¹' S₂).indicator 1 ω)) →
      (C < 0 → P₀ (T₁ ⁻¹' S₁ᶜ) = 0) →
      P₀.real (T₂ ⁻¹' S₂) ≤ P₀.real (T₁ ⁻¹' S₁) →
      P₁.real (T₂ ⁻¹' S₂) ≤ P₁.real (T₁ ⁻¹' S₁) := by
    intro C S₁ S₂ hS₁ hS₂ hpt hneg h₀
    rcases le_or_gt 0 C with hC | hC
    · have hm₁ : MeasurableSet (T₁ ⁻¹' S₁) := hT₁_meas hS₁
      have hm₂ : MeasurableSet (T₂ ⁻¹' S₂) := hT₂_meas hS₂
      have hnonneg : 0 ≤ ∫ ω, (T₁ ω - C) *
          ((T₁ ⁻¹' S₁).indicator (1 : Ω → ℝ) ω - (T₂ ⁻¹' S₂).indicator 1 ω) ∂P₀ :=
        integral_nonneg hpt
      have hi1 := integrable_mul_of_isRandomizedTest hT₁_int (isRandomizedTest_indicator_one hm₁)
      have hi2 := integrable_mul_of_isRandomizedTest hT₁_int (isRandomizedTest_indicator_one hm₂)
      have hj1 := (isRandomizedTest_indicator_one hm₁).integrable P₀
      have hj2 := (isRandomizedTest_indicator_one hm₂).integrable P₀
      have hi12 : Integrable
          (fun ω ↦ (T₁ ⁻¹' S₁).indicator 1 ω * T₁ ω - (T₂ ⁻¹' S₂).indicator 1 ω * T₁ ω) P₀ :=
        hi1.sub hi2
      have hj12 : Integrable
          (fun ω ↦ (T₁ ⁻¹' S₁).indicator (1 : Ω → ℝ) ω - (T₂ ⁻¹' S₂).indicator 1 ω) P₀ :=
        hj1.sub hj2
      have hexp : (fun ω ↦ (T₁ ω - C) *
            ((T₁ ⁻¹' S₁).indicator (1 : Ω → ℝ) ω - (T₂ ⁻¹' S₂).indicator 1 ω)) =
          fun ω ↦ ((T₁ ⁻¹' S₁).indicator 1 ω * T₁ ω - (T₂ ⁻¹' S₂).indicator 1 ω * T₁ ω) -
            C * ((T₁ ⁻¹' S₁).indicator (1 : Ω → ℝ) ω - (T₂ ⁻¹' S₂).indicator 1 ω) :=
        funext fun _ ↦ by ring
      rw [hexp, integral_sub hi12 (hj12.const_mul C),
        integral_sub hi1 hi2, integral_const_mul, integral_sub hj1 hj2,
        integral_indicator_one hm₁, integral_indicator_one hm₂,
        integral_indicator_one_mul_eq hm₁, integral_indicator_one_mul_eq hm₂,
        ← hrep_fst S₁ hS₁, ← hrep_snd S₂ hS₂] at hnonneg
      linarith [mul_nonneg hC (sub_nonneg.mpr h₀)]
    · have hnull₀ : (P₀.map T₁) S₁ᶜ = 0 := by
        rw [Measure.map_apply hT₁_meas hS₁.compl]; exact hneg hC
      have hnull₁ : P₁ (T₁ ⁻¹' S₁ᶜ) = 0 := by
        rw [← Measure.map_apply hT₁_meas hS₁.compl]; exact hac_T₁ hnull₀
      have hone : P₁.real (T₁ ⁻¹' S₁) = 1 := by
        have hcompl : (T₁ ⁻¹' S₁)ᶜ = T₁ ⁻¹' S₁ᶜ := rfl
        have hsum := probReal_add_probReal_compl (μ := P₁) (hT₁_meas hS₁)
        have hnull₁_real : P₁.real (T₁ ⁻¹' S₁)ᶜ = 0 := by
          rw [hcompl, measureReal_def, hnull₁, ENNReal.toReal_zero]
        rw [hnull₁_real, add_zero] at hsum
        exact hsum
      rw [hone]
      calc P₁.real (T₂ ⁻¹' S₂) ≤ P₁.real univ := measureReal_mono (subset_univ _)
        _ = 1 := probReal_univ
  refine ⟨fun C U h₀ ↦ hdom C (Ioi C) (Ioi U) measurableSet_Ioi measurableSet_Ioi
      (fun ω ↦ ?_) (fun hC ↦ ?_) h₀,
    fun C U h₀ ↦ hdom C (Ici C) (Ici U) measurableSet_Ici measurableSet_Ici
      (fun ω ↦ ?_) (fun hC ↦ ?_) h₀⟩
  · have h := sub_mul_indicator_gt_sub_nonneg (T₁ ω) C
      ((isRandomizedTest_indicator_one (hT₂_meas (measurableSet_Ioi (a := U)))).mem_Icc ω)
    by_cases hω : C < T₁ ω <;> simpa [hω] using h
  · refine measure_eq_zero_iff_ae_notMem.mpr (hT₁_nonneg.mono fun ω hω hmem ↦ ?_)
    dsimp only [Pi.zero_apply] at hω
    have hle : T₁ ω ≤ C := not_lt.mp hmem
    exact not_lt_of_ge hω (lt_of_le_of_lt hle hC)
  · have h := sub_mul_indicator_ge_sub_nonneg (T₁ ω) C
      ((isRandomizedTest_indicator_one (hT₂_meas (measurableSet_Ici (a := U)))).mem_Icc ω)
    by_cases hω : C ≤ T₁ ω <;> simpa [hω] using h
  · refine measure_eq_zero_iff_ae_notMem.mpr (hT₁_nonneg.mono fun ω hω hmem ↦ ?_)
    dsimp only [Pi.zero_apply] at hω
    have hlt : T₁ ω < C := not_le.mp hmem
    exact not_lt_of_ge hω (lt_trans hlt hC)

/-- Joint Lebesgue density ratio form of comparative power ordering: if
$f_1^{T_1, T_2}(u, v) = u\,f_0^{T_1, T_2}(u, v)$ on $[0, \infty) \times \mathbb{R}$ and $T_1 \ge 0$
under $P_0, P_1$, then $T_1$ is more powerful than $T_2$. -/
theorem proposition_2_4_of_joint_density_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T₁ T₂ : Ω → ℝ} {f₀_joint f₁_joint : ℝ × ℝ → ℝ}
    (hT₁_meas : Measurable T₁) (hT₂_meas : Measurable T₂)
    (hT₁_nonneg₀ : 0 ≤ᵐ[P₀] T₁) (hT₁_nonneg₁ : 0 ≤ᵐ[P₁] T₁)
    (hf₀_j_meas : Measurable f₀_joint) (hf₁_j_meas : Measurable f₁_joint)
    (hf₀_j_nonneg : 0 ≤ f₀_joint) (hf₁_j_nonneg : 0 ≤ f₁_joint)
    (hmap₀ : P₀.map (fun ω ↦ (T₁ ω, T₂ ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₀_joint p)))
    (hmap₁ : P₁.map (fun ω ↦ (T₁ ω, T₂ ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₁_joint p)))
    (h_eq : ∀ u : ℝ, 0 ≤ u → ∀ v : ℝ, f₁_joint (u, v) = u * f₀_joint (u, v)) :
    IsMorePowerfulStat P₀ P₁ T₁ T₂ :=
  proposition_2_4_of_jointlyCalibrated hT₁_meas hT₂_meas hT₁_nonneg₀
    (isJointlyCalibratedStat_of_joint_density_ratio hT₁_meas hT₂_meas hT₁_nonneg₀ hT₁_nonneg₁
      hf₀_j_meas hf₁_j_meas hf₀_j_nonneg hf₁_j_nonneg hmap₀ hmap₁
      fun p hp ↦ h_eq p.1 hp.1 p.2)

/-- If $(T, A)$ is jointly calibrated for $(P_0, P_1)$ and $A$ is independent of $T$ under $P_0$,
then $A$ is ancillary for $(P_0, P_1)$. -/
theorem corollary_ancillary_of_jointlyCalibrated_indep {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → ℝ} {A : Ω → E} (hT_meas : Measurable T) (hA_meas : Measurable A)
    (hjoint : IsJointlyCalibratedStat P₀ P₁ T A) (hindep : IndepFun T A P₀) :
    IsAncillaryStat P₀ P₁ A := by
  have hm_pair : Measurable fun ω ↦ (T ω, A ω) := hT_meas.prodMk hA_meas
  have hm_pos : Measurable fun u : ℝ ↦ ENNReal.ofReal (max u 0) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hm_fst : Measurable fun p : ℝ × E ↦ ENNReal.ofReal (max p.1 0) :=
    hm_pos.comp measurable_fst
  have hP₀T : IsProbabilityMeasure (P₀.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hP₀A : IsProbabilityMeasure (P₀.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  have hP₁T : IsProbabilityMeasure (P₁.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hcal : IsCalibratedStat P₀ P₁ T := hjoint.isCalibratedStat hT_meas hA_meas
  have hprod : P₁.map (fun ω ↦ (T ω, A ω)) = (P₁.map T).prod (P₀.map A) := by
    rw [isJointlyCalibratedStat_iff.mp hjoint,
      hindep.map_prod_eq_prod_map_map hT_meas.aemeasurable hA_meas.aemeasurable,
      isCalibratedStat_iff.mp hcal]
    symm
    refine Measure.prod_eq fun B C hB hC ↦ ?_
    rw [withDensity_apply _ (hB.prod hC), setLIntegral_prod _ hm_fst.aemeasurable.restrict,
      withDensity_apply _ hB]
    simp_rw [setLIntegral_const, lintegral_mul_const _ hm_pos]
  have hsnd := congrArg (fun μ : Measure (ℝ × E) ↦ μ.map Prod.snd) hprod
  rw [Measure.map_map measurable_snd hm_pair, Measure.map_snd_prod,
    measure_univ, one_smul] at hsnd
  exact hsnd

/-- Equivalence between two-measure sufficiency plus marginal calibration and almost-everywhere
equality $T = \Lambda$. -/
theorem proposition_2_5_eq_ae_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) :
    IsTwoMeasureSufficient P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T ↔ T =ᵐ[P₀] Λ := by
  have hP₀T : IsProbabilityMeasure (P₀.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hm_pos : Measurable fun u : ℝ ↦ ENNReal.ofReal (max u 0) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  refine ⟨fun ⟨hsuff, hcal⟩ ↦ ?_, fun hT_ae ↦ ?_⟩
  · have hrn : (P₁.map T).rnDeriv (P₀.map T) =ᵐ[P₀.map T] fun u ↦ ENNReal.ofReal (max u 0) := by
      rw [isCalibratedStat_iff.mp hcal]
      exact Measure.rnDeriv_withDensity (P₀.map T) hm_pos
    have hrn_comp : (fun ω ↦ (P₁.map T).rnDeriv (P₀.map T) (T ω)) =ᵐ[P₀]
        fun ω ↦ ENNReal.ofReal (T ω) := by
      filter_upwards [ae_of_ae_map hT_meas.aemeasurable hrn, hT_nonneg] with ω h1 h2
      dsimp only [Pi.zero_apply] at h2 ⊢
      rw [h1, max_eq_left h2]
    have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) :=
      hsuff.2.trans (withDensity_congr_ae hrn_comp)
    have hrn_T : P₁.rnDeriv P₀ =ᵐ[P₀] fun ω ↦ ENNReal.ofReal (T ω) :=
      hP₁_T ▸ Measure.rnDeriv_withDensity P₀ hT_meas.ennreal_ofReal
    have hrn_Λ : P₁.rnDeriv P₀ =ᵐ[P₀] fun ω ↦ ENNReal.ofReal (Λ ω) :=
      hP₁ ▸ Measure.rnDeriv_withDensity P₀ hΛ_meas.ennreal_ofReal
    filter_upwards [hrn_T.symm.trans hrn_Λ, hT_nonneg, hΛ_nonneg] with ω heq hT0 hΛ0
    dsimp only [Pi.zero_apply] at hT0 hΛ0 heq
    have hto := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal hT0, ENNReal.toReal_ofReal hΛ0] at hto
  · have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) := by
      rw [hP₁]; exact withDensity_congr_ae (hT_ae.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
    have hP₁_comp : P₁ = P₀.withDensity ((fun u ↦ ENNReal.ofReal (max u 0)) ∘ T) := by
      rw [hP₁_T]
      refine withDensity_congr_ae (hT_nonneg.mono fun ω hω ↦ ?_)
      dsimp only [Function.comp_apply, Pi.zero_apply] at hω ⊢
      rw [max_eq_left hω]
    exact ⟨isTwoMeasureSufficient_of_withDensity_comp hT_meas hm_pos hP₁_comp,
      isCalibratedStat_of_withDensity hP₁_T hT_meas hT_nonneg⟩

/-- Any two-measure sufficient and calibrated statistic $T \ge 0$ is most powerful. -/
theorem proposition_2_5_mp_of_sufficient_calibrated {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T)
    (h : IsTwoMeasureSufficient P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T) :
    IsMostPowerfulStat P₀ P₁ T := by
  have hT_ae := (proposition_2_5_eq_ae_iff hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg).mp h
  have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) := by
    rw [hP₁]; exact withDensity_congr_ae (hT_ae.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
  exact isMostPowerfulStat_of_withDensity hP₁_T hT_meas hT_nonneg

/-- General probability-space sufficiency characterization (without atomlessness): $T \ge 0$ is
two-measure sufficient and calibrated if and only if $T$ satisfies
`IsRandomizedMostPowerfulStat` and `IsCalibratedStat`. -/
theorem proposition_2_5_randomized_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) :
    IsTwoMeasureSufficient P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T ↔
      IsRandomizedMostPowerfulStat P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T := by
  refine ⟨fun h ↦ ?_, fun ⟨hrmp, hcal⟩ ↦ ?_⟩
  · have hT_ae := (proposition_2_5_eq_ae_iff hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg).mp h
    have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) := by
      rw [hP₁]; exact withDensity_congr_ae (hT_ae.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
    exact ⟨isRandomizedMostPowerfulStat_of_withDensity hP₁_T hT_meas hT_nonneg, h.2⟩
  · exact (proposition_2_5_eq_ae_iff hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg).mpr
      (ae_eq_of_isRandomizedMostPowerfulStat_of_isCalibratedStat hP₁ hΛ_meas hΛ_nonneg hT_meas
        hT_nonneg hrmp hcal)

/-- Sufficiency and calibration characterization for atomless test statistics: $T$ is two-measure
sufficient and calibrated if and only if $T$ is most powerful and calibrated. -/
theorem proposition_2_5_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T)
    (hatom : ∀ c : ℝ, P₀ {ω | T ω = c} = 0) :
    IsTwoMeasureSufficient P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T ↔
      IsMostPowerfulStat P₀ P₁ T ∧ IsCalibratedStat P₀ P₁ T :=
  ⟨fun h ↦ ⟨proposition_2_5_mp_of_sufficient_calibrated hP₁ hΛ_meas hΛ_nonneg hT_meas
      hT_nonneg h, h.2⟩,
   fun ⟨hmp, hcal⟩ ↦ (proposition_2_5_eq_ae_iff hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg).mpr
      (ae_eq_of_mostPowerful_of_isCalibratedStat hP₁ hΛ_meas hΛ_nonneg hT_meas hT_nonneg hatom
        hmp hcal)⟩

end Propositions2_4_and_2_5

end Papers.arxiv_2303_07986
