module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Manrique-Mirón, "Condition Number of
   Random Tridiagonal Toeplitz Matrix", arXiv:2305.11971, https://arxiv.org/abs/2305.11971.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11971.ExamplesNonSymm

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Worked Non-Symmetric Distributional Example: Standard Normal Entries

Formalizes Section 4 (`sec:Examples`, item 5, equations 294, 298, 302, 307, and 311) of Paulo
Manrique-Mirón, *"Condition Number of Random Tridiagonal Toeplitz Matrix"* (`arXiv:2305.11971`),
covering independent Standard Normal entries `X, Y, Z ~ N(0, 1)` in the non-symmetric tridiagonal
Toeplitz model:
- Exact CDF of `𝒱 = nonsymmLimitMax X Y Z` (eq. 294);
- Singularity probability `c_1 = P(𝒲 = 0)` and strict bounds `0 < c_1 < 1 / 2` (eq. 302);
- Positive-part CDF, conditional CDF, and Leibniz density for `𝒲 1_{𝒲 > 0}` (eq. 307);
- Repaired ratio distribution for `z ≤ 1` (`P(0 < 𝒲 ∧ 𝒱 / 𝒲 ≤ z) = 0`) and `1 < z`, plus a strict
  positivity counterexample for the unconditional substitution in eq. (311);
- Non-atomicity `P(𝒲 = x) = 0` (`x ≠ 0`), asymptotic joint CDF convergence, and non-vacuity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_11971

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal Real

public section

noncomputable section

/-! ### 1. Exact CDF of `𝒱`, Singularity Probability `c_1`, and Positive-Part CDF of `𝒲` -/

private lemma nonsymmMaxOfProd_slice {v y : ℝ} (hv : 0 < v) (hy : 0 ≤ y) :
    {t : ℝ | nonsymmMaxOfProd v t ≤ y} =
      if v ≤ y then
        Set.Icc (-((y ^ 2 - v ^ 2) / 4)) 0 ∪ Set.Ioc 0 (((y - v) / 2) ^ 2)
      else ∅ := by
  by_cases hvy : v ≤ y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvy h]
    ext t
    simp only [nonsymmMaxOfProd_apply, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h,
        affineAbsMax_le_iff (b := 2 * Real.sqrt t) (by positivity)]
      have hnot_le : ¬ (t ≤ 0) := not_le.mpr ht
      simp only [hnot_le, and_false, false_or, ht, true_and, Set.mem_Icc]
      constructor
      · rintro ⟨_, _, hhi⟩
        have hsq : Real.sqrt t ≤ (y - v) / 2 := by linarith
        calc t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht.le).symm
          _ ≤ ((y - v) / 2) ^ 2 := by nlinarith [Real.sqrt_nonneg t]
      · intro htle
        have hsq : Real.sqrt t ≤ (y - v) / 2 := by
          have := Real.sqrt_le_sqrt htle
          rwa [Real.sqrt_sq (by linarith)] at this
        exact ⟨by linarith [Real.sqrt_nonneg t], by linarith [Real.sqrt_nonneg t], by linarith⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      have htle : t ≤ 0 := not_lt.mp ht
      simp only [ht, false_and, or_false, htle, and_true]
      have hnn : 0 ≤ v ^ 2 - 4 * t := by nlinarith
      constructor
      · intro hle
        have hsq : v ^ 2 - 4 * t ≤ y ^ 2 := by
          calc v ^ 2 - 4 * t = Real.sqrt (v ^ 2 - 4 * t) ^ 2 := (Real.sq_sqrt hnn).symm
            _ ≤ y ^ 2 := by nlinarith [Real.sqrt_nonneg (v ^ 2 - 4 * t)]
        linarith
      · intro hlo
        have hsq : v ^ 2 - 4 * t ≤ y ^ 2 := by linarith
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hy] at this
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvy]
    ext t
    simp only [nonsymmMaxOfProd_apply, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_le]
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, affineAbsMax_apply]
      have h1 : v + 2 * Real.sqrt t ≤ |v + 2 * Real.sqrt t| := le_abs_self _
      have h2 : |v + 2 * Real.sqrt t| ≤ max |v - 2 * Real.sqrt t| |v + 2 * Real.sqrt t| :=
        le_max_right _ _
      linarith [Real.sqrt_nonneg t]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      have htle : t ≤ 0 := not_lt.mp ht
      have hlt : y ^ 2 < v ^ 2 - 4 * t := by nlinarith
      have hsqrt : y < Real.sqrt (v ^ 2 - 4 * t) := by
        rw [← Real.sqrt_sq hy]; exact Real.sqrt_lt_sqrt (sq_nonneg y) hlt
      exact hsqrt

private lemma hasLaw_mul_gaussianReal_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P := by
  have h1 : (.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) : ℝ≥0) = 1 := by ext; norm_num
  simpa [mul_one] using ProbabilityTheory.hasLaw_mul_gaussianReal one_pos one_pos hYZ
    (by simpa [h1] using hY) (by simpa [h1] using hZ)

private lemma normalProductMeasure_one_real_apply {S : Set ℝ} (hS : MeasurableSet S) :
    (ProbabilityTheory.normalProductMeasure 1).real S = ∫ t in S, normalProdPDFReal t := by
  have _ := ProbabilityTheory.isProbabilityMeasure_normalProductMeasure (s := 1) one_pos
  rw [ProbabilityTheory.normalProductMeasure_def, ← integral_indicator_one hS,
    ProbabilityTheory.integral_normalProductSumMeasure_eq, ← integral_indicator hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ S <;> simp [ht]

private lemma integral_normalProductMeasure_one (g : ℝ → ℝ) :
    ∫ t, g t ∂(ProbabilityTheory.normalProductMeasure 1) =
      ∫ t, normalProdPDFReal t * g t := by
  rw [ProbabilityTheory.normalProductMeasure_def,
    ProbabilityTheory.integral_normalProductSumMeasure_eq]
  simp only [smul_eq_mul, ← normalProdPDFReal_apply]

private lemma ex5_gaussian_nonsymm_cdf_V_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) (y : ℝ) :
    P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      if 0 ≤ y then
        2 * ∫ v in (0 : ℝ)..y,
          ((∫ t in (0 : ℝ)..(((y - v) / 2) ^ 2), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..((y ^ 2 - v ^ 2) / 4), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v
      else 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.normalProductMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_normalProductMeasure one_pos
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hT : HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P :=
      hasLaw_mul_gaussianReal_one hYZ hY hZ
    have hE_eq : {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
        {ω | (Y ω * Z ω, X ω) ∈ {p : ℝ × ℝ | nonsymmMaxOfProd p.2 p.1 ≤ y}} := by
      ext ω; simp [nonsymmLimitMax_apply, nonsymmMaxOfProd_apply]
    have hE_meas : MeasurableSet {p : ℝ × ℝ | nonsymmMaxOfProd p.2 p.1 ≤ y} :=
      (measurableSet_nonsymmMaxOfProd_le y).preimage measurable_swap
    rw [hE_eq, prob_pair_eq_integral_snd hXT.symm hT hX hE_meas,
      integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
    simp_rw [smul_eq_mul]
    let g : ℝ → ℝ := fun v ↦
      (ProbabilityTheory.normalProductMeasure 1).real {t | nonsymmMaxOfProd v t ≤ y}
    have hg_meas : Measurable g :=
      (measurable_measure_prodMk_right hE_meas).ennreal_toReal
    have hg_int : Integrable fun v ↦ gaussianPDFReal 0 1 v * g v := by
      refine (integrable_gaussianPDFReal 0 1).mono'
        ((measurable_gaussianPDFReal 0 1).aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 v) measureReal_nonneg)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 v) measureReal_le_one
    have hg_even : ∀ v, gaussianPDFReal 0 1 (-v) * g (-v) = gaussianPDFReal 0 1 v * g v := by
      intro v
      have hge : g (-v) = g v := by
        dsimp [g]; congr 1; ext t
        simp only [nonsymmMaxOfProd_apply, affineAbsMax_apply, Set.mem_ofPred_eq, neg_sq]
        by_cases ht : 0 < t
        · simp only [ht, ↓reduceIte]
          have h1 : |-v - 2 * Real.sqrt t| = |v + 2 * Real.sqrt t| := by
            rw [show -v - 2 * Real.sqrt t = -(v + 2 * Real.sqrt t) by ring, abs_neg]
          have h2 : |-v + 2 * Real.sqrt t| = |v - 2 * Real.sqrt t| := by
            rw [show -v + 2 * Real.sqrt t = -(v - 2 * Real.sqrt t) by ring, abs_neg]
          rw [h1, h2, max_comm]
        · simp [ht]
      have hphi : gaussianPDFReal 0 1 (-v) = gaussianPDFReal 0 1 v := by
        simp [gaussianPDFReal_def]
      rw [hphi, hge]
    change ∫ v, gaussianPDFReal 0 1 v * g v = _
    rw [integral_even_eq_two_mul_Ioi hg_int hg_even]
    have hval : ∀ v ∈ Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 v * g v =
          if v ≤ y then
            ((∫ t in (0 : ℝ)..(((y - v) / 2) ^ 2), normalProdPDFReal t) +
              ∫ t in (0 : ℝ)..((y ^ 2 - v ^ 2) / 4), normalProdPDFReal t) *
            gaussianPDFReal 0 1 v
          else 0 := by
      intro v hv
      have hv_pos : 0 < v := hv
      dsimp [g]
      rw [nonsymmMaxOfProd_slice hv_pos hy]
      by_cases hvy : v ≤ y
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvy h, ite_eq_left_iff.mpr fun h ↦ absurd hvy h]
        have hdisj : Disjoint (Set.Icc (-((y ^ 2 - v ^ 2) / 4)) 0)
            (Set.Ioc 0 (((y - v) / 2) ^ 2)) :=
          Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
        rw [measureReal_union hdisj measurableSet_Ioc,
          normalProductMeasure_one_real_apply measurableSet_Icc,
          normalProductMeasure_one_real_apply measurableSet_Ioc]
        have hlo : -((y ^ 2 - v ^ 2) / 4) ≤ 0 := by nlinarith
        have hhi : 0 ≤ ((y - v) / 2) ^ 2 := sq_nonneg _
        have hint1 : ∫ t in Set.Icc (-((y ^ 2 - v ^ 2) / 4)) 0, normalProdPDFReal t =
            ∫ t in (0 : ℝ)..((y ^ 2 - v ^ 2) / 4), normalProdPDFReal t := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlo,
            ← neg_zero, ← intervalIntegral.integral_comp_neg]
          simp only [neg_zero, normalProdPDFReal_neg]
        have hint2 : ∫ t in Set.Ioc 0 (((y - v) / 2) ^ 2), normalProdPDFReal t =
            ∫ t in (0 : ℝ)..(((y - v) / 2) ^ 2), normalProdPDFReal t :=
          (intervalIntegral.integral_of_le hhi).symm
        rw [hint1, hint2]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvy, ite_eq_right_iff.mpr fun h ↦ absurd h hvy]
        simp
    rw [setIntegral_congr_fun measurableSet_Ioi hval]
    have hIic : Set.Ioi (0 : ℝ) ∩ Set.Iic y = Set.Ioc 0 y := by
      ext v; simp [Set.mem_Ioc, Set.mem_Ioi, Set.mem_Iic]
    have hind : (fun v : ℝ ↦ if v ≤ y then
          ((∫ t in (0 : ℝ)..(((y - v) / 2) ^ 2), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..((y ^ 2 - v ^ 2) / 4), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v else 0) =
        (Set.Iic y).indicator (fun v ↦
          ((∫ t in (0 : ℝ)..(((y - v) / 2) ^ 2), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..((y ^ 2 - v ^ 2) / 4), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v) := by
      ext v; by_cases h : v ≤ y <;> simp [h]
    rw [hind, setIntegral_indicator measurableSet_Iic, hIic,
      ← intervalIntegral.integral_of_le hy]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hemp : {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hy) (nonsymmLimitMax_nonneg _ _ _)
    rw [hemp, measureReal_empty]

/-- **Example 5a (`sec:Examples`, eq. 294)**: Exact CDF of `𝒱 = nonsymmLimitMax X Y Z` for
mutually independent standard normal random variables `X, Y, Z`. -/
theorem ex5_gaussian_nonsymm_cdf_V {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) (y : ℝ) :
    P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      if 0 ≤ y then
        2 * ∫ v in (0 : ℝ)..y,
          ((∫ t in (0 : ℝ)..(((y - v) / 2) ^ 2), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..((y ^ 2 - v ^ 2) / 4), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v
      else 0 :=
  ex5_gaussian_nonsymm_cdf_V_core (hX_YZ.comp measurable_id measurable_mul) hYZ hX hY hZ y

private lemma ex5_gaussian_nonsymm_c1_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} =
      2 * (∫ t in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t) -
        1 / 2 := by
  have : IsProbabilityMeasure (ProbabilityTheory.normalProductMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_normalProductMeasure one_pos
  have hT : HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P :=
    hasLaw_mul_gaussianReal_one hYZ hY hZ
  have hE_eq : {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} =
      {ω | (X ω, Y ω * Z ω) ∈ {p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = 0}} := by
    ext ω; simp [nonsymmLimitMin_apply]
  have hE_meas : MeasurableSet {p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = 0} :=
    measurableSet_nonsymmMinOfProd_eq_zero
  rw [hE_eq, prob_pair_eq_integral_snd hXT hX hT hE_meas]
  let g : ℝ → ℝ := fun t ↦ (gaussianReal 0 1).real {x | nonsymmMinOfProd x t = 0}
  have hg_meas : Measurable g := (measurable_measure_prodMk_right hE_meas).ennreal_toReal
  change ∫ t, g t ∂(ProbabilityTheory.normalProductMeasure 1) = _
  rw [integral_normalProductMeasure_one g]
  have h1d : Integrable fun t ↦ normalProdPDFReal t * g t := by
    refine integrable_normalProdPDFReal.mono'
      (integrable_normalProdPDFReal.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (normalProdPDFReal_nonneg t) measureReal_nonneg)]
    exact mul_le_of_le_one_right (normalProdPDFReal_nonneg t) measureReal_le_one
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) h1d
  rw [Set.compl_Iic] at hsplit
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hneg : ∫ t in Set.Iic (0 : ℝ), normalProdPDFReal t * g t = 0 := by
    have hcongr : (fun t ↦ normalProdPDFReal t * g t) =ᶠ[ae (volume.restrict (Set.Iic (0 : ℝ)))]
        fun _ ↦ (0 : ℝ) := by
      have hne0 : ∀ᵐ t ∂volume.restrict (Set.Iic (0 : ℝ)), t ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Iic, hne0] with t ht hne
      have ht_lt : t < 0 := lt_of_le_of_ne ht hne
      have hnot : ¬ (0 < t) := not_lt.mpr ht_lt.le
      have hset : {x | nonsymmMinOfProd x t = 0} = {(0 : ℝ)} := by
        ext x; simp [hnot]
      dsimp [g]
      rw [hset, measureReal_def, measure_singleton, ENNReal.toReal_zero, mul_zero]
    rw [integral_congr_ae hcongr]; simp
  have hpos : ∫ t in Set.Ioi (0 : ℝ), normalProdPDFReal t * g t =
      2 * (∫ t in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t) -
        1 / 2 := by
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        normalProdPDFReal t * g t =
          2 * (cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t) -
            normalProdPDFReal t := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hset : {x | nonsymmMinOfProd x t = 0} =
          Set.Icc (-(2 * Real.sqrt t)) (2 * Real.sqrt t) := by
        ext x; simp only [Set.mem_ofPred_eq, nonsymmMinOfProd_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h]
        exact affineIntervalMin_eq_zero_iff_Icc (by positivity)
      dsimp [g]
      rw [hset, gaussian01_real_Icc_symm (by positivity)]
      ring
    have hint_prod : IntegrableOn
        (fun t ↦ cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t)
        (Set.Ioi (0 : ℝ)) := by
      refine integrable_normalProdPDFReal.integrableOn.mono' ?_ ?_
      · exact ((monotone_cdf _).measurable.comp
          (measurable_const.mul measurable_id.sqrt)).aestronglyMeasurable.mul
          integrable_normalProdPDFReal.integrableOn.aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg
          (cdf_nonneg (gaussianReal 0 1) (2 * Real.sqrt t)) (normalProdPDFReal_nonneg t))]
        exact mul_le_of_le_one_left (normalProdPDFReal_nonneg t)
          (cdf_le_one (gaussianReal 0 1) (2 * Real.sqrt t))
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (hint_prod.const_mul 2) integrable_normalProdPDFReal.integrableOn,
      integral_const_mul, setIntegral_Ioi_normalProdPDFReal]
  linarith

/-- **Example 5b (`sec:Examples`, eq. 302)**: Probability
`c_1 = P(𝒲 = 0) = 2 ∫_0^∞ Φ(2√t) f_{YZ}(t) dt - 1/2` that the limit non-symmetric standard normal
tridiagonal Toeplitz matrix is singular. -/
theorem ex5_gaussian_nonsymm_c1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} =
      2 * (∫ t in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t) -
        1 / 2 :=
  ex5_gaussian_nonsymm_c1_core (hX_YZ.comp measurable_id measurable_mul) hYZ hX hY hZ

private lemma ex5_gaussian_nonsymm_cdf_W_pos_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ w} =
      ∫ u in (0 : ℝ)..w, (gaussianPDFReal 0 1 u +
        2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) *
          normalProdPDFReal t) := by
  have : IsProbabilityMeasure (ProbabilityTheory.normalProductMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_normalProductMeasure one_pos
  have hT : HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P :=
    hasLaw_mul_gaussianReal_one hYZ hY hZ
  have hE_eq : {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ w} =
      {ω | (X ω, Y ω * Z ω) ∈
        {p : ℝ × ℝ | 0 < nonsymmMinOfProd p.1 p.2 ∧ nonsymmMinOfProd p.1 p.2 ≤ w}} := by
    ext ω; simp [nonsymmLimitMin_apply]
  have hE_meas : MeasurableSet
      {p : ℝ × ℝ | 0 < nonsymmMinOfProd p.1 p.2 ∧ nonsymmMinOfProd p.1 p.2 ≤ w} :=
    measurableSet_nonsymmMinOfProd_pos_le w
  rw [hE_eq, prob_pair_eq_integral_snd hXT hX hT hE_meas]
  let g : ℝ → ℝ := fun t ↦
    (gaussianReal 0 1).real {x | 0 < nonsymmMinOfProd x t ∧ nonsymmMinOfProd x t ≤ w}
  have hg_meas : Measurable g := (measurable_measure_prodMk_right hE_meas).ennreal_toReal
  change ∫ t, g t ∂(ProbabilityTheory.normalProductMeasure 1) = _
  rw [integral_normalProductMeasure_one g]
  have h1d : Integrable fun t ↦ normalProdPDFReal t * g t := by
    refine integrable_normalProdPDFReal.mono'
      (integrable_normalProdPDFReal.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (normalProdPDFReal_nonneg t) measureReal_nonneg)]
    exact mul_le_of_le_one_right (normalProdPDFReal_nonneg t) measureReal_le_one
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) h1d
  rw [Set.compl_Iic] at hsplit
  have hneg : ∫ t in Set.Iic (0 : ℝ), normalProdPDFReal t * g t =
      ∫ u in (0 : ℝ)..w, gaussianPDFReal 0 1 u := by
    have hcongr : (fun t ↦ normalProdPDFReal t * g t) =ᶠ[ae (volume.restrict (Set.Iic (0 : ℝ)))]
        fun t ↦ normalProdPDFReal t * (2 * ∫ u in (0 : ℝ)..w, gaussianPDFReal 0 1 u) := by
      have hne0 : ∀ᵐ t ∂volume.restrict (Set.Iic (0 : ℝ)), t ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Iic, hne0] with t ht hne
      have ht_lt : t < 0 := lt_of_le_of_ne ht hne
      have hnot : ¬ (0 < t) := not_lt.mpr ht_lt.le
      have hset : {x | 0 < nonsymmMinOfProd x t ∧ nonsymmMinOfProd x t ≤ w} =
          {x | 0 < |x| ∧ |x| ≤ w} := by
        ext x; simp [hnot]
      dsimp [g]
      rw [hset, gaussian01_real_abs_pos_le hw, show w = w + 0 by ring,
        ← integral_Ioc_gaussianPDFReal_shift 0 w]
      simp
    rw [integral_congr_ae hcongr, integral_mul_const, setIntegral_Iic_normalProdPDFReal]
    ring
  let K : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 1 (p.1 + 2 * Real.sqrt p.2) * normalProdPDFReal p.2
  have hK_int : IntegrableOn K (Set.Ioc 0 w ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hbound : Integrable (fun p : ℝ × ℝ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * normalProdPDFReal p.2)
        ((volume.restrict (Set.Ioc 0 w)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (integrableOn_const (C := (Real.sqrt (2 * Real.pi))⁻¹) measure_Ioc_lt_top.ne).mul_prod
        integrable_normalProdPDFReal.integrableOn
    refine hbound.mono' ?_ ?_
    · exact ((measurable_gaussianPDFReal 0 1).comp
        (measurable_fst.add (measurable_const.mul measurable_snd.sqrt))).aestronglyMeasurable.mul
        (integrable_normalProdPDFReal.integrableOn.aestronglyMeasurable.comp_snd)
    · filter_upwards with p
      have hnn : 0 ≤ K p := mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (normalProdPDFReal_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_right ?_ (normalProdPDFReal_nonneg p.2)
      rw [gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p.1 + 2 * Real.sqrt p.2)]))
  have hpos : ∫ t in Set.Ioi (0 : ℝ), normalProdPDFReal t * g t =
      ∫ u in (0 : ℝ)..w, 2 * ∫ t in Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) * normalProdPDFReal t := by
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        normalProdPDFReal t * g t =
          2 * ∫ u in (0 : ℝ)..w, K (u, t) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hset : {x | 0 < nonsymmMinOfProd x t ∧ nonsymmMinOfProd x t ≤ w} =
          Set.Ico (-(2 * Real.sqrt t + w)) (-(2 * Real.sqrt t)) ∪
            Set.Ioc (2 * Real.sqrt t) (2 * Real.sqrt t + w) := by
        ext x; simp only [Set.mem_ofPred_eq, nonsymmMinOfProd_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h]
        exact affineIntervalMin_pos_le_iff (by positivity)
      dsimp [g, K]
      rw [hset, gaussian01_real_Ico_neg_union_Ioc (by positivity) hw,
        ← integral_Ioc_gaussianPDFReal_shift (2 * Real.sqrt t) w,
        intervalIntegral.integral_mul_const]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le hw]
    have hK_prod : Integrable K
        ((volume.restrict (Set.Ioc 0 w)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hK_int
    rw [← integral_integral_swap hK_prod, ← integral_const_mul]
  have hint_u1 : IntervalIntegrable (gaussianPDFReal 0 1) volume 0 w :=
    (by rw [gaussianPDFReal_def]; fun_prop :
      Continuous (gaussianPDFReal 0 1)).intervalIntegrable 0 w
  have hint_u2 : IntervalIntegrable
      (fun u ↦ 2 * ∫ t in Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) * normalProdPDFReal t) volume 0 w := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hw, IntegrableOn]
    have hK_prod : Integrable K
        ((volume.restrict (Set.Ioc 0 w)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hK_int
    exact hK_prod.integral_prod_left.const_mul 2
  rw [← hsplit, hneg, hpos, ← intervalIntegral.integral_add hint_u1 hint_u2]

/-- **Example 5c (`sec:Examples`, eq. 307)**: Positive-part CDF of `𝒲 = nonsymmLimitMin X Y Z`
for mutually independent standard normal random variables `X, Y, Z`. -/
theorem ex5_gaussian_nonsymm_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ w} =
      ∫ u in (0 : ℝ)..w, (gaussianPDFReal 0 1 u +
        2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) *
          normalProdPDFReal t) :=
  ex5_gaussian_nonsymm_cdf_W_pos_core (hX_YZ.comp measurable_id measurable_mul) hYZ hX hY hZ hw

/-- **Example 5a (`sec:Examples`, eq. 294, `iIndepFun` form)**: Exact CDF of
`𝒱 = nonsymmLimitMax X Y Z` for `iIndepFun ![X, Y, Z] P` standard normal entries. -/
theorem ex5_gaussian_nonsymm_cdf_V_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) (y : ℝ) :
    P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      if 0 ≤ y then
        2 * ∫ v in (0 : ℝ)..y,
          ((∫ t in (0 : ℝ)..(((y - v) / 2) ^ 2), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..((y ^ 2 - v ^ 2) / 4), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v
      else 0 :=
  ex5_gaussian_nonsymm_cdf_V_core
    (indepFun_mul_of_iIndepFun hindep hX.aemeasurable hY.aemeasurable hZ.aemeasurable)
    (hindep.indepFun (i := 1) (j := 2) (by decide)) hX hY hZ y

/-- **Example 5b (`sec:Examples`, eq. 302, `iIndepFun` form)**: Singularity probability `c_1` for
`iIndepFun ![X, Y, Z] P` standard normal entries. -/
theorem ex5_gaussian_nonsymm_c1_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} =
      2 * (∫ t in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t) -
        1 / 2 :=
  ex5_gaussian_nonsymm_c1_core
    (indepFun_mul_of_iIndepFun hindep hX.aemeasurable hY.aemeasurable hZ.aemeasurable)
    (hindep.indepFun (i := 1) (j := 2) (by decide)) hX hY hZ

/-- **Example 5c (`sec:Examples`, eq. 307, `iIndepFun` form)**: Positive-part CDF of
`𝒲 = nonsymmLimitMin X Y Z` for `iIndepFun ![X, Y, Z] P` standard normal entries. -/
theorem ex5_gaussian_nonsymm_cdf_W_pos_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ w} =
      ∫ u in (0 : ℝ)..w, (gaussianPDFReal 0 1 u +
        2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) *
          normalProdPDFReal t) :=
  ex5_gaussian_nonsymm_cdf_W_pos_core
    (indepFun_mul_of_iIndepFun hindep hX.aemeasurable hY.aemeasurable hZ.aemeasurable)
    (hindep.indepFun (i := 1) (j := 2) (by decide)) hX hY hZ hw

/-! ### 2. Strict Bounds, Leibniz Density, Ratio Distribution, and Joint CDF Convergence -/

private lemma ex5_gaussian_nonsymm_c1_bounds_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    0 < P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} ∧
      P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} < 1 / 2 := by
  rw [ex5_gaussian_nonsymm_c1_core hXT hYZ hX hY hZ]
  have hint_prod : IntegrableOn
      (fun t ↦ cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t)
      (Set.Ioi (0 : ℝ)) := by
    refine integrable_normalProdPDFReal.integrableOn.mono' ?_ ?_
    · exact ((monotone_cdf _).measurable.comp
        (measurable_const.mul measurable_id.sqrt)).aestronglyMeasurable.mul
        integrable_normalProdPDFReal.integrableOn.aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg
        (cdf_nonneg (gaussianReal 0 1) (2 * Real.sqrt t)) (normalProdPDFReal_nonneg t))]
      exact mul_le_of_le_one_left (normalProdPDFReal_nonneg t)
        (cdf_le_one (gaussianReal 0 1) (2 * Real.sqrt t))
  have hint_half : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * normalProdPDFReal t) (Set.Ioi (0 : ℝ)) :=
    integrable_normalProdPDFReal.integrableOn.const_mul (1 / 2)
  have h1 : 0 < ∫ t in Set.Ioi (0 : ℝ),
      (cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t -
        (1 / 2 : ℝ) * normalProdPDFReal t) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_prod.sub hint_half)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hcdf : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) (2 * Real.sqrt t) := by
        rw [← cdf_gaussianReal_self 0 one_ne_zero]
        exact (cdf (gaussianReal 0 1)).mono (by positivity)
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcdf (normalProdPDFReal_nonneg t))
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
          (fun t ↦ cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t -
            (1 / 2 : ℝ) * normalProdPDFReal t) ∩ Set.Ioi (0 : ℝ) := by
        intro t ht
        refine ⟨Function.mem_support.mpr (ne_of_gt ?_), ht⟩
        have hcdf : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) (2 * Real.sqrt t) := by
          rw [← cdf_gaussianReal_self 0 one_ne_zero]
          exact strictMono_cdf_gaussianReal 0 one_ne_zero (by have : 0 < t := ht; positivity)
        have hnp := normalProdPDFReal_pos ht
        nlinarith
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have h2 : 0 < ∫ t in Set.Ioi (0 : ℝ),
      (normalProdPDFReal t - cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (integrable_normalProdPDFReal.integrableOn.sub hint_prod)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact sub_nonneg.mpr (mul_le_of_le_one_left (normalProdPDFReal_nonneg t)
        (cdf_le_one (gaussianReal 0 1) (2 * Real.sqrt t)))
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
          (fun t ↦ normalProdPDFReal t -
            cdf (gaussianReal 0 1) (2 * Real.sqrt t) * normalProdPDFReal t) ∩
          Set.Ioi (0 : ℝ) := by
        intro t ht
        refine ⟨Function.mem_support.mpr (ne_of_gt ?_), ht⟩
        have hcdf := cdf_gaussianReal_lt_one 0 one_ne_zero (2 * Real.sqrt t)
        have hnp := normalProdPDFReal_pos ht
        nlinarith
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [integral_sub hint_prod hint_half, integral_const_mul, setIntegral_Ioi_normalProdPDFReal] at h1
  rw [integral_sub integrable_normalProdPDFReal.integrableOn hint_prod,
    setIntegral_Ioi_normalProdPDFReal] at h2
  exact ⟨by linarith, by linarith⟩

/-- **Example 5b' (`sec:Examples`, eq. 302)**: Strict bounds `0 < c_1 < 1 / 2` for the singularity
probability `c_1 = P(𝒲 = 0)` in the non-symmetric Standard Normal model. -/
theorem ex5_gaussian_nonsymm_c1_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    0 < P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} ∧
      P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} < 1 / 2 :=
  ex5_gaussian_nonsymm_c1_bounds_core (hX_YZ.comp measurable_id measurable_mul) hYZ hX hY hZ

/-- **Example 5b' (`sec:Examples`, eq. 302, `iIndepFun` form)**: Strict bounds `0 < c_1 < 1 / 2`
for `iIndepFun ![X, Y, Z] P` standard normal entries. -/
theorem ex5_gaussian_nonsymm_c1_bounds_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    0 < P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} ∧
      P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} < 1 / 2 :=
  ex5_gaussian_nonsymm_c1_bounds_core
    (indepFun_mul_of_iIndepFun hindep hX.aemeasurable hY.aemeasurable hZ.aemeasurable)
    (hindep.indepFun (i := 1) (j := 2) (by decide)) hX hY hZ

private lemma prob_nonsymm_W_pos_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} =
      1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} := by
  have : IsProbabilityMeasure (ProbabilityTheory.normalProductMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_normalProductMeasure one_pos
  have hT : HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P :=
    hasLaw_mul_gaussianReal_one hYZ hY hZ
  have hprod :
      HasLaw (fun ω ↦ (X ω, Y ω * Z ω))
        ((gaussianReal 0 1).prod (ProbabilityTheory.normalProductMeasure 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hT).mp hXT
  have hmeas0 : MeasurableSet {p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = 0} :=
    measurableSet_nonsymmMinOfProd_eq_zero
  have hmeas_pos : MeasurableSet {p : ℝ × ℝ | 0 < nonsymmMinOfProd p.1 p.2} :=
    measurableSet_Ioi.preimage measurable_nonsymmMinOfProd
  have hEq1 : {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} =
      {ω | 0 < nonsymmMinOfProd (X ω, Y ω * Z ω).1 (X ω, Y ω * Z ω).2} := by
    ext ω; simp [nonsymmLimitMin_apply]
  have hEq2 : {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} =
      {ω | nonsymmMinOfProd (X ω, Y ω * Z ω).1 (X ω, Y ω * Z ω).2 = 0} := by
    ext ω; simp [nonsymmLimitMin_apply]
  rw [hEq1, hEq2, hprod.measureReal_eq (p := fun p ↦ 0 < nonsymmMinOfProd p.1 p.2) hmeas_pos,
    hprod.measureReal_eq (p := fun p ↦ nonsymmMinOfProd p.1 p.2 = 0) hmeas0]
  have hcompl : {p : ℝ × ℝ | 0 < nonsymmMinOfProd p.1 p.2} =
      {p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = 0}ᶜ := by
    ext p
    have hnn : 0 ≤ nonsymmMinOfProd p.1 p.2 := by
      rw [nonsymmMinOfProd_apply]; split_ifs
      · exact affineIntervalMin_nonneg _ _
      · exact abs_nonneg _
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne hnn (Ne.symm h)⟩
  rw [hcompl, measureReal_compl hmeas0, probReal_univ]

/-- **Example 5b'' (`sec:Examples`, eqs. 305–307)**: Positive-part event mass
`P(𝒲 > 0) = 1 - P(𝒲 = 0)` and strict positivity `0 < P(𝒲 > 0)` in the non-symmetric
Standard Normal model. -/
theorem ex5_gaussian_nonsymm_prob_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} =
        1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} ∧
      0 < P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} := by
  have hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P := hX_YZ.comp measurable_id measurable_mul
  have heq := prob_nonsymm_W_pos_eq_one_sub hXT hYZ hX hY hZ
  exact ⟨heq, by rw [heq]; linarith [(ex5_gaussian_nonsymm_c1_bounds hX_YZ hYZ hX hY hZ).2]⟩

private lemma ex5_gaussian_nonsymm_cond_cdf_W_pos_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ w} /
      P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} =
      ∫ u in (0 : ℝ)..w,
        (1 / (1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0})) *
          (gaussianPDFReal 0 1 u +
            2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) *
              normalProdPDFReal t) := by
  rw [prob_nonsymm_W_pos_eq_one_sub hXT hYZ hX hY hZ,
    ex5_gaussian_nonsymm_cdf_W_pos_core hXT hYZ hX hY hZ hw]
  have hfun : (fun u : ℝ ↦ (1 / (1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0})) *
        (gaussianPDFReal 0 1 u + 2 * ∫ t in Set.Ioi (0 : ℝ),
          gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) * normalProdPDFReal t)) =
      fun u : ℝ ↦ (gaussianPDFReal 0 1 u + 2 * ∫ t in Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) * normalProdPDFReal t) /
        (1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0}) := by
    ext u; ring
  rw [hfun, intervalIntegral.integral_div]

/-- **Example 5c' (`sec:Examples`, eq. 307)**: Conditional positive-part CDF of `𝒲` given `𝒲 > 0`
for independent Standard Normal entries. -/
theorem ex5_gaussian_nonsymm_cond_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ w} /
      P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} =
      ∫ u in (0 : ℝ)..w,
        (1 / (1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0})) *
          (gaussianPDFReal 0 1 u +
            2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) *
              normalProdPDFReal t) :=
  ex5_gaussian_nonsymm_cond_cdf_W_pos_core
    (hX_YZ.comp measurable_id measurable_mul) hYZ hX hY hZ hw

private lemma gaussian_nonsymm_W_density_continuous :
    Continuous (fun u : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ),
      gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) * normalProdPDFReal t) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  refine continuousAt_of_dominated
    (bound := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * normalProdPDFReal t) ?_ ?_
    (integrable_normalProdPDFReal.const_mul _).integrableOn ?_
  · exact Filter.Eventually.of_forall fun u ↦ ((measurable_gaussianPDFReal 0 1).comp
      (measurable_const.add (measurable_const.mul
        measurable_id.sqrt))).aestronglyMeasurable.mul
      integrable_normalProdPDFReal.integrableOn.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u ↦ ae_of_all _ fun t ↦ ?_
    rw [Real.norm_of_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (normalProdPDFReal_nonneg t))]
    refine mul_le_mul_of_nonneg_right ?_ (normalProdPDFReal_nonneg t)
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u + 2 * Real.sqrt t)]))
  · filter_upwards with t
    have hcont_u : Continuous (fun u : ℝ ↦ gaussianPDFReal 0 1 (u + 2 * Real.sqrt t)) := by
      rw [gaussianPDFReal_def]; fun_prop
    exact (hcont_u.mul continuous_const).continuousAt

/-- **Example 5c'' (`sec:Examples`, eq. 307)**: Leibniz-rule derivative of the conditional CDF of
`𝒲` given `𝒲 > 0`, yielding the density `f_{𝒲 1_{𝒲 > 0}}(w)` in eq. (307) for `0 < w`. -/
theorem ex5_gaussian_nonsymm_hasDerivAt_cond_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 < w) :
    HasDerivAt
      (fun u ↦ P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ u} /
        P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)})
      ((1 / (1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0})) *
        (gaussianPDFReal 0 1 w +
          2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + 2 * Real.sqrt t) *
            normalProdPDFReal t)) w := by
  let k : ℝ := 1 / (1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0})
  let g : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 u +
    2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * Real.sqrt t) * normalProdPDFReal t
  have hg_cont : Continuous (fun u ↦ k * g u) := continuous_const.mul
    ((by rw [gaussianPDFReal_def]; fun_prop : Continuous (gaussianPDFReal 0 1)).add
      (continuous_const.mul gaussian_nonsymm_W_density_continuous))
  have hderiv : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, k * g t) (k * g w) w :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 w)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hw] with u hu
  exact ex5_gaussian_nonsymm_cond_cdf_W_pos hX_YZ hYZ hX hY hZ (le_of_lt hu)

private lemma nonsymm_ratio_le_one_subset {Ω : Type*} (X Y Z : Ω → ℝ) {z : ℝ} (hz : z ≤ 1) :
    {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} ⊆
      {ω | Y ω = 0} ∪ {ω | Z ω = 0} := by
  intro ω ⟨hpos, hle⟩
  rw [div_le_iff₀ hpos] at hle
  have heq : nonsymmLimitMin (X ω) (Y ω) (Z ω) = nonsymmLimitMax (X ω) (Y ω) (Z ω) :=
    le_antisymm (nonsymmLimitMin_le_nonsymmLimitMax _ _ _) (by nlinarith)
  rcases lt_trichotomy (Y ω * Z ω) 0 with hneg | hzero | hpos_bc
  · rw [nonsymmLimitMin_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le)),
      nonsymmLimitMax_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le))] at heq
    have hlt : X ω ^ 2 < X ω ^ 2 - 4 * (Y ω * Z ω) := by linarith
    have hsqrt : |X ω| < Real.sqrt (X ω ^ 2 - 4 * (Y ω * Z ω)) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    linarith
  · exact mul_eq_zero.mp hzero
  · have hr : 0 < Real.sqrt (Y ω * Z ω) := Real.sqrt_pos.mpr hpos_bc
    have hsmin : symmLimitMin (X ω) (Real.sqrt (Y ω * Z ω)) =
        nonsymmLimitMin (X ω) (Y ω) (Z ω) := by
      simp [symmLimitMin_apply, nonsymmLimitMin_apply, hpos_bc, abs_of_pos hr]
    have hsmax : symmLimitMax (X ω) (Real.sqrt (Y ω * Z ω)) =
        nonsymmLimitMax (X ω) (Y ω) (Z ω) := by
      simp [symmLimitMax_apply, nonsymmLimitMax_apply, hpos_bc, abs_of_pos hr]
    have hmem : () ∈ {_u : Unit | 0 < symmLimitMin (X ω) (Real.sqrt (Y ω * Z ω)) ∧
        symmLimitMax (X ω) (Real.sqrt (Y ω * Z ω)) /
          symmLimitMin (X ω) (Real.sqrt (Y ω * Z ω)) ≤ 1} := by
      rw [hsmin, hsmax, ← heq, div_self hpos.ne']
      exact ⟨hpos, le_rfl⟩
    exact absurd (symm_ratio_le_one_subset_snd_eq_zero (fun _ : Unit ↦ X ω)
      (fun _ : Unit ↦ Real.sqrt (Y ω * Z ω)) hmem) hr.ne'

/-- **Example 5d (`sec:Examples`, eq. 311, `z ≤ 1`)**: For every `z ≤ 1` and independent Standard
Normal entries `X, Y, Z`, the conditioning event satisfies `0 < P(𝒲 > 0)`, and both the joint
probability `P(0 < 𝒲 ∧ 𝒱 / 𝒲 ≤ z)` and the conditional probability
`P(0 < 𝒲 ∧ 𝒱 / 𝒲 ≤ z) / P(𝒲 > 0)` equal `0`. -/
theorem ex5_gaussian_nonsymm_ratio_le_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {z : ℝ} (hz : z ≤ 1) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} = 0 ∧
      0 < P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} ∧
      P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} /
        P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} = 0 := by
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hy0 : P {ω | Y ω = 0} = 0 := by
    have hpre : {ω | Y ω = 0} = Y ⁻¹' {(0 : ℝ)} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable (MeasurableSet.singleton 0),
      hY.map_eq, measure_singleton]
  have hz0 : P {ω | Z ω = 0} = 0 := by
    have hpre : {ω | Z ω = 0} = Z ⁻¹' {(0 : ℝ)} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (MeasurableSet.singleton 0),
      hZ.map_eq, measure_singleton]
  have h0 : P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
      nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (nonsymm_ratio_le_one_subset X Y Z hz) (measure_union_null hy0 hz0)
  exact ⟨h0, (ex5_gaussian_nonsymm_prob_W_pos hX_YZ hYZ hX hY hZ).2, by rw [h0, zero_div]⟩

private lemma measurable_nonsymmMaxOfProd :
    Measurable (fun p : ℝ × ℝ ↦ nonsymmMaxOfProd p.1 p.2) := by
  simp_rw [nonsymmMaxOfProd_apply, affineAbsMax_def]
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ ?_
  · exact ((measurable_fst.sub (measurable_const.mul measurable_snd.sqrt)).norm).max
      ((measurable_fst.add (measurable_const.mul measurable_snd.sqrt)).norm)
  · exact ((measurable_fst.pow_const 2).sub (measurable_const.mul measurable_snd)).sqrt

private lemma nonsymmMinOfProd_neg_left (v t : ℝ) :
    nonsymmMinOfProd (-v) t = nonsymmMinOfProd v t := by
  rw [nonsymmMinOfProd_apply, nonsymmMinOfProd_apply]
  split_ifs with ht
  · have hneg : -(-v) / (2 * Real.sqrt t) = -(-v / (2 * Real.sqrt t)) := by ring
    by_cases hr : affineRootInUnit (-v) (2 * Real.sqrt t)
    · have hr' : affineRootInUnit v (2 * Real.sqrt t) := by
        rw [affineRootInUnit_iff] at hr ⊢
        rcases hr with ⟨hb, hlo, hhi⟩
        rw [hneg] at hlo hhi
        exact ⟨hb, by linarith, by linarith⟩
      rw [affineIntervalMin_of_root hr, affineIntervalMin_of_root hr']
    · have hr' : ¬ affineRootInUnit v (2 * Real.sqrt t) := fun h ↦ hr <| by
        rw [affineRootInUnit_iff] at h ⊢
        rcases h with ⟨hb, hlo, hhi⟩
        rw [hneg]
        exact ⟨hb, by linarith, by linarith⟩
      rw [affineIntervalMin_of_not_root hr, affineIntervalMin_of_not_root hr',
        affineAbsMin_apply, affineAbsMin_apply]
      have h1 : |-v - 2 * Real.sqrt t| = |v + 2 * Real.sqrt t| := by
        rw [show -v - 2 * Real.sqrt t = -(v + 2 * Real.sqrt t) by ring, abs_neg]
      have h2 : |-v + 2 * Real.sqrt t| = |v - 2 * Real.sqrt t| := by
        rw [show -v + 2 * Real.sqrt t = -(v - 2 * Real.sqrt t) by ring, abs_neg]
      rw [h1, h2, min_comm]
  · simp [abs_neg]

private lemma nonsymmMaxOfProd_neg_left (v t : ℝ) :
    nonsymmMaxOfProd (-v) t = nonsymmMaxOfProd v t := by
  rw [nonsymmMaxOfProd_apply, nonsymmMaxOfProd_apply]
  split_ifs with ht
  · rw [affineAbsMax_apply, affineAbsMax_apply]
    have h1 : |-v - 2 * Real.sqrt t| = |v + 2 * Real.sqrt t| := by
      rw [show -v - 2 * Real.sqrt t = -(v + 2 * Real.sqrt t) by ring, abs_neg]
    have h2 : |-v + 2 * Real.sqrt t| = |v - 2 * Real.sqrt t| := by
      rw [show -v + 2 * Real.sqrt t = -(v - 2 * Real.sqrt t) by ring, abs_neg]
    rw [h1, h2, max_comm]
  · simp

private lemma nonsymm_pos_and_ratio_gt_one_slice {v z : ℝ} (hv : 0 < v) (hz : 1 < z) :
    {t : ℝ | 0 < nonsymmMinOfProd v t ∧ nonsymmMaxOfProd v t / nonsymmMinOfProd v t ≤ z} =
      Set.Icc (-((z ^ 2 - 1) * v ^ 2 / 4)) 0 ∪
        Set.Ioc 0 (((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2) := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
  by_cases ht : 0 < t
  · rw [nonsymmMinOfProd_apply, nonsymmMaxOfProd_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have hnot_le : ¬ (t ≤ 0) := not_le.mpr ht
    simp only [hnot_le, and_false, false_or, ht, true_and]
    let b : ℝ := 2 * Real.sqrt t
    have hb : 0 < b := by positivity
    have hroot_iff : ∀ b0 : ℝ, 0 < b0 → (b0 < v ↔ ¬ affineRootInUnit v b0) := fun b0 hb0 ↦ by
      rw [affineRootInUnit_iff, not_and_or, not_ne_iff, Set.mem_Icc, not_and_or, not_le, not_le]
      constructor
      · intro hlt
        right; left
        exact (div_lt_iff₀ hb0).mpr (by linarith)
      · intro h
        rcases h with h0 | hlt | hgt
        · exact absurd h0 hb0.ne'
        · have h1 := (div_lt_iff₀ hb0).mp hlt
          linarith
        · have h1 := (lt_div_iff₀ hb0).mp hgt
          linarith
    constructor
    · rintro ⟨hpos, hle⟩
      have hnroot : ¬ affineRootInUnit v b := fun hr ↦ by
        rw [affineIntervalMin_of_root hr] at hpos; exact lt_irrefl 0 hpos
      have hbv : b < v := (hroot_iff b hb).mpr hnroot
      have hmin : affineIntervalMin v b = v - b := by
        rw [affineIntervalMin_of_not_root hnroot, affineAbsMin_apply,
          abs_of_pos (by linarith), abs_of_pos (by linarith), min_eq_left (by linarith)]
      have hmax : affineAbsMax v b = v + b := by
        rw [affineAbsMax_apply, abs_of_pos (by linarith), abs_of_pos (by linarith),
          max_eq_right (by linarith)]
      rw [hmin, hmax, div_le_iff₀ (by linarith)] at hle
      have hsqrt_le : Real.sqrt t ≤ (z - 1) / (2 * (z + 1)) * v := by
        have hlin : Real.sqrt t * (2 * (z + 1)) ≤ (z - 1) * v := by
          dsimp [b] at hle; linarith
        have hden : 0 < 2 * (z + 1) := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hden]
        exact hlin
      have hsq : Real.sqrt t ^ 2 ≤ ((z - 1) / (2 * (z + 1)) * v) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg t) hsqrt_le 2
      rw [Real.sq_sqrt ht.le] at hsq
      calc t ≤ ((z - 1) / (2 * (z + 1)) * v) ^ 2 := hsq
        _ = ((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2 := by ring
    · intro htle
      have hsq : t ≤ ((z - 1) / (2 * (z + 1)) * v) ^ 2 := by
        calc t ≤ ((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2 := htle
          _ = ((z - 1) / (2 * (z + 1)) * v) ^ 2 := by ring
      have hsqrt_le : Real.sqrt t ≤ (z - 1) / (2 * (z + 1)) * v := by
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hlin : (z + 1) * b ≤ (z - 1) * v := by
        have hden : 0 < 2 * (z + 1) := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hsqrt_le
        dsimp [b]; linarith
      have hbv : b < v := by nlinarith
      have hnroot : ¬ affineRootInUnit v b := (hroot_iff b hb).mp hbv
      have hmin : affineIntervalMin v b = v - b := by
        rw [affineIntervalMin_of_not_root hnroot, affineAbsMin_apply,
          abs_of_pos (by linarith), abs_of_pos (by linarith), min_eq_left (by linarith)]
      have hmax : affineAbsMax v b = v + b := by
        rw [affineAbsMax_apply, abs_of_pos (by linarith), abs_of_pos (by linarith),
          max_eq_right (by linarith)]
      rw [hmin, hmax, div_le_iff₀ (by linarith)]
      exact ⟨by linarith, by linarith⟩
  · rw [nonsymmMinOfProd_apply, nonsymmMaxOfProd_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    have htle : t ≤ 0 := not_lt.mp ht
    simp only [ht, false_and, or_false, htle, and_true, abs_of_pos hv, hv, true_and]
    have hnn : 0 ≤ v ^ 2 - 4 * t := by nlinarith
    constructor
    · intro hle
      rw [div_le_iff₀ hv] at hle
      have hsq : v ^ 2 - 4 * t ≤ (z * v) ^ 2 := by
        calc v ^ 2 - 4 * t = Real.sqrt (v ^ 2 - 4 * t) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ (z * v) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      linarith
    · intro hlo
      rw [div_le_iff₀ hv]
      have hsq : v ^ 2 - 4 * t ≤ (z * v) ^ 2 := by linarith
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h1

/-- **Example 5d' (`sec:Examples`, eq. 311 repaired for `z > 1`)**: Exact distribution of
`𝒱 / 𝒲` on `{𝒲 > 0}` for independent Standard Normal entries when `1 < z`, both unnormalized
and conditioned on `𝒲 > 0`. -/
theorem ex5_gaussian_nonsymm_ratio_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {z : ℝ} (hz : 1 < z) :
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} =
      2 * ∫ v in Set.Ioi (0 : ℝ),
        ((∫ t in (0 : ℝ)..((z ^ 2 - 1) * v ^ 2 / 4), normalProdPDFReal t) +
          ∫ t in (0 : ℝ)..(((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2), normalProdPDFReal t) *
        gaussianPDFReal 0 1 v ∧
    P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} /
        P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} =
      (2 / (1 - P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0})) *
        ∫ v in Set.Ioi (0 : ℝ),
          ((∫ t in (0 : ℝ)..((z ^ 2 - 1) * v ^ 2 / 4), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..(((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v := by
  have : IsProbabilityMeasure (ProbabilityTheory.normalProductMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_normalProductMeasure one_pos
  have hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P := hX_YZ.comp measurable_id measurable_mul
  have hT : HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P :=
    hasLaw_mul_gaussianReal_one hYZ hY hZ
  have hdis : P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} =
      2 * ∫ v in Set.Ioi (0 : ℝ),
        ((∫ t in (0 : ℝ)..((z ^ 2 - 1) * v ^ 2 / 4), normalProdPDFReal t) +
          ∫ t in (0 : ℝ)..(((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2), normalProdPDFReal t) *
        gaussianPDFReal 0 1 v := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < nonsymmMinOfProd p.2 p.1 ∧
      nonsymmMaxOfProd p.2 p.1 / nonsymmMinOfProd p.2 p.1 ≤ z}
    have hE_eq : {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z} =
        {ω | (Y ω * Z ω, X ω) ∈ E} := by
      ext ω; simp [E, nonsymmLimitMin_apply, nonsymmLimitMax_apply, nonsymmMaxOfProd_apply]
    have hE_meas : MeasurableSet E := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ nonsymmMinOfProd p.2 p.1) :=
        measurable_nonsymmMinOfProd.comp measurable_swap
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ nonsymmMaxOfProd p.2 p.1) :=
        measurable_nonsymmMaxOfProd.comp measurable_swap
      exact (measurableSet_Ioi.preimage hm1).inter (measurableSet_Iic.preimage (hm2.div hm1))
    rw [hE_eq, prob_pair_eq_integral_snd hXT.symm hT hX hE_meas,
      integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
    simp_rw [smul_eq_mul]
    let g : ℝ → ℝ := fun v ↦ (ProbabilityTheory.normalProductMeasure 1).real
      {t | 0 < nonsymmMinOfProd v t ∧ nonsymmMaxOfProd v t / nonsymmMinOfProd v t ≤ z}
    have hg_meas : Measurable g := (measurable_measure_prodMk_right hE_meas).ennreal_toReal
    have hg_int : Integrable fun v ↦ gaussianPDFReal 0 1 v * g v := by
      refine (integrable_gaussianPDFReal 0 1).mono'
        ((measurable_gaussianPDFReal 0 1).aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 v) measureReal_nonneg)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 v) measureReal_le_one
    have hg_even : ∀ v, gaussianPDFReal 0 1 (-v) * g (-v) = gaussianPDFReal 0 1 v * g v := by
      intro v
      have hge : g (-v) = g v := by
        dsimp [g]; congr 1; ext t
        simp only [Set.mem_ofPred_eq, nonsymmMinOfProd_neg_left, nonsymmMaxOfProd_neg_left]
      have hphi : gaussianPDFReal 0 1 (-v) = gaussianPDFReal 0 1 v := by
        simp [gaussianPDFReal_def]
      rw [hphi, hge]
    change ∫ v, gaussianPDFReal 0 1 v * g v = _
    rw [integral_even_eq_two_mul_Ioi hg_int hg_even]
    have hval : ∀ v ∈ Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 v * g v =
          ((∫ t in (0 : ℝ)..((z ^ 2 - 1) * v ^ 2 / 4), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..(((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v := by
      intro v hv
      have hv_pos : 0 < v := hv
      dsimp [g]
      rw [nonsymm_pos_and_ratio_gt_one_slice hv_pos hz]
      have hdisj : Disjoint (Set.Icc (-((z ^ 2 - 1) * v ^ 2 / 4)) 0)
          (Set.Ioc 0 (((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2)) :=
        Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
      rw [measureReal_union hdisj measurableSet_Ioc,
        normalProductMeasure_one_real_apply measurableSet_Icc,
        normalProductMeasure_one_real_apply measurableSet_Ioc]
      have hlo : -((z ^ 2 - 1) * v ^ 2 / 4) ≤ 0 := by
        have hz2 : 0 ≤ z ^ 2 - 1 := by nlinarith
        have hpos_term : 0 ≤ (z ^ 2 - 1) * v ^ 2 / 4 := by positivity
        linarith
      have hhi : 0 ≤ ((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2 := by positivity
      have hint1 : ∫ t in Set.Icc (-((z ^ 2 - 1) * v ^ 2 / 4)) 0, normalProdPDFReal t =
          ∫ t in (0 : ℝ)..((z ^ 2 - 1) * v ^ 2 / 4), normalProdPDFReal t := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlo,
          ← neg_zero, ← intervalIntegral.integral_comp_neg]
        simp only [neg_zero, normalProdPDFReal_neg]
      have hint2 : ∫ t in Set.Ioc 0 (((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2),
            normalProdPDFReal t =
          ∫ t in (0 : ℝ)..(((z - 1) / (2 * (z + 1))) ^ 2 * v ^ 2), normalProdPDFReal t :=
        (intervalIntegral.integral_of_le hhi).symm
      rw [hint1, hint2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hval]
  refine ⟨hdis, ?_⟩
  rw [hdis, prob_nonsymm_W_pos_eq_one_sub hXT hYZ hX hY hZ, mul_div_right_comm]

private lemma ex5_gaussian_nonsymm_prob_W_eq_zero_of_ne_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {x : ℝ} (hx : x ≠ 0) :
    P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} = 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.normalProductMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_normalProductMeasure one_pos
  have hT : HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P :=
    hasLaw_mul_gaussianReal_one hYZ hY hZ
  have hE_eq : {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} =
      {ω | (X ω, Y ω * Z ω) ∈ {p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = x}} := by
    ext ω; simp [nonsymmLimitMin_apply]
  have hE_meas : MeasurableSet {p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = x} :=
    (measurableSet_singleton x).preimage measurable_nonsymmMinOfProd
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hzero : ∀ t : ℝ, (gaussianReal 0 1).real {u | nonsymmMinOfProd u t = x} = 0 := by
    intro t
    have hfin : {u | nonsymmMinOfProd u t = x}.Finite := by
      by_cases ht : 0 < t
      · let b : ℝ := 2 * Real.sqrt t
        have hsub : {u | nonsymmMinOfProd u t = x} ⊆
            {b + x, -(b + x), b - x, -(b - x)} := by
          intro u hu
          change nonsymmMinOfProd u t = x at hu
          rw [nonsymmMinOfProd_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)] at hu
          by_cases hroot : affineRootInUnit u b
          · rw [affineIntervalMin_of_root hroot] at hu; exact absurd hu.symm hx
          · rw [affineIntervalMin_of_not_root hroot, affineAbsMin_apply] at hu
            rcases min_cases |u - b| |u + b| with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq] at hu
              rcases abs_eq (by linarith [abs_nonneg (u - b)] : 0 ≤ x) |>.mp hu with h | h
              · simp [show u = b + x by linarith]
              · simp [show u = b - x by linarith]
            · rw [heq] at hu
              rcases abs_eq (by linarith [abs_nonneg (u + b)] : 0 ≤ x) |>.mp hu with h | h
              · simp [show u = -(b - x) by linarith]
              · simp [show u = -(b + x) by linarith]
        exact Set.Finite.subset (by simp) hsub
      · have hsub : {u | nonsymmMinOfProd u t = x} ⊆ {x, -x} := by
          intro u hu
          change nonsymmMinOfProd u t = x at hu
          rw [nonsymmMinOfProd_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)] at hu
          rcases abs_eq (by linarith [abs_nonneg u] : 0 ≤ x) |>.mp hu with h | h
          · simp [h]
          · simp [show u = -x by linarith]
        exact Set.Finite.subset (by simp) hsub
    rw [measureReal_def, hfin.measure_zero, ENNReal.toReal_zero]
  rw [← measureReal_eq_zero_iff, hE_eq, prob_pair_eq_integral_snd hXT hX hT hE_meas]
  simp only [Set.mem_ofPred_eq, hzero, integral_zero]

/-- **Example 5e (`sec:Examples`, item 5 with `thm:Jue04May1451`)**: Every nonzero point `x ≠ 0`
is a non-atom of `𝒲 = nonsymmLimitMin X Y Z` in the non-symmetric Standard Normal model. -/
theorem ex5_gaussian_nonsymm_prob_W_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {x : ℝ} (hx : x ≠ 0) :
    P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} = 0 :=
  ex5_gaussian_nonsymm_prob_W_eq_zero_of_ne_core
    (hX_YZ.comp measurable_id measurable_mul) hYZ hX hY hZ hx

/-- **Example 5e (`sec:Examples`, item 5, `iIndepFun` form)**: Every nonzero point `x ≠ 0` is a
non-atom of `𝒲` for `iIndepFun ![X, Y, Z] P` standard normal entries. -/
theorem ex5_gaussian_nonsymm_prob_W_eq_zero_of_ne_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {x : ℝ} (hx : x ≠ 0) :
    P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} = 0 :=
  ex5_gaussian_nonsymm_prob_W_eq_zero_of_ne_core
    (indepFun_mul_of_iIndepFun hindep hX.aemeasurable hY.aemeasurable hZ.aemeasurable)
    (hindep.indepFun (i := 1) (j := 2) (by decide)) hX hY hZ hx

/-- **Example 5f (`sec:Examples`, item 5 with `thm:Jue04May1451`)**: Asymptotic joint CDF
convergence of `(|λ|_min(T_n^{(3)}), |λ|_max(T_n^{(3)}))` for independent Standard Normal entries
at any `(x, y)` with `x ≠ 0`. -/
theorem ex5_gaussian_nonsymm_tendsto_jointCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hmX : Measurable X) (hmY : Measurable Y) (hmZ : Measurable Z)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Tendsto
      (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ x ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ y})
      atTop
      (nhds (P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} -
        P.real {ω | Y ω * Z ω = 0 ∧ x < |X ω| ∧ |X ω| ≤ y} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
          x < 0 ∧ 0 ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
          x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
          affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} -
        P.real {ω | Y ω * Z ω < 0 ∧ x < |X ω| ∧
          |X ω| ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y})) :=
  tendsto_jointCDF_nonsymmTridiagToeplitz P hmX hmY hmZ
    (ex5_gaussian_nonsymm_prob_W_eq_zero_of_ne hX_YZ hYZ hX hY hZ hx)

/-- **Example 5g (`sec:Examples`, item 5)**: For every finite `n ≥ 1`, a non-symmetric
tridiagonal Toeplitz matrix with independent Standard Normal entry `X` independent of `(Y, Z)`
is almost surely invertible (`P(σ_min(T_n^{(3)}) = 0) = 0` and `P(|λ|_min(T_n^{(3)}) = 0) = 0`).
-/
theorem ex5_gaussian_nonsymm_finite_n_singular_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY_meas : AEMeasurable Y P) (hZ_meas : AEMeasurable Z P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 ∧
    P.real {ω | minAbsEigenvalue (by omega)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 := by
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P := hX_YZ.comp measurable_id measurable_mul
  refine prob_tridiagToeplitz_singular_eq_zero_of_indepFun_mul
    hXT hX.aemeasurable (hY_meas.mul hZ_meas) (fun r ↦ ?_) hn
  have hpre : {ω | X ω = r} = X ⁻¹' {r} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable (MeasurableSet.singleton r),
    hX.map_eq]
  exact measure_singleton r

/-- **Example 5g (`sec:Examples`, item 5, `iIndepFun` form)**: Finite-`n` almost sure
invertibility for `iIndepFun ![X, Y, Z] P` standard normal entries. -/
theorem ex5_gaussian_nonsymm_finite_n_singular_zero_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY_meas : AEMeasurable Y P) (hZ_meas : AEMeasurable Z P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 ∧
    P.real {ω | minAbsEigenvalue (by omega)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 := by
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine prob_tridiagToeplitz_singular_eq_zero_of_indepFun_mul
    (indepFun_mul_of_iIndepFun hindep hX.aemeasurable hY_meas hZ_meas) hX.aemeasurable
    (hY_meas.mul hZ_meas) (fun r ↦ ?_) hn
  have hpre : {ω | X ω = r} = X ⁻¹' {r} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable (MeasurableSet.singleton r),
    hX.map_eq]
  exact measure_singleton r

/-- **Example 5h (`sec:Examples`, lines 94 & 305)**: Because exact finite-`n` singularity has
probability `0` for every `n ≥ 1` while `0 < c_1 = P(𝒲 = 0)`, neither
`P(σ_min(T_n^{(3)}) = 0)` nor `P(|λ|_min(T_n^{(3)}) = 0)` converges to `c_1` as `n → ∞`. -/
theorem ex5_gaussian_nonsymm_not_tendsto_prob_min_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    (¬ Tendsto (fun n ↦ P.real {ω |
      minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0})
      atTop (nhds (P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0}))) ∧
    (¬ Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0})
      atTop (nhds (P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0}))) := by
  have hc1_pos := (ex5_gaussian_nonsymm_c1_bounds hX_YZ hYZ hX hY hZ).1
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have ht0 : Tendsto (fun n ↦ P.real {ω |
        minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0})
        atTop (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
        (ex5_gaussian_nonsymm_finite_n_singular_zero hX_YZ hX hY.aemeasurable
          hZ.aemeasurable hn).1.symm⟩)
    linarith [tendsto_nhds_unique ht ht0]
  · have ht0 : Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0})
        atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only
      have heq : {ω | ∃ (hpos : 0 < n),
          minAbsEigenvalue hpos (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
          {ω | minAbsEigenvalue (by omega)
            (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} := by
        ext ω; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
      rw [heq]
      exact (ex5_gaussian_nonsymm_finite_n_singular_zero hX_YZ hX hY.aemeasurable
        hZ.aemeasurable hn).2.symm
    linarith [tendsto_nhds_unique ht ht0]

/-- Non-vacuity witness for Example 5 on `Ω := Fin 3 → ℝ`,
`P := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)`, `X := (· 0)`, `Y := (· 1)`, `Z := (· 2)`. -/
theorem ex5_gaussian_nonsymm_nonvacuity :
    let P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
    let X : (Fin 3 → ℝ) → ℝ := (· 0)
    let Y : (Fin 3 → ℝ) → ℝ := (· 1)
    let Z : (Fin 3 → ℝ) → ℝ := (· 2)
    IsProbabilityMeasure P ∧
      Measurable X ∧
      Measurable Y ∧
      Measurable Z ∧
      iIndepFun ![X, Y, Z] P ∧
      HasLaw X (gaussianReal 0 1) P ∧
      HasLaw Y (gaussianReal 0 1) P ∧
      HasLaw Z (gaussianReal 0 1) P ∧
      (0 < P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} ∧
        P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} < 1 / 2) ∧
      0 < P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} ∧
      P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 1} = 0 := by
  dsimp only
  let μ : Fin 3 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P : Measure (Fin 3 → ℝ) := Measure.pi μ
  let X : (Fin 3 → ℝ) → ℝ := (· 0)
  let Y : (Fin 3 → ℝ) → ℝ := (· 1)
  let Z : (Fin 3 → ℝ) → ℝ := (· 2)
  have hP : IsProbabilityMeasure P := inferInstance
  have hmX : Measurable X := measurable_pi_apply 0
  have hmY : Measurable Y := measurable_pi_apply 1
  have hmZ : Measurable Z := measurable_pi_apply 2
  have hX : HasLaw X (gaussianReal 0 1) P := (measurePreserving_eval μ 0).hasLaw
  have hY : HasLaw Y (gaussianReal 0 1) P := (measurePreserving_eval μ 1).hasLaw
  have hZ : HasLaw Z (gaussianReal 0 1) P := (measurePreserving_eval μ 2).hasLaw
  have hind0 : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hfun : (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) = ![X, Y, Z] := by
    ext i ω; fin_cases i <;> rfl
  have hind : iIndepFun ![X, Y, Z] P := hfun ▸ hind0
  have hYZ : IndepFun Y Z P := hind.indepFun (i := 1) (j := 2) (by decide)
  have hpos : 0 < P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω)} := by
    rw [prob_nonsymm_W_pos_eq_one_sub
      (indepFun_mul_of_iIndepFun hind hX.aemeasurable hY.aemeasurable hZ.aemeasurable)
      hYZ hX hY hZ]
    linarith [(ex5_gaussian_nonsymm_c1_bounds_of_iIndepFun hind hX hY hZ).2]
  exact ⟨hP, hmX, hmY, hmZ, hind, hX, hY, hZ,
    ex5_gaussian_nonsymm_c1_bounds_of_iIndepFun hind hX hY hZ,
    hpos,
    ex5_gaussian_nonsymm_prob_W_eq_zero_of_ne_of_iIndepFun hind hX hY hZ one_ne_zero⟩

/-- **Counterexample for eq. (311) (`sec:Examples`, item 5)**: Evaluating the naive
unconditional substitution of eq. (294) and eq. (307) into eq. (311) at `z = 1`—including the
prefactor `1 / (1 - c_1)` where `c_1 < 1 / 2`—yields a strictly positive real number, contradicting
`ex5_gaussian_nonsymm_ratio_le_eq_zero` (`P(0 < 𝒲 ∧ 𝒱 / 𝒲 ≤ 1) = 0`). -/
theorem counterexample_ex5_eq311 :
    let c1 : ℝ :=
      2 * (∫ t in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (2 * Real.sqrt t) *
        normalProdPDFReal t) - 1 / 2
    c1 < 1 / 2 ∧
      0 < (1 / (1 - c1)) * ∫ w in Set.Ioi (0 : ℝ),
        (2 * ∫ v in (0 : ℝ)..w,
          ((∫ t in (0 : ℝ)..(((w - v) / 2) ^ 2), normalProdPDFReal t) +
            ∫ t in (0 : ℝ)..((w ^ 2 - v ^ 2) / 4), normalProdPDFReal t) *
          gaussianPDFReal 0 1 v) *
        (gaussianPDFReal 0 1 w +
          2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + 2 * Real.sqrt t) *
            normalProdPDFReal t) := by
  dsimp only
  obtain ⟨_, _, _, _, hind, hX, hY, hZ, hc1_bounds, _, _⟩ := ex5_gaussian_nonsymm_nonvacuity
  have hc1_lt :
      2 * (∫ t in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (2 * Real.sqrt t) *
        normalProdPDFReal t) - 1 / 2 < 1 / 2 := by
    rw [← ex5_gaussian_nonsymm_c1_of_iIndepFun hind hX hY hZ]
    exact hc1_bounds.2
  refine ⟨hc1_lt, mul_pos (div_pos one_pos (by linarith)) ?_⟩
  let F : ℝ → ℝ := fun b ↦ ∫ t in (0 : ℝ)..b, normalProdPDFReal t
  let f : ℝ → ℝ → ℝ := fun w v ↦
    (F (((w - v) / 2) ^ 2) + F ((w ^ 2 - v ^ 2) / 4)) * gaussianPDFReal 0 1 v
  let A : ℝ → ℝ := fun w ↦ 2 * ∫ v in (0 : ℝ)..w, f w v
  let B : ℝ → ℝ := fun w ↦ gaussianPDFReal 0 1 w +
    2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + 2 * Real.sqrt t) * normalProdPDFReal t
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive
      (fun _ _ ↦ integrable_normalProdPDFReal.intervalIntegrable) 0
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hf_cont : Continuous f.uncurry := by
    change Continuous (fun p : ℝ × ℝ ↦
      (F (((p.1 - p.2) / 2) ^ 2) + F ((p.1 ^ 2 - p.2 ^ 2) / 4)) * gaussianPDFReal 0 1 p.2)
    refine ((hF_cont.comp (((continuous_fst.sub continuous_snd).div_const 2).pow 2)).add
      (hF_cont.comp ((((continuous_fst.pow 2).sub
        (continuous_snd.pow 2)).div_const 4)))).mul (hpdf_cont.comp continuous_snd)
  have hA_cont : ContinuousOn A (Set.Ioi (0 : ℝ)) :=
    (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hf_cont continuous_id)).continuousOn
  have hB_cont : ContinuousOn B (Set.Ioi (0 : ℝ)) :=
    (hpdf_cont.add (continuous_const.mul gaussian_nonsymm_W_density_continuous)).continuousOn
  have hF_nonneg : ∀ {b : ℝ}, 0 ≤ b → 0 ≤ F b := fun hb ↦
    intervalIntegral.integral_nonneg hb fun _ _ ↦ normalProdPDFReal_nonneg _
  have hF_le_half : ∀ {b : ℝ}, 0 ≤ b → F b ≤ 1 / 2 := fun hb ↦ by
    dsimp [F]
    rw [intervalIntegral.integral_of_le hb, ← setIntegral_Ioi_normalProdPDFReal]
    exact setIntegral_mono_set integrable_normalProdPDFReal.integrableOn
      (Filter.Eventually.of_forall normalProdPDFReal_nonneg)
      (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
  have hA_nonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ A w := fun w hw ↦
    mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hw.out.le fun v hv ↦ by
      refine mul_nonneg (add_nonneg (hF_nonneg (sq_nonneg _))
        (hF_nonneg (by have : 0 ≤ v := hv.1; have : v ≤ w := hv.2; nlinarith)))
        (gaussianPDFReal_nonneg 0 1 v))
  have hA_le : ∀ w ∈ Set.Ioi (0 : ℝ), A w ≤ 2 := fun w hw ↦ by
    have hle : ∫ v in (0 : ℝ)..w, f w v ≤ ∫ v in (0 : ℝ)..w, gaussianPDFReal 0 1 v := by
      refine intervalIntegral.integral_mono_on hw.out.le
        ((hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 w)
        (hpdf_cont.intervalIntegrable 0 w) fun v hv ↦ ?_
      have h12 : F (((w - v) / 2) ^ 2) + F ((w ^ 2 - v ^ 2) / 4) ≤ 1 := by
        have h1 := hF_le_half (sq_nonneg ((w - v) / 2))
        have h2 := hF_le_half (show 0 ≤ (w ^ 2 - v ^ 2) / 4 by
          have : 0 ≤ v := hv.1; have : v ≤ w := hv.2; nlinarith)
        linarith
      exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 v) h12
    have hpdf_le : ∫ v in (0 : ℝ)..w, gaussianPDFReal 0 1 v ≤ 1 := by
      rw [intervalIntegral.integral_of_le hw.out.le]
      exact (setIntegral_le_integral (integrable_gaussianPDFReal 0 1)
        (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 1))).trans_eq
        (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    dsimp [A]; linarith
  have hB_nonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ B w := fun w _ ↦
    add_nonneg (gaussianPDFReal_nonneg 0 1 w)
      (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
        mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (normalProdPDFReal_nonneg t)))
  have hB_int : IntegrableOn B (Set.Ioi (0 : ℝ)) := by
    let K : ℝ × ℝ → ℝ := fun p ↦
      gaussianPDFReal 0 1 (p.1 + 2 * Real.sqrt p.2) * normalProdPDFReal p.2
    have h2d : IntegrableOn K (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      have hbound : IntegrableOn (fun p : ℝ × ℝ ↦
          gaussianPDFReal 0 1 p.1 * normalProdPDFReal p.2)
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (integrable_gaussianPDFReal 0 1).integrableOn.mul_prod
          integrable_normalProdPDFReal.integrableOn
      have hK_meas : AEStronglyMeasurable K
          (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ normalProdPDFReal p.2)
            (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
          have hcomp : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ normalProdPDFReal p.2)
              (volume.prod volume) :=
            integrable_normalProdPDFReal.aestronglyMeasurable.comp_snd
          rw [← Measure.volume_eq_prod] at hcomp
          exact hcomp.restrict
        exact ((measurable_gaussianPDFReal 0 1).comp
          (measurable_fst.add (measurable_const.mul measurable_snd.sqrt))).aestronglyMeasurable.mul
          h2
      refine hbound.mono' hK_meas ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 _)
        (normalProdPDFReal_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (normalProdPDFReal_nonneg p.2)
      have hp1 : (0 : ℝ) < p.1 := hp.1
      exact (antitoneOn_gaussianPDFReal 0 1) hp1.le
        (show (0 : ℝ) ≤ p.1 + 2 * Real.sqrt p.2 by positivity)
        (by linarith [Real.sqrt_nonneg p.2])
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2d
    exact (integrable_gaussianPDFReal 0 1).integrableOn.add (h2d.integral_prod_left.const_mul 2)
  have hF_int : IntegrableOn (fun w ↦ A w * B w) (Set.Ioi (0 : ℝ)) := by
    refine (hB_int.const_mul 2).mono'
      ((hA_cont.mul hB_cont).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (hA_nonneg w hw) (hB_nonneg w hw))]
    exact mul_le_mul_of_nonneg_right (hA_le w hw) (hB_nonneg w hw)
  have hA2 : 0 < A 2 := by
    dsimp [A]
    refine mul_pos zero_lt_two ?_
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      dsimp
      exact mul_nonneg (add_nonneg (hF_nonneg (sq_nonneg _))
        (hF_nonneg (by have : 0 ≤ v := hv.1.le; have : v ≤ 2 := hv.2; nlinarith)))
        (gaussianPDFReal_nonneg 0 1 v)
    · have hsub : Set.Ioo (0 : ℝ) 2 ⊆ Function.support (f 2) ∩ Set.Ioc 0 2 := by
        intro v hv
        refine ⟨Function.mem_support.mpr (ne_of_gt ?_), hv.1, hv.2.le⟩
        have ha : 0 < ((2 - v) / 2) ^ 2 := by have : v < 2 := hv.2; positivity
        have hF_pos : 0 < F (((2 - v) / 2) ^ 2) := by
          dsimp [F]
          rw [intervalIntegral.integral_of_le ha.le]
          refine (setIntegral_pos_iff_support_of_nonneg_ae
            (Filter.Eventually.of_forall normalProdPDFReal_nonneg)
            integrable_normalProdPDFReal.integrableOn).mpr ?_
          have hsub_t : Set.Ioo 0 (((2 - v) / 2) ^ 2) ⊆
              Function.support normalProdPDFReal ∩ Set.Ioc 0 (((2 - v) / 2) ^ 2) :=
            fun t ht ↦ ⟨Function.mem_support.mpr (ne_of_gt (normalProdPDFReal_pos ht.1)),
              ht.1, ht.2.le⟩
          have hvol_t : 0 < volume (Set.Ioo 0 (((2 - v) / 2) ^ 2)) := by
            rw [Real.volume_Ioo]; simp [ha]
          exact lt_of_lt_of_le hvol_t (measure_mono hsub_t)
        have hF2_nn : 0 ≤ F ((2 ^ 2 - v ^ 2) / 4) :=
          hF_nonneg (by have : 0 < v := hv.1; have : v < 2 := hv.2; nlinarith)
        exact mul_pos (by linarith) (gaussianPDFReal_pos 0 1 v one_ne_zero)
      have hvol : 0 < volume (Set.Ioo (0 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
      exact lt_of_lt_of_le hvol (measure_mono hsub)
  have hB2 : 0 < B 2 := by
    have h1 : 0 < gaussianPDFReal 0 1 2 := gaussianPDFReal_pos 0 1 2 one_ne_zero
    have h2 : 0 ≤ 2 * ∫ t in Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 (2 + 2 * Real.sqrt t) * normalProdPDFReal t :=
      mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
        mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (normalProdPDFReal_nonneg t))
    dsimp [B]; linarith
  exact integral_pos_of_continuousOn_Ioi (hA_cont.mul hB_cont)
    (fun w hw ↦ mul_nonneg (hA_nonneg w hw) (hB_nonneg w hw)) hF_int
    (x₀ := (2 : ℝ)) (by simp) (mul_pos hA2 hB2)

end

end

end Papers.arxiv_2305_11971
