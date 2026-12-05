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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_11971.Examples

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Worked Symmetric Distributional Example: Standard Normal Entries

Formalizes Section 4 (`sec:Examples`, item 3, equations 258, 264, 268, and 275) of Paulo
Manrique-Mirón, *"Condition Number of Random Tridiagonal Toeplitz Matrix"* (`arXiv:2305.11971`),
covering independent Standard Normal entries `X, Y ~ N(0, 1)` in the symmetric tridiagonal
Toeplitz model:
- Exact CDF of `V = symmLimitMax X Y` (eq. 258);
- Integral and polar closed-form expressions for `c_0 = P(W = 0) = (π + arctan(24/7)) / (2π)`
  and strict bounds `7 / 10 < c_0 < 1` (eq. 264, line 266);
- Positive-part CDF, conditional CDF, and Leibniz density for `W 1_{W > 0}` (eq. 268);
- Repaired ratio distribution for `z ≤ 1` (`P(W > 0, V / W ≤ z) = 0`) and `1 < z`, plus strict
  positivity counterexamples for eqs. (274)–(275);
- Non-atomicity `P(W = x) = 0` (`x ≠ 0`), asymptotic joint CDF convergence, and non-vacuity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_11971

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal Real

public section

noncomputable section

/-! ### 1. Standard Normal Density, CDF, and Polar-Coordinate Helpers -/

private lemma gaussian01_pdf_continuous : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

private lemma gaussian01_pdf_le_inv_sqrt_two_pi (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_zero_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

private lemma gaussian01_pdf_antitoneOn_Ici : AntitoneOn (gaussianPDFReal 0 1) (Set.Ici 0) :=
  antitoneOn_gaussianPDFReal 0 1

private lemma gaussian01_real_Icc_symm (a : ℝ) (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Icc (-a) a) =
      cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-a) := by
  have h := measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (l := -a) (r := a)
    (s := Set.Icc (-a) a) (by linarith) Set.Ioo_subset_Icc_self Set.Subset.rfl
  simpa using h

private lemma gaussian01_real_Ico_neg_union_Ioc (b w : ℝ) (hb : 0 < b) (hw : 0 ≤ w) :
    (gaussianReal 0 1).real (Set.Ico (-(b + w)) (-b) ∪ Set.Ioc b (b + w)) =
      2 * (cdf (gaussianReal 0 1) (b + w) - cdf (gaussianReal 0 1) b) := by
  have hdisj : Disjoint (Set.Ico (-(b + w)) (-b)) (Set.Ioc b (b + w)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  rw [measureReal_union hdisj measurableSet_Ioc]
  have h1 := measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (l := -(b + w)) (r := -b)
    (s := Set.Ico (-(b + w)) (-b)) (by linarith) Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self
  have h2 := measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (l := b) (r := b + w)
    (s := Set.Ioc b (b + w)) (by linarith) Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] at h1 h2
  rw [h1, h2, cdf_gaussianReal_zero_one_neg b, cdf_gaussianReal_zero_one_neg (b + w)]
  ring

private lemma gaussian01_integral_factor {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (heven : ∀ y, (gaussianReal 0 1).real {x | (x, -y) ∈ E} =
      (gaussianReal 0 1).real {x | (x, y) ∈ E}) :
    ∫ y, (gaussianReal 0 1).real {x | (x, y) ∈ E} ∂gaussianReal 0 1 =
      2 * ∫ v in Set.Ioi (0 : ℝ),
        (gaussianReal 0 1).real {x | (x, v) ∈ E} * gaussianPDFReal 0 1 v := by
  let g : ℝ → ℝ := fun v ↦ (gaussianReal 0 1).real {x | (x, v) ∈ E}
  have hg_int : Integrable fun v ↦ g v * gaussianPDFReal 0 1 v := by
    refine Integrable.mono' (integrable_gaussianPDFReal 0 1) ?_ ?_
    · exact ((measurable_measure_prodMk_right hE).ennreal_toReal).aestronglyMeasurable.mul
        (measurable_gaussianPDFReal 0 1).aestronglyMeasurable
    · filter_upwards with v
      have hv := gaussianPDFReal_nonneg 0 1 v
      rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hv)]
      exact mul_le_of_le_one_left hv measureReal_le_one
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)]
  have hfeven : ∀ y, g (-y) * gaussianPDFReal 0 1 (-y) = g y * gaussianPDFReal 0 1 y := fun y ↦ by
    dsimp [g]; rw [heven y, gaussianPDFReal_zero_neg 1 y]
  exact integral_even_eq_two_mul_Ioi hg_int hfeven

private lemma symmLimitMin_eq_zero_iff_abs_le (x y : ℝ) :
    symmLimitMin x y = 0 ↔ |x| ≤ 2 * |y| := by
  by_cases hy : y = 0
  · subst hy
    have hnot : ¬affineRootInUnit x (2 * |(0 : ℝ)|) := by simp [affineRootInUnit_iff]
    rw [symmLimitMin_apply, affineIntervalMin_of_not_root hnot, affineAbsMin_apply]
    simp [abs_nonpos_iff]
  · rw [symmLimitMin_apply, affineIntervalMin_eq_zero_iff_Icc (by positivity), Set.mem_Icc, abs_le]

private lemma prod_gaussian01_real_eq_integral {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real S =
      ∫ p : ℝ × ℝ, S.indicator (fun p ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) p := by
  have hmeas_ind : Measurable
      (S.indicator (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)) :=
    ((measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd)).indicator hS
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p ↦ Set.indicator_nonneg
      (fun q _ ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 q.1) (gaussianPDFReal_nonneg 0 1 q.2)) p)
    hmeas_ind.aestronglyMeasurable, measureReal_def]
  congr 1
  have hind_ofReal : (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (S.indicator (fun q ↦ gaussianPDFReal 0 1 q.1 * gaussianPDFReal 0 1 q.2) p)) =
      S.indicator (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
    ext p; by_cases hp : p ∈ S
    · simp [hp, gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1)]
    · simp [hp]
  rw [hind_ofReal, Measure.prod_apply hS, Measure.volume_eq_prod, lintegral_prod]
  · have hmeas_sec :
        Measurable fun x : ℝ ↦ (volume.withDensity (gaussianPDF 0 1)) (Prod.mk x ⁻¹' S) := by
      rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact measurable_measure_prodMk_left hS
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas_sec]
    refine lintegral_congr fun x ↦ ?_; dsimp only [Pi.mul_apply]
    rw [withDensity_apply _ (measurable_prodMk_left hS),
      ← lintegral_indicator (measurable_prodMk_left hS), ← lintegral_const_mul _
        ((measurable_gaussianPDF 0 1).indicator (measurable_prodMk_left hS))]
    congr 1; ext y; by_cases hxy : (x, y) ∈ S <;> simp [hxy]
  · exact (((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)).indicator hS |>.aemeasurable

private lemma gaussian01_pdf_polar (r θ : ℝ) :
    gaussianPDFReal 0 1 (r * Real.cos θ) * gaussianPDFReal 0 1 (r * Real.sin θ) =
      (2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2 / 2)) := by
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-((r * Real.cos θ) ^ 2 / 2)) * Real.exp (-((r * Real.sin θ) ^ 2 / 2)) =
      Real.exp (-(r ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1
    calc -((r * Real.cos θ) ^ 2 / 2) + -((r * Real.sin θ) ^ 2 / 2)
        = -(r ^ 2 / 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = -(r ^ 2 / 2) := by rw [Real.cos_sq_add_sin_sq θ, mul_one]
  calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r * Real.cos θ) ^ 2 / 2))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r * Real.sin θ) ^ 2 / 2)))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        (Real.exp (-((r * Real.cos θ) ^ 2 / 2)) * Real.exp (-((r * Real.sin θ) ^ 2 / 2))) := by
        ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2 / 2)) := by rw [hsqrt, hexp]

private lemma integral_Ioi_mul_exp_neg_half_sq :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2 / 2)) = 1 := by
  let F : ℝ → ℝ := fun r ↦ -Real.exp (-(r ^ 2 / 2))
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (r * Real.exp (-(r ^ 2 / 2))) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-r) r := by
      convert (((by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r)
        ).div_const 2).neg using 1; ring
    convert ((by simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-(r ^ 2 / 2))).comp r h1 :
      HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) (Real.exp (-(r ^ 2 / 2)) * (-r)) r)).neg
      using 1; ring
  have hcont : Continuous F := by unfold F; fun_prop
  have htop : Tendsto F atTop (nhds 0) := by
    have hquad : Tendsto (fun r : ℝ ↦ -(r ^ 2 / 2)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa [F] using (Real.tendsto_exp_atBot.comp hquad).neg
  have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(r ^ 2 / 2))) (Set.Ioi 0) := by
    have hrew : (fun r : ℝ ↦ r * Real.exp (-(r ^ 2 / 2))) =
        fun r ↦ r * Real.exp (-(1 / 2) * r ^ 2) := funext fun r ↦ by ring_nf
    rw [hrew]; exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint htop]; simp [F]

private lemma abs_cos_le_two_mul_abs_sin_iff (θ : ℝ) :
    |Real.cos θ| ≤ 2 * |Real.sin θ| ↔ 1 / 5 ≤ Real.sin θ ^ 2 := by
  rw [(sq_le_sq₀ (abs_nonneg _) (by positivity)).symm, sq_abs, mul_pow, sq_abs,
    show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.cos_sq_add_sin_sq θ]]
  constructor <;> intro h <;> linarith

private lemma angular_cone_measure_Ioo :
    volume.real (Set.Ioo (-Real.pi) Real.pi ∩ {θ : ℝ | |Real.cos θ| ≤ 2 * |Real.sin θ|}) =
      2 * (Real.pi - 2 * Real.arctan (1 / 2)) := by
  let α : ℝ := Real.arctan (1 / 2)
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by norm_num)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / 2)
  have hsinα_sq : Real.sin α ^ 2 = 1 / 5 := by dsimp [α]; rw [Real.sin_sq_arctan]; norm_num
  have hα_mem : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hα_lt.le⟩
  have hpos_iff : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      1 / 5 ≤ Real.sin θ ^ 2 ↔ θ ∈ Set.Icc α (Real.pi - α) := by
    intro θ hθ
    rw [← hsinα_sq, sq_le_sq₀ (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)).le
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le]
    by_cases hhalf : θ ≤ Real.pi / 2
    · have hθ_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, hθ.1], hhalf⟩
      refine ⟨fun hle ↦ ⟨?_, by linarith⟩, fun ⟨hle, _⟩ ↦
        Real.strictMonoOn_sin.monotoneOn hα_mem hθ_mem hle⟩
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hle (Real.strictMonoOn_sin hθ_mem hα_mem hlt)
    · push Not at hhalf
      have hsub_mem : Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, hθ.2], by linarith⟩
      rw [← Real.sin_pi_sub θ]
      refine ⟨fun hle ↦ ⟨by linarith, ?_⟩, fun ⟨_, hle⟩ ↦
        Real.strictMonoOn_sin.monotoneOn hα_mem hsub_mem (by linarith)⟩
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hle (Real.strictMonoOn_sin hsub_mem hα_mem (by linarith))
  let I₁ : Set ℝ := Set.Ioo α (Real.pi - α)
  let I₂ : Set ℝ := Set.Ioo (-Real.pi + α) (-α)
  let N : Set ℝ := {0, α, Real.pi - α, -Real.pi + α, -α}
  have hae : (Set.Ioo (-Real.pi) Real.pi ∩ {θ : ℝ | |Real.cos θ| ≤ 2 * |Real.sin θ|}) =ᵐ[volume]
      (I₁ ∪ I₂) := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun θ hθ ↦ ?_) (Set.toFinite N |>.measure_zero volume)
    simp only [Set.mem_ofPred_eq] at hθ; by_contra hnot
    simp only [N, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    rcases hnot with ⟨hne0, hne1, hne2, hne3, hne4⟩
    apply hθ; constructor
    · rintro ⟨⟨hlo, hhi⟩, hcone⟩
      simp only [Set.mem_ofPred_eq, abs_cos_le_two_mul_abs_sin_iff] at hcone
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have hmem := (hpos_iff (-θ) ⟨by linarith, by linarith⟩).mp (by simpa using hcone)
        exact Or.inr ⟨lt_of_le_of_ne (by linarith [hmem.2]) (Ne.symm hne3),
          lt_of_le_of_ne (by linarith [hmem.1]) hne4⟩
      · have hmem := (hpos_iff θ ⟨hpos, hhi⟩).mp hcone
        exact Or.inl ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne1), lt_of_le_of_ne hmem.2 hne2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by
          simpa [abs_cos_le_two_mul_abs_sin_iff] using
            (hpos_iff θ ⟨by linarith, by linarith⟩).mpr ⟨h1.le, h2.le⟩⟩
      · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        simp only [Set.mem_ofPred_eq, abs_cos_le_two_mul_abs_sin_iff]
        have hmem := (hpos_iff (-θ) ⟨by linarith, by linarith⟩).mpr ⟨by linarith, by linarith⟩
        simpa using hmem
  rw [measureReal_congr hae,
    measureReal_union (Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [h1.1, h2.2])
      measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne,
    Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
  dsimp [α]; ring

private lemma arctan_half_closed_form :
    (Real.pi - 2 * Real.arctan (1 / 2)) / Real.pi =
      (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) := by
  have h1 : 2 * Real.arctan (1 / 2) - Real.arctan (1 / 7) = Real.pi / 4 := by
    simpa [one_div] using Real.two_mul_arctan_inv_2_sub_arctan_inv_7
  have h2 : 2 * Real.arctan (1 / 7) = Real.arctan (7 / 24) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; norm_num
  have h3 : Real.arctan (24 / 7) = Real.pi / 2 - Real.arctan (7 / 24) := by
    have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 7 / 24)
    norm_num at hinv; exact hinv
  field_simp [Real.pi_ne_zero]; linarith

/-! ### 2. Main Results for Example 3 (`sec:Examples`, item 3) -/

/-- **Example 3a (`sec:Examples`, eq. 258)**: Exact CDF of `V = symmLimitMax X Y` for independent
Standard Normal variables `X, Y`. -/
theorem ex3_gaussian_symm_cdf_V {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) (y : ℝ) :
    P.real {ω | symmLimitMax (X ω) (Y ω) ≤ y} =
      if 0 ≤ y then
        2 * ∫ v in (0 : ℝ)..(y / 2),
          (cdf (gaussianReal 0 1) (y - 2 * v) - cdf (gaussianReal 0 1) (-y + 2 * v)) *
            gaussianPDFReal 0 1 v
      else 0 := by
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hE : {ω | symmLimitMax (X ω) (Y ω) ≤ y} =
        {ω | (X ω, Y ω) ∈ {p : ℝ × ℝ | symmLimitMax p.1 p.2 ≤ y}} := rfl
    rw [hE, prob_pair_eq_integral_snd hXY hX hY (measurableSet_symmLimitMax_le y),
      gaussian01_integral_factor (measurableSet_symmLimitMax_le y)
        (fun v ↦ by simp [symmLimitMax_apply, affineAbsMax_apply])]
    have hval : ∀ v ∈ Set.Ioi (0 : ℝ),
        (gaussianReal 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMax p.1 p.2 ≤ y}} *
          gaussianPDFReal 0 1 v =
        if v ≤ y / 2 then
          (cdf (gaussianReal 0 1) (y - 2 * v) - cdf (gaussianReal 0 1) (-y + 2 * v)) *
            gaussianPDFReal 0 1 v
        else 0 := by
      intro v hv
      have hset : {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMax p.1 p.2 ≤ y}} =
          {x | 2 * |v| ≤ y ∧ x ∈ Set.Icc (-(y - 2 * |v|)) (y - 2 * |v|)} := by
        ext x; change symmLimitMax x v ≤ y ↔ _; rw [symmLimitMax_apply]
        exact affineAbsMax_le_iff (b := 2 * |v|) (by positivity)
      simp only [hset, abs_of_pos hv.out]
      by_cases hvy : v ≤ y / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvy h]
        have h2v : 2 * v ≤ y := by linarith
        have hsub : {x | 2 * v ≤ y ∧ x ∈ Set.Icc (-(y - 2 * v)) (y - 2 * v)} =
            Set.Icc (-(y - 2 * v)) (y - 2 * v) := by ext x; simp [h2v]
        rw [hsub, gaussian01_real_Icc_symm (y - 2 * v) (by linarith),
          show -(y - 2 * v) = -y + 2 * v by ring]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvy]
        have hlt : ¬ (2 * v ≤ y) := by linarith
        simp [hlt]
    rw [setIntegral_congr_fun measurableSet_Ioi hval]
    have hIic : Set.Ioi (0 : ℝ) ∩ Set.Iic (y / 2) = Set.Ioc 0 (y / 2) := by
      ext v; simp [Set.mem_Ioc, Set.mem_Ioi, Set.mem_Iic]
    have hind : (fun v : ℝ ↦ if v ≤ y / 2 then
          (cdf (gaussianReal 0 1) (y - 2 * v) - cdf (gaussianReal 0 1) (-y + 2 * v)) *
            gaussianPDFReal 0 1 v
        else 0) =
        (Set.Iic (y / 2)).indicator (fun v ↦
          (cdf (gaussianReal 0 1) (y - 2 * v) - cdf (gaussianReal 0 1) (-y + 2 * v)) *
            gaussianPDFReal 0 1 v) := by
      ext v; by_cases h : v ≤ y / 2 <;> simp [h]
    rw [hind, setIntegral_indicator measurableSet_Iic, hIic,
      ← intervalIntegral.integral_of_le (by linarith)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hemp : {ω | symmLimitMax (X ω) (Y ω) ≤ y} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hy) (symmLimitMax_nonneg _ _)
    rw [hemp, measureReal_empty]

/-- **Example 3b (`sec:Examples`, eq. 264, integral form)**: Integral representation of
`c_0 = P(W = 0)` for independent Standard Normal variables `X, Y`. -/
theorem ex3_gaussian_symm_c0_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    P.real {ω | symmLimitMin (X ω) (Y ω) = 0} =
      4 * ∫ v in Set.Ioi (0 : ℝ),
        (cdf (gaussianReal 0 1) (2 * v) - cdf (gaussianReal 0 1) 0) * gaussianPDFReal 0 1 v := by
  have hE : {ω | symmLimitMin (X ω) (Y ω) = 0} =
      {ω | (X ω, Y ω) ∈ {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}} := rfl
  rw [hE, prob_pair_eq_integral_snd hXY hX hY measurableSet_symmLimitMin_eq_zero,
    gaussian01_integral_factor measurableSet_symmLimitMin_eq_zero
      (fun v ↦ by simp [symmLimitMin_apply])]
  have hcongr : ∫ v in Set.Ioi (0 : ℝ),
        (gaussianReal 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}} *
          gaussianPDFReal 0 1 v =
      2 * ∫ v in Set.Ioi (0 : ℝ),
        (cdf (gaussianReal 0 1) (2 * v) - cdf (gaussianReal 0 1) 0) * gaussianPDFReal 0 1 v := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    have hset : {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}} =
        Set.Icc (-(2 * v)) (2 * v) := by
      ext x; simpa [symmLimitMin_apply, abs_of_pos hv_pos] using
        affineIntervalMin_eq_zero_iff_Icc (x := x) (b := 2 * v) (by linarith)
    rw [hset, gaussian01_real_Icc_symm (2 * v) (by linarith),
      cdf_gaussianReal_zero_one_neg (2 * v), cdf_gaussianReal_self 0 one_ne_zero]
    ring
  rw [hcongr]; ring

/-- **Example 3c (`sec:Examples`, eq. 264, closed form)**: Exact polar-coordinate evaluation
`c_0 = P(W = 0) = (π + arctan(24 / 7)) / (2 * π)` for independent Standard Normal entries. -/
theorem ex3_gaussian_symm_c0_closed_form {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    P.real {ω | symmLimitMin (X ω) (Y ω) = 0} =
      (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ 2 * |p.2|}
  have hS_eq : S = {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0} := by
    ext p; exact (symmLimitMin_eq_zero_iff_abs_le p.1 p.2).symm
  have hS_meas : MeasurableSet S := hS_eq ▸ measurableSet_symmLimitMin_eq_zero
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hset_eq : {ω | symmLimitMin (X ω) (Y ω) = 0} = {ω | (X ω, Y ω) ∈ S} := by
    ext ω; exact symmLimitMin_eq_zero_iff_abs_le (X ω) (Y ω)
  rw [hset_eq, hprod.measureReal_eq (p := fun p ↦ p ∈ S) hS_meas, Set.ofPred_mem_eq,
    prod_gaussian01_real_eq_integral hS_meas, ← integral_comp_polarCoord_symm, polarCoord_target]
  let T : Set ℝ := {θ : ℝ | |Real.cos θ| ≤ 2 * |Real.sin θ|}
  have hT_meas : MeasurableSet T :=
    measurableSet_le (Real.continuous_cos.measurable.norm)
      (measurable_const.mul Real.continuous_sin.measurable.norm)
  have hcongr : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      q.1 • S.indicator (fun p ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
        (polarCoord.symm q) =
      (2 * Real.pi)⁻¹ *
        ((q.1 * Real.exp (-(q.1 ^ 2 / 2))) * T.indicator (fun _ ↦ (1 : ℝ)) q.2) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hmem : polarCoord.symm (r, θ) ∈ S ↔ θ ∈ T := by
      simp only [polarCoord_symm_apply, S, T, Set.mem_ofPred_eq, abs_mul, abs_of_pos hr.out]
      have hmul : r * |Real.cos θ| ≤ 2 * (r * |Real.sin θ|) ↔
          r * |Real.cos θ| ≤ r * (2 * |Real.sin θ|) := by ring_nf
      rw [hmul, mul_le_mul_iff_right₀ hr.out]
    by_cases hθ : θ ∈ T
    · have hSmem : polarCoord.symm (r, θ) ∈ S := hmem.mpr hθ
      rw [Set.indicator_of_mem hSmem, Set.indicator_of_mem hθ, polarCoord_symm_apply,
        gaussian01_pdf_polar]
      simp only [smul_eq_mul]; ring
    · have hSnot : polarCoord.symm (r, θ) ∉ S := fun h ↦ hθ (hmem.mp h)
      rw [Set.indicator_of_notMem hSnot, Set.indicator_of_notMem hθ]; simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (fun r : ℝ ↦ r * Real.exp (-(r ^ 2 / 2))) (T.indicator (fun _ ↦ (1 : ℝ))),
    integral_Ioi_mul_exp_neg_half_sq, setIntegral_indicator hT_meas, setIntegral_const,
    Measure.real_def, ← measureReal_def, smul_eq_mul, mul_one, angular_cone_measure_Ioo]
  have hsimp : (2 * Real.pi)⁻¹ * (1 * (2 * (Real.pi - 2 * Real.arctan (1 / 2)))) =
      (Real.pi - 2 * Real.arctan (1 / 2)) / Real.pi := by field_simp [Real.pi_ne_zero]
  rw [hsimp, arctan_half_closed_form]

private lemma integrableOn_gaussian01_W_joint {w : ℝ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 (p.1 + 2 * p.2) * gaussianPDFReal 0 1 p.2)
      (Set.Ioc 0 w ×ˢ Set.Ioi (0 : ℝ)) := by
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 (p.1 + 2 * p.2) * gaussianPDFReal 0 1 p.2) :=
    (gaussian01_pdf_continuous.comp (continuous_fst.add (continuous_const.mul continuous_snd))).mul
      (gaussian01_pdf_continuous.comp continuous_snd)
  have hbound : IntegrableOn
      (fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * gaussianPDFReal 0 1 p.2)
      (Set.Ioc 0 w ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_const (C := (Real.sqrt (2 * Real.pi))⁻¹)
      measure_Ioc_lt_top.ne).mul_prod (integrable_gaussianPDFReal 0 1).integrableOn
  refine Integrable.mono' hbound hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p _
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_right (gaussian01_pdf_le_inv_sqrt_two_pi _)
    (gaussianPDFReal_nonneg _ _ _)

/-- **Example 3d (`sec:Examples`, eq. 268)**: Positive-part CDF of `W = symmLimitMin X Y`
for independent Standard Normal variables `X, Y`. -/
theorem ex3_gaussian_symm_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ w} =
      ∫ u in (0 : ℝ)..w, 4 * ∫ v in Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v := by
  have hE : {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ w} =
      {ω | (X ω, Y ω) ∈
        {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧ symmLimitMin p.1 p.2 ≤ w}} := rfl
  rw [hE, prob_pair_eq_integral_snd hXY hX hY (measurableSet_symmLimitMin_pos_le w),
    gaussian01_integral_factor (measurableSet_symmLimitMin_pos_le w)
      (fun v ↦ by simp [symmLimitMin_apply])]
  have hint_joint := integrableOn_gaussian01_W_joint (w := w)
  have hcongr_v : ∀ v ∈ Set.Ioi (0 : ℝ),
      (gaussianReal 0 1).real
          {x | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧ symmLimitMin p.1 p.2 ≤ w}} *
          gaussianPDFReal 0 1 v =
      2 * ∫ u in (0 : ℝ)..w, gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v := by
    intro v hv
    have hv_pos : 0 < v := hv
    have hset : {x | (x, v) ∈
          {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧ symmLimitMin p.1 p.2 ≤ w}} =
        Set.Ico (-(2 * v + w)) (-(2 * v)) ∪ Set.Ioc (2 * v) (2 * v + w) := by
      ext x; simpa [symmLimitMin_apply, abs_of_pos hv_pos] using
        affineIntervalMin_pos_le_iff (x := x) (b := 2 * v) (w := w) (by linarith)
    have hmeas_int := gaussian01_real_Ico_neg_union_Ioc (2 * v) w (by linarith) hw
    have hint_u : ∫ u in (0 : ℝ)..w, gaussianPDFReal 0 1 (u + 2 * v) =
        cdf (gaussianReal 0 1) (w + 2 * v) - cdf (gaussianReal 0 1) (2 * v) := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) w,
          HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t + 2 * v))
            (gaussianPDFReal 0 1 (u + 2 * v)) u := fun u _ ↦ by
        simpa [Function.comp_def] using
          (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u + 2 * v)).comp u
            ((hasDerivAt_id u).add_const (2 * v))
      have hint_pdf : IntervalIntegrable (fun u : ℝ ↦ gaussianPDFReal 0 1 (u + 2 * v))
          volume 0 w :=
        (gaussian01_pdf_continuous.comp
          (continuous_id.add continuous_const)).intervalIntegrable 0 w
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pdf, zero_add]
    rw [hset, hmeas_int, intervalIntegral.integral_mul_const, hint_u, add_comm w (2 * v)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_v, integral_const_mul]
  have hswap : ∫ v in Set.Ioi (0 : ℝ), ∫ u in (0 : ℝ)..w,
        gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v =
      ∫ u in (0 : ℝ)..w, ∫ v in Set.Ioi (0 : ℝ),
        gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v := by
    simp_rw [intervalIntegral.integral_of_le hw]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_joint
    exact (integral_integral_swap hint_joint).symm
  rw [hswap, intervalIntegral.integral_const_mul
    (μ := volume) (a := (0 : ℝ)) (b := w) (r := (4 : ℝ))]
  ring

/-- **Example 3e (`sec:Examples`, eq. 275)**: The true probability of `{0 < W ∧ V / W ≤ 1}`
is `0` whenever `Y` has the Standard Normal distribution (hence `P(Y = 0) = 0`), since `W < V`
whenever `W > 0` and `Y ≠ 0`. -/
theorem ex3_gaussian_symm_ratio_le_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ 1} = 0 := by
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hy0 : P {ω | Y ω = 0} = 0 := by
    have hpre : {ω | Y ω = 0} = Y ⁻¹' {(0 : ℝ)} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable (MeasurableSet.singleton 0),
      hY.map_eq]
    exact measure_singleton 0
  rw [measureReal_eq_zero_iff]
  exact measure_mono_null (symm_ratio_le_one_subset_snd_eq_zero X Y) hy0

private lemma arctan_half_le : Real.arctan (1 / 2) ≤ 223 / 480 := by
  let F : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5)
  have hderiv : ∀ t : ℝ, HasDerivAt F (-t ^ 6 / (1 + t ^ 2)) t := by
    intro t
    have hpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3 + x ^ 5 / 5)
        (1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)
    convert (Real.hasDerivAt_arctan t).sub hpoly using 1
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hnonpos : (fun t : ℝ ↦ -t ^ 6 / (1 + t ^ 2)) ≤ 0 := fun t ↦ by
    change -t ^ 6 / (1 + t ^ 2) ≤ 0
    have h1 : 0 ≤ t ^ 6 := by positivity
    have h2 : 0 < 1 + t ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) h2.le
  have hanti : Antitone F := antitone_of_hasDerivAt_nonpos hderiv hnonpos
  have hle : F (1 / 2) ≤ F 0 := hanti (by norm_num)
  dsimp [F] at hle
  rw [Real.arctan_zero] at hle
  linarith

/-- Closed-form numerical bounds `7 / 10 < (π + arctan(24 / 7)) / (2 * π) < 1` for the
Gaussian singularity constant `c_0` (`sec:Examples`, eq. 264, line 266). -/
theorem ex3_gaussian_symm_c0_closed_form_bounds :
    7 / 10 < (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) ∧
      (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harctan_hi : Real.arctan (24 / 7) < Real.pi / 2 := Real.arctan_lt_pi_div_two (24 / 7)
  have hlt1 : (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hpi_d4 : (31415 : ℝ) / 10000 < Real.pi := by
    simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4
  have harctan_lt : Real.arctan (1 / 2) < 3 * Real.pi / 20 := by
    calc Real.arctan (1 / 2) ≤ 223 / 480 := arctan_half_le
      _ < 3 * ((31415 : ℝ) / 10000) / 20 := by norm_num
      _ < 3 * Real.pi / 20 := by gcongr
  have hgt710 : 7 / 10 < (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) := by
    rw [← arctan_half_closed_form, lt_div_iff₀ hpi]
    linarith
  exact ⟨hgt710, hlt1⟩

/-- **Example 3c' (`sec:Examples`, eq. 264, line 266)**: Strict probability bounds
`7 / 10 < c_0 < 1` for the Standard Normal singularity constant `c_0 = P(W = 0)`. -/
theorem ex3_gaussian_symm_c0_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    7 / 10 < P.real {ω | symmLimitMin (X ω) (Y ω) = 0} ∧
      P.real {ω | symmLimitMin (X ω) (Y ω) = 0} < 1 := by
  rw [ex3_gaussian_symm_c0_closed_form hXY hX hY]
  exact ex3_gaussian_symm_c0_closed_form_bounds

private lemma gaussian_symmLimitMin_pos_iff_ne_zero (x y : ℝ) :
    0 < symmLimitMin x y ↔ symmLimitMin x y ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (symmLimitMin_nonneg x y) (Ne.symm h)⟩

private lemma gaussian_prob_W_pos_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0} := by
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmeas0 : MeasurableSet {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0} :=
    measurableSet_symmLimitMin_eq_zero
  have hmeas_pos : MeasurableSet {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2} :=
    measurableSet_Ioi.preimage (measurable_symmLimitMin measurable_fst measurable_snd)
  rw [hprod.measureReal_eq (p := fun p ↦ 0 < symmLimitMin p.1 p.2) hmeas_pos,
    hprod.measureReal_eq (p := fun p ↦ symmLimitMin p.1 p.2 = 0) hmeas0]
  have hcompl : {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2} =
      {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}ᶜ := by
    ext p; exact gaussian_symmLimitMin_pos_iff_ne_zero p.1 p.2
  rw [hcompl, measureReal_compl hmeas0, probReal_univ]

/-- **Example 3d' (`sec:Examples`, eq. 268)**: Positive-part event mass
`P(W > 0) = 1 - P(W = 0)` and strict positivity `0 < P(W > 0)` in the symmetric Standard Normal
model. -/
theorem ex3_gaussian_symm_prob_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0} ∧
      0 < P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} := by
  have heq := gaussian_prob_W_pos_eq_one_sub hXY hX hY
  exact ⟨heq, by rw [heq]; linarith [(ex3_gaussian_symm_c0_bounds hXY hX hY).2]⟩

/-- **Example 3d'' (`sec:Examples`, eq. 268)**: Conditional positive-part CDF of `W` given `W > 0`
for independent Standard Normal entries. -/
theorem ex3_gaussian_symm_cond_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ w} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      ∫ u in (0 : ℝ)..w,
        (4 / (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0})) *
          ∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v := by
  rw [gaussian_prob_W_pos_eq_one_sub hXY hX hY, ex3_gaussian_symm_cdf_W_pos hXY hX hY hw]
  have hfun :
      (fun u : ℝ ↦ (4 / (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0})) *
        ∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v) =
      fun u : ℝ ↦ (4 *
        ∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v) /
          (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0}) := by
    ext u; ring
  rw [hfun, intervalIntegral.integral_div]

private lemma gaussian_W_density_continuous (k : ℝ) :
    Continuous (fun w : ℝ ↦
      ∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + k * v) * gaussianPDFReal 0 1 v) := by
  refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
  refine continuousAt_of_dominated
    (bound := fun v ↦ (Real.sqrt (2 * Real.pi))⁻¹ * gaussianPDFReal 0 1 v)
    (Filter.Eventually.of_forall fun w ↦ ((gaussian01_pdf_continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul
        gaussian01_pdf_continuous).aestronglyMeasurable) ?_
    ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn ?_
  · refine Filter.Eventually.of_forall fun w ↦ ae_of_all _ fun v ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right (gaussian01_pdf_le_inv_sqrt_two_pi _)
      (gaussianPDFReal_nonneg _ _ _)
  · filter_upwards with v
    exact ((gaussian01_pdf_continuous.comp (continuous_id.add continuous_const)).mul
      continuous_const).continuousAt

/-- **Example 3d''' (`sec:Examples`, eq. 268)**: Leibniz-rule derivative of the conditional CDF of
`W` given `W > 0`, giving the density `f_{W 1_{W > 0}}(w)` in eq. (268) for `0 < w`. -/
theorem ex3_gaussian_symm_hasDerivAt_cond_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    {w : ℝ} (hw : 0 < w) :
    HasDerivAt
      (fun u ↦ P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ u} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)})
      ((4 / (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0})) *
        ∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + 2 * v) * gaussianPDFReal 0 1 v) w := by
  let c : ℝ := 4 / (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0})
  let g : ℝ → ℝ := fun u ↦
    ∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + 2 * v) * gaussianPDFReal 0 1 v
  have hg_cont : Continuous (fun u ↦ c * g u) :=
    continuous_const.mul (gaussian_W_density_continuous 2)
  have hderiv : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, c * g t) (c * g w) w :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 w)
      (hg_cont.stronglyMeasurableAtFilter _ _)
      hg_cont.continuousAt
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hw] with u hu
  exact ex3_gaussian_symm_cond_cdf_W_pos hXY hX hY (le_of_lt hu)

private lemma gaussian_eq275_integral_pos {k : ℝ} (hk : 0 < k) :
    0 < ∫ w in Set.Ioi (0 : ℝ),
      (∫ u in (0 : ℝ)..(w / 2),
        (cdf (gaussianReal 0 1) (w - 2 * u) - cdf (gaussianReal 0 1) (-w + 2 * u)) *
          gaussianPDFReal 0 1 u) *
      (∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + k * v) * gaussianPDFReal 0 1 v) := by
  let A : ℝ → ℝ := fun w ↦ ∫ u in (0 : ℝ)..(w / 2),
    (cdf (gaussianReal 0 1) (w - 2 * u) - cdf (gaussianReal 0 1) (-w + 2 * u)) *
      gaussianPDFReal 0 1 u
  let B : ℝ → ℝ := fun w ↦ ∫ v in Set.Ioi (0 : ℝ),
    gaussianPDFReal 0 1 (w + k * v) * gaussianPDFReal 0 1 v
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    Differentiable.continuous fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  have hB_cont_fn : ∀ w : ℝ,
      Continuous (fun v ↦ gaussianPDFReal 0 1 (w + k * v) * gaussianPDFReal 0 1 v) := fun w ↦
    (gaussian01_pdf_continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul gaussian01_pdf_continuous
  have hB_int_fn : ∀ w : ℝ,
      IntegrableOn (fun v ↦ gaussianPDFReal 0 1 (w + k * v) * gaussianPDFReal 0 1 v)
        (Set.Ioi (0 : ℝ)) := fun w ↦ by
    refine ((integrable_gaussianPDFReal 0 1).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).integrableOn.mono' (hB_cont_fn w).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right (gaussian01_pdf_le_inv_sqrt_two_pi _)
      (gaussianPDFReal_nonneg _ _ _)
  have hcont2 : Continuous (Function.uncurry fun (w u : ℝ) ↦
      (cdf (gaussianReal 0 1) (w - 2 * u) - cdf (gaussianReal 0 1) (-w + 2 * u)) *
        gaussianPDFReal 0 1 u) :=
    ((hcdf_cont.comp (continuous_fst.sub (continuous_const.mul continuous_snd))).sub
      (hcdf_cont.comp (continuous_fst.neg.add (continuous_const.mul continuous_snd)))).mul
      (gaussian01_pdf_continuous.comp continuous_snd)
  have hA_cont : ContinuousOn A (Set.Ioi (0 : ℝ)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hcont2 (continuous_id.div_const 2)).continuousOn
  have hB_cont : ContinuousOn B (Set.Ioi (0 : ℝ)) :=
    (gaussian_W_density_continuous k).continuousOn
  have hA_nonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ A w := fun w hw ↦
    intervalIntegral.integral_nonneg (by linarith [hw.out]) fun u hu ↦
      mul_nonneg (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono (by linarith [hu.2])))
        (gaussianPDFReal_nonneg _ _ _)
  have hB_nonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ B w := fun w _ ↦
    setIntegral_nonneg measurableSet_Ioi fun v _ ↦
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hA_le : ∀ w ∈ Set.Ioi (0 : ℝ), A w ≤ 1 := fun w hw ↦ by
    have hint_le : ∫ u in (0 : ℝ)..(w / 2),
          (cdf (gaussianReal 0 1) (w - 2 * u) - cdf (gaussianReal 0 1) (-w + 2 * u)) *
            gaussianPDFReal 0 1 u ≤
        ∫ u in (0 : ℝ)..(w / 2), gaussianPDFReal 0 1 u := by
      refine intervalIntegral.integral_mono_on (by linarith [hw.out])
        ((hcont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (gaussian01_pdf_continuous.intervalIntegrable _ _) fun u _ ↦ ?_
      have hdiff_le :
          cdf (gaussianReal 0 1) (w - 2 * u) - cdf (gaussianReal 0 1) (-w + 2 * u) ≤ 1 := by
        linarith [cdf_le_one (gaussianReal 0 1) (w - 2 * u),
          cdf_nonneg (gaussianReal 0 1) (-w + 2 * u)]
      exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) hdiff_le
    have hpdf_le : ∫ u in (0 : ℝ)..(w / 2), gaussianPDFReal 0 1 u ≤ 1 := by
      rw [intervalIntegral.integral_of_le (by linarith [hw.out])]
      exact (setIntegral_le_integral (integrable_gaussianPDFReal 0 1)
        (Filter.Eventually.of_forall fun u ↦ gaussianPDFReal_nonneg _ _ _)).trans_eq
        (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    exact hint_le.trans hpdf_le
  have hF_int : IntegrableOn (fun w ↦ A w * B w) (Set.Ioi (0 : ℝ)) := by
    have hB_prod : IntegrableOn B (Set.Ioi (0 : ℝ)) := by
      have h2d : IntegrableOn
          (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 (p.1 + k * p.2) * gaussianPDFReal 0 1 p.2)
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        have hcont2d : Continuous
            (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 (p.1 + k * p.2) * gaussianPDFReal 0 1 p.2) :=
          (gaussian01_pdf_continuous.comp
            (continuous_fst.add (continuous_const.mul continuous_snd))).mul
            (gaussian01_pdf_continuous.comp continuous_snd)
        have hbound2 : IntegrableOn
            (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact (integrable_gaussianPDFReal 0 1).integrableOn.mul_prod
            (integrable_gaussianPDFReal 0 1).integrableOn
        refine Integrable.mono' hbound2 hcont2d.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (gaussianPDFReal_nonneg _ _ _))]
        refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg _ _ _)
        have hp1 : (0 : ℝ) < p.1 := hp.1
        have hp2 : (0 : ℝ) < p.2 := hp.2
        have hkv : 0 ≤ k * p.2 := mul_nonneg hk.le hp2.le
        exact gaussian01_pdf_antitoneOn_Ici hp1.le
          (show p.1 + k * p.2 ∈ Set.Ici (0 : ℝ) by change (0 : ℝ) ≤ p.1 + k * p.2; linarith)
          (by linarith)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2d
      exact h2d.integral_prod_left
    refine hB_prod.mono' ((hA_cont.mul hB_cont).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (hA_nonneg w hw) (hB_nonneg w hw))]
    exact mul_le_of_le_one_left (hB_nonneg w hw) (hA_le w hw)
  refine integral_pos_of_continuousOn_Ioi (hA_cont.mul hB_cont)
    (fun w hw ↦ mul_nonneg (hA_nonneg w hw) (hB_nonneg w hw)) hF_int (x₀ := (2 : ℝ)) (by simp) ?_
  have hA2 : 0 < A 2 := by
    let gA : ℝ → ℝ := fun u ↦
      (cdf (gaussianReal 0 1) (2 - 2 * u) - cdf (gaussianReal 0 1) (-2 + 2 * u)) *
        gaussianPDFReal 0 1 u
    have hA_eq2 : A 2 = ∫ u in (0 : ℝ)..1, gA u := by
      dsimp [A]; rw [show (2 / 2 : ℝ) = 1 by norm_num]
    rw [hA_eq2, intervalIntegral.integral_of_le zero_le_one]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hcont2.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg
        (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono (by simp only [id_eq]; linarith [hu.2])))
        (gaussianPDFReal_nonneg _ _ _)
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support gA ∩ Set.Ioc 0 1 := fun u hu ↦
        ⟨Function.mem_support.mpr (ne_of_gt (mul_pos
          (sub_pos.mpr ((strictMono_cdf_gaussianReal 0 one_ne_zero) (by linarith [hu.2])))
          (gaussianPDFReal_pos 0 1 u one_ne_zero))), hu.1, hu.2.le⟩
      have hpos_u : 0 < volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; simp
      exact lt_of_lt_of_le hpos_u (measure_mono hsub)
  have hB2 : 0 < B 2 :=
    integral_pos_of_continuousOn_Ioi (hB_cont_fn 2).continuousOn
      (fun v _ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (hB_int_fn 2) (x₀ := (1 : ℝ)) (by simp)
      (mul_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (gaussianPDFReal_pos 0 1 _ one_ne_zero))
  exact mul_pos hA2 hB2

/-- **Counterexample for eq. (274) (`sec:Examples`, item 3)**: Evaluating the naive
product-density integral of eq. (274) at `z = 1`—including the full prefactor `8 / (1 - c_0)` where
`c_0 = (π + arctan(24 / 7)) / (2 * π) < 1`—yields a strictly positive real number, contradicting
`ex3_gaussian_symm_ratio_le_one_eq_zero` (`P(W > 0, V / W ≤ 1) = 0`). -/
theorem counterexample_ex3_eq275 :
    let c0 : ℝ := (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi)
    c0 < 1 ∧
      0 < (8 / (1 - c0)) * ∫ w in Set.Ioi (0 : ℝ),
        (∫ u in (0 : ℝ)..(w / 2),
          (cdf (gaussianReal 0 1) (w - 2 * u) - cdf (gaussianReal 0 1) (-w + 2 * u)) *
            gaussianPDFReal 0 1 u) *
        (∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + 2 * v) * gaussianPDFReal 0 1 v) := by
  dsimp only
  have hc0_lt : (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) < 1 :=
    ex3_gaussian_symm_c0_closed_form_bounds.2
  refine ⟨hc0_lt, mul_pos (div_pos (by norm_num) (sub_pos.mpr hc0_lt))
    (gaussian_eq275_integral_pos (by norm_num : (0 : ℝ) < 2))⟩

/-- **Literal Counterexample for eq. (275) (`sec:Examples`, item 3)**: Evaluating the literal
`main.tex` line 275 integral (with `gaussianPDFReal 0 1 (w + v)` and prefactor `8 / (1 - c_0)`) at
`z = 1` also yields a strictly positive real number, contradicting `P(W > 0, V / W ≤ 1) = 0`. -/
theorem counterexample_ex3_eq275_literal :
    let c0 : ℝ := (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi)
    c0 < 1 ∧
      0 < (8 / (1 - c0)) * ∫ w in Set.Ioi (0 : ℝ),
        (∫ u in (0 : ℝ)..(w / 2),
          (cdf (gaussianReal 0 1) (w - 2 * u) - cdf (gaussianReal 0 1) (-w + 2 * u)) *
            gaussianPDFReal 0 1 u) *
        (∫ v in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (w + v) * gaussianPDFReal 0 1 v) := by
  dsimp only
  have hc0_lt : (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi) < 1 :=
    ex3_gaussian_symm_c0_closed_form_bounds.2
  refine ⟨hc0_lt, mul_pos (div_pos (by norm_num) (sub_pos.mpr hc0_lt)) ?_⟩
  simpa only [one_mul] using gaussian_eq275_integral_pos zero_lt_one

/-- **Example 3e' (`sec:Examples`, eq. 275, `z ≤ 1`)**: For every `z ≤ 1` and independent Standard
Normal entries `X, Y`, the conditioning event satisfies `0 < P(W > 0)`, and both the joint
probability `P(0 < W ∧ V / W ≤ z)` and the conditional probability
`P(0 < W ∧ V / W ≤ z) / P(W > 0)` equal `0`. -/
theorem ex3_gaussian_symm_ratio_le_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    {z : ℝ} (hz : z ≤ 1) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} = 0 ∧
      0 < P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} ∧
      P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} = 0 := by
  have hsub : {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} ⊆
      {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ 1} :=
    fun ω ⟨hpos, hle⟩ ↦ ⟨hpos, le_trans hle hz⟩
  have h0 : P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    calc P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z}
        ≤ P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ 1} := measureReal_mono hsub
      _ = 0 := ex3_gaussian_symm_ratio_le_one_eq_zero hY
  exact ⟨h0, (ex3_gaussian_symm_prob_W_pos hXY hX hY).2, by rw [h0, zero_div]⟩

private lemma gaussian_symm_pos_and_ratio_gt_one_iff {x y z : ℝ} (hy : 0 < |y|) (_hz : 1 < z) :
    0 < symmLimitMin x y ∧ symmLimitMax x y / symmLimitMin x y ≤ z ↔
      2 * |y| < |x| ∧ |y| ≤ (z - 1) * (|x| - 2 * |y|) / 4 := by
  have hb : 0 < 2 * |y| := by positivity
  by_cases hroot : affineRootInUnit x (2 * |y|)
  · rw [symmLimitMin_apply, affineIntervalMin_of_root hroot]
    have hmem : x ∈ Set.Icc (-(2 * |y|)) (2 * |y|) :=
      (affineIntervalMin_eq_zero_iff_Icc hb).mp (affineIntervalMin_of_root hroot)
    have habs : ¬ (2 * |y| < |x|) := not_lt.mpr (abs_le.mpr hmem)
    simp [habs]
  · have hnot : x ∉ Set.Icc (-(2 * |y|)) (2 * |y|) := fun hmem ↦
      hroot ((affineRootInUnit_iff x (2 * |y|)).mpr
        ⟨hb.ne', (le_div_iff₀ hb).mpr (by linarith [hmem.2]),
          (div_le_iff₀ hb).mpr (by linarith [hmem.1])⟩)
    have hgt : 2 * |y| < |x| := by
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    have hW : symmLimitMin x y = |x| - 2 * |y| := by
      rw [symmLimitMin_apply, affineIntervalMin_of_not_root hroot, affineAbsMin_apply]
      rcases le_total 0 x with hx | hx
      · have h1 : 0 ≤ x - 2 * |y| := by rw [abs_of_nonneg hx] at hgt; linarith
        have h2 : 0 ≤ x + 2 * |y| := by positivity
        rw [abs_of_nonneg h1, abs_of_nonneg h2, min_eq_left (by linarith), abs_of_nonneg hx]
      · have h1 : x + 2 * |y| ≤ 0 := by rw [abs_of_nonpos hx] at hgt; linarith
        have h2 : x - 2 * |y| ≤ 0 := by linarith [abs_nonneg y]
        rw [abs_of_nonpos h2, abs_of_nonpos h1, min_eq_right (by linarith),
          abs_of_nonpos hx]; ring
    have hV : symmLimitMax x y = |x| + 2 * |y| := by
      rw [symmLimitMax_apply, affineAbsMax_apply]
      rcases le_total 0 x with hx | hx
      · have h1 : 0 ≤ x - 2 * |y| := by rw [abs_of_nonneg hx] at hgt; linarith
        have h2 : 0 ≤ x + 2 * |y| := by positivity
        rw [abs_of_nonneg h1, abs_of_nonneg h2, max_eq_right (by linarith), abs_of_nonneg hx]
      · have h1 : x + 2 * |y| ≤ 0 := by rw [abs_of_nonpos hx] at hgt; linarith
        have h2 : x - 2 * |y| ≤ 0 := by linarith [abs_nonneg y]
        rw [abs_of_nonpos h2, abs_of_nonpos h1, max_eq_left (by linarith),
          abs_of_nonpos hx]; ring
    rw [hW, hV]
    have hW_pos : 0 < |x| - 2 * |y| := sub_pos.mpr hgt
    rw [div_le_iff₀ hW_pos]
    constructor
    · rintro ⟨_, hle⟩; exact ⟨hgt, by linarith⟩
    · rintro ⟨_, hle⟩; exact ⟨hW_pos, by linarith⟩

private lemma measurableSet_gaussian_symm_ratio_le (z : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
      symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z} :=
  (measurableSet_Ioi.preimage (measurable_symmLimitMin measurable_fst measurable_snd)).inter
    (measurableSet_Iic.preimage ((measurable_symmLimitMax measurable_fst measurable_snd).div
      (measurable_symmLimitMin measurable_fst measurable_snd)))

private lemma gaussian_ratio_gt_one_2d_integrable {z : ℝ} (_hz : 1 < z) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 (p.1 + 2 * p.2) * gaussianPDFReal 0 1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ (z - 1) * p.1 / 4} := by
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 (p.1 + 2 * p.2) * gaussianPDFReal 0 1 p.2) :=
    (gaussian01_pdf_continuous.comp (continuous_fst.add (continuous_const.mul continuous_snd))).mul
      (gaussian01_pdf_continuous.comp continuous_snd)
  have h2d : IntegrableOn
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 (p.1 + 2 * p.2) * gaussianPDFReal 0 1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    have hbound2 : IntegrableOn (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (integrable_gaussianPDFReal 0 1).integrableOn.mul_prod
        (integrable_gaussianPDFReal 0 1).integrableOn
    refine Integrable.mono' hbound2 hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _))]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg _ _ _)
    have hp1 : (0 : ℝ) < p.1 := hp.1
    have hp2 : (0 : ℝ) < p.2 := hp.2
    exact gaussian01_pdf_antitoneOn_Ici hp1.le
      (show p.1 + 2 * p.2 ∈ Set.Ici (0 : ℝ) by change (0 : ℝ) ≤ p.1 + 2 * p.2; linarith)
      (by linarith)
  exact h2d.mono_set fun p hp ↦ ⟨hp.1, hp.2.1⟩

private lemma gaussian_symm_ratio_gt_one_slice {z v : ℝ} (hz : 1 < z) (hv : 0 < v) :
    (gaussianReal 0 1).real
        {x : ℝ | 0 < symmLimitMin x v ∧ symmLimitMax x v / symmLimitMin x v ≤ z} *
        gaussianPDFReal 0 1 v =
      2 * ∫ w in Set.Ioi (4 * v / (z - 1)),
        gaussianPDFReal 0 1 (w + 2 * v) * gaussianPDFReal 0 1 v := by
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  let a : ℝ := 2 * v + 4 * v / (z - 1)
  have ha_pos : 0 < a := by positivity
  have hset : {x : ℝ | 0 < symmLimitMin x v ∧ symmLimitMax x v / symmLimitMin x v ≤ z} =
      Set.Iic (-a) ∪ Set.Ici a := by
    ext x
    change 0 < symmLimitMin x v ∧ symmLimitMax x v / symmLimitMin x v ≤ z ↔ _
    rw [gaussian_symm_pos_and_ratio_gt_one_iff
      (by simpa [abs_of_pos hv] using hv) hz, abs_of_pos hv]
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    have hcond : (2 * v < |x| ∧ v ≤ (z - 1) * (|x| - 2 * v) / 4) ↔ a ≤ |x| := by
      constructor
      · rintro ⟨_, hle⟩
        have h1 : 4 * v ≤ (z - 1) * (|x| - 2 * v) := by linarith
        have h2 : 4 * v / (z - 1) ≤ |x| - 2 * v := (div_le_iff₀' hz1).mpr h1
        dsimp [a]; linarith
      · intro hle
        have ha_gt : 2 * v < a := by
          dsimp [a]; linarith [div_pos (by linarith : 0 < 4 * v) hz1]
        have h1 : 4 * v / (z - 1) ≤ |x| - 2 * v := by dsimp [a] at hle; linarith
        have h2 : 4 * v ≤ (z - 1) * (|x| - 2 * v) := (div_le_iff₀' hz1).mp h1
        exact ⟨lt_of_lt_of_le ha_gt hle, by linarith⟩
    rw [hcond, le_abs, or_comm, le_neg]
  have hdisj : Disjoint (Set.Iic (-a)) (Set.Ici a) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have hx1 : x ≤ -a := h1
      have hx2 : a ≤ x := h2
      linarith
  have hmeas_g : (gaussianReal 0 1).real (Set.Iic (-a) ∪ Set.Ici a) =
      2 * cdf (gaussianReal 0 1) (-a) := by
    rw [measureReal_union hdisj measurableSet_Ici]
    have h1 : (gaussianReal 0 1).real (Set.Iic (-a)) = cdf (gaussianReal 0 1) (-a) :=
      (cdf_eq_real (gaussianReal 0 1) (-a)).symm
    have h2 : (gaussianReal 0 1).real (Set.Ici a) = cdf (gaussianReal 0 1) (-a) := by
      have hae : (Set.Ici a : Set ℝ) =ᵐ[gaussianReal 0 1] Set.Ioi a := by
        rw [Filter.eventuallyEqSet_iff, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton a)
        simp only [Set.mem_Ici, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
        by_contra hne
        exact hx ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hne), fun h ↦ h.le⟩
      rw [measureReal_congr hae]
      simpa using measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero a
    rw [h1, h2]; ring
  have hshift : ∫ w in Set.Ioi (4 * v / (z - 1)), gaussianPDFReal 0 1 (w + 2 * v) =
      cdf (gaussianReal 0 1) (-a) := by
    have hpre : (fun x : ℝ ↦ x + 2 * v) ⁻¹' Set.Ioi a = Set.Ioi (4 * v / (z - 1)) := by
      ext w; simp only [Set.mem_preimage, Set.mem_Ioi, a]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hmp := (measurePreserving_add_right (volume : Measure ℝ)
      (2 * v)).setIntegral_preimage_emb
      (Homeomorph.addRight (2 * v)).measurableEmbedding
      (gaussianPDFReal 0 1) (Set.Ioi a)
    change ∫ x in (fun x : ℝ ↦ x + 2 * v) ⁻¹' Set.Ioi a, gaussianPDFReal 0 1 (x + 2 * v) =
      ∫ y in Set.Ioi a, gaussianPDFReal 0 1 y at hmp
    rw [hpre] at hmp
    rw [hmp]
    simpa using integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero a
  rw [hset, hmeas_g, ← hshift, integral_mul_const]
  ring

/-- **Example 3e'' (`sec:Examples`, eq. 275 repaired for `z > 1`)**: Exact distribution of
`V / W` on `{W > 0}` for independent Standard Normal entries when `1 < z`, both unnormalized and
conditioned on `W > 0`. -/
theorem ex3_gaussian_symm_ratio_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    {z : ℝ} (hz : 1 < z) :
    let c0 : ℝ := (Real.pi + Real.arctan (24 / 7)) / (2 * Real.pi)
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} =
      4 * ∫ w in Set.Ioi (0 : ℝ), ∫ v in (0 : ℝ)..((z - 1) * w / 4),
        gaussianPDFReal 0 1 (w + 2 * v) * gaussianPDFReal 0 1 v ∧
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      (4 / (1 - c0)) * ∫ w in Set.Ioi (0 : ℝ), ∫ v in (0 : ℝ)..((z - 1) * w / 4),
        gaussianPDFReal 0 1 (w + 2 * v) * gaussianPDFReal 0 1 v := by
  dsimp only
  have hE : {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} =
      {ω | (X ω, Y ω) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
        symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} := rfl
  have heven : ∀ v : ℝ,
      (gaussianReal 0 1).real {x | (x, -v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
        symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} =
      (gaussianReal 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
        symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} := fun v ↦ by
    simp [symmLimitMin_apply, symmLimitMax_apply]
  have hdis : P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} =
      4 * ∫ w in Set.Ioi (0 : ℝ), ∫ v in (0 : ℝ)..((z - 1) * w / 4),
        gaussianPDFReal 0 1 (w + 2 * v) * gaussianPDFReal 0 1 v := by
    rw [hE, prob_pair_eq_integral_snd hXY hX hY (measurableSet_gaussian_symm_ratio_le z),
      gaussian01_integral_factor (measurableSet_gaussian_symm_ratio_le z) heven]
    have h2d := gaussian_ratio_gt_one_2d_integrable hz
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ (z - 1) * p.1 / 4}
    have hS_meas : MeasurableSet S :=
      (measurableSet_Ioi.preimage measurable_fst).inter
        ((measurableSet_Ioi.preimage measurable_snd).inter
          (measurableSet_le measurable_snd
            ((measurable_const.mul measurable_fst).div_const 4)))
    let F : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 1 (p.1 + 2 * p.2) * gaussianPDFReal 0 1 p.2
    let K : ℝ × ℝ → ℝ := S.indicator F
    have hK_int : Integrable K (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff hS_meas).mpr h2d
    have hcongr_v : ∀ v ∈ Set.Ioi (0 : ℝ),
        (gaussianReal 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
          symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} * gaussianPDFReal 0 1 v =
        2 * ∫ w : ℝ, K (w, v) := by
      intro v hv
      have hv_pos : 0 < v := hv
      have hz1 : 0 < z - 1 := sub_pos.mpr hz
      have hslice : (gaussianReal 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
          symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} * gaussianPDFReal 0 1 v =
          2 * ∫ w in Set.Ioi (4 * v / (z - 1)), F (w, v) :=
        gaussian_symm_ratio_gt_one_slice hz hv_pos
      have hind_w : (fun w : ℝ ↦ K (w, v)) =
          (Set.Ici (4 * v / (z - 1))).indicator (fun w ↦ F (w, v)) := by
        ext w
        by_cases hw : 4 * v / (z - 1) ≤ w
        · have hw_pos : 0 < w := lt_of_lt_of_le (div_pos (by positivity) hz1) hw
          have hmem : (w, v) ∈ S := ⟨hw_pos, hv_pos, by linarith [(div_le_iff₀' hz1).mp hw]⟩
          simp [K, F, hmem, Set.mem_Ici.mpr hw]
        · have hnmem : (w, v) ∉ S := fun ⟨_, _, hle⟩ ↦
            hw ((div_le_iff₀' hz1).mpr (by linarith))
          simp [K, hnmem, hw]
      rw [hslice, hind_w, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have hsplit_v : ∫ v in Set.Ioi (0 : ℝ), 2 * ∫ w : ℝ, K (w, v) =
        2 * ∫ w in Set.Ioi (0 : ℝ), ∫ v in (0 : ℝ)..((z - 1) * w / 4),
          gaussianPDFReal 0 1 (w + 2 * v) * gaussianPDFReal 0 1 v := by
      rw [integral_const_mul]
      congr 1
      have hpos_v : ∀ v ≤ 0, (∫ w : ℝ, K (w, v)) = 0 := fun v hv ↦ by
        have hzero : (fun w : ℝ ↦ K (w, v)) = 0 := funext fun w ↦ by
          have hnmem : (w, v) ∉ S := fun h ↦ not_lt.mpr hv h.2.1
          simp [K, hnmem]
        simp [hzero]
      have hIoi_eq : ∫ v in Set.Ioi (0 : ℝ), ∫ w : ℝ, K (w, v) =
          ∫ v : ℝ, ∫ w : ℝ, K (w, v) := by
        have hsupp : (fun v : ℝ ↦ ∫ w : ℝ, K (w, v)) =
            (Set.Ioi (0 : ℝ)).indicator (fun v : ℝ ↦ ∫ w : ℝ, K (w, v)) := by
          ext v; by_cases hv : 0 < v
          · simp [Set.mem_Ioi.mpr hv]
          · simp [Set.mem_Ioi, hv, hpos_v v (not_lt.mp hv)]
        conv_rhs => rw [hsupp]
        rw [integral_indicator measurableSet_Ioi]
      rw [hIoi_eq, integral_integral_swap (f := fun v w ↦ K (w, v)) hK_int.swap]
      have hpos_w : ∀ w ≤ 0, (∫ v : ℝ, K (w, v)) = 0 := fun w hw ↦ by
        have hzero : (fun v : ℝ ↦ K (w, v)) = 0 := funext fun v ↦ by
          have hnmem : (w, v) ∉ S := fun h ↦ not_lt.mpr hw h.1
          simp [K, hnmem]
        simp [hzero]
      have hIoi_w : ∫ w : ℝ, ∫ v : ℝ, K (w, v) =
          ∫ w in Set.Ioi (0 : ℝ), ∫ v : ℝ, K (w, v) := by
        have hsupp : (fun w : ℝ ↦ ∫ v : ℝ, K (w, v)) =
            (Set.Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ ∫ v : ℝ, K (w, v)) := by
          ext w; by_cases hw : 0 < w
          · simp [Set.mem_Ioi.mpr hw]
          · simp [Set.mem_Ioi, hw, hpos_w w (not_lt.mp hw)]
        conv_lhs => rw [hsupp]
        rw [integral_indicator measurableSet_Ioi]
      rw [hIoi_w]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw_pos : 0 < w := hw
      have hind_v : (fun v : ℝ ↦ K (w, v)) =
          (Set.Ioc (0 : ℝ) ((z - 1) * w / 4)).indicator (fun v ↦ F (w, v)) := by
        ext v
        by_cases hv : v ∈ Set.Ioc (0 : ℝ) ((z - 1) * w / 4)
        · have hmem : (w, v) ∈ S := ⟨hw_pos, hv.1, hv.2⟩
          simp [K, hmem, hv]
        · have hnmem : (w, v) ∉ S := fun h ↦ hv ⟨h.2.1, h.2.2⟩
          simp [K, hnmem, hv]
      rw [hind_v, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_v, hsplit_v]
    ring
  refine ⟨hdis, ?_⟩
  rw [hdis, gaussian_prob_W_pos_eq_one_sub hXY hX hY, ex3_gaussian_symm_c0_closed_form hXY hX hY,
    mul_div_right_comm]

/-- **Example 3f (`sec:Examples`, item 3 with `thm:Jue04May1451`)**: Every nonzero point `x ≠ 0`
is a non-atom of `W = symmLimitMin X Y` when `X` and `Y` are independent Standard Normal random
variables. -/
theorem ex3_gaussian_symm_prob_W_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    {x : ℝ} (hx : x ≠ 0) :
    P {ω | symmLimitMin (X ω) (Y ω) = x} = 0 := by
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmeas : MeasurableSet {p : ℝ × ℝ | symmLimitMin p.1 p.2 = x} :=
    (measurableSet_singleton x).preimage (measurable_symmLimitMin measurable_fst measurable_snd)
  rw [hprod.measure_eq (p := fun p ↦ symmLimitMin p.1 p.2 = x) hmeas, Measure.prod_apply_symm hmeas]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards with y
  have hsub : (fun u ↦ (u, y)) ⁻¹' {p : ℝ × ℝ | symmLimitMin p.1 p.2 = x} ⊆
      {2 * |y| + x, -(2 * |y| + x), 2 * |y| - x, -(2 * |y| - x)} := by
    intro u hu
    change symmLimitMin u y = x at hu
    by_cases hroot : affineRootInUnit u (2 * |y|)
    · rw [symmLimitMin_apply, affineIntervalMin_of_root hroot] at hu
      exact absurd hu.symm hx
    · rw [symmLimitMin_apply, affineIntervalMin_of_not_root hroot, affineAbsMin_apply] at hu
      rcases min_cases |u - 2 * abs y| |u + 2 * abs y| with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hu
        rcases abs_eq (by linarith [abs_nonneg (u - 2 * |y|)] : 0 ≤ x) |>.mp hu with h | h
        · simp [show u = 2 * |y| + x by linarith]
        · simp [show u = 2 * |y| - x by linarith]
      · rw [heq] at hu
        rcases abs_eq (by linarith [abs_nonneg (u + 2 * |y|)] : 0 ≤ x) |>.mp hu with h | h
        · simp [show u = -(2 * |y| - x) by linarith]
        · simp [show u = -(2 * |y| + x) by linarith]
  have hfin : ({2 * |y| + x, -(2 * |y| + x), 2 * |y| - x, -(2 * |y| - x)} : Set ℝ).Finite := by
    simp
  exact measure_mono_null hsub (hfin.measure_zero _)

/-- **Example 3g (`sec:Examples`, item 3 with `thm:Jue04May1451`)**: Asymptotic joint CDF
convergence of `(σ_min(T_n^{(3)}), σ_max(T_n^{(3)}))` for independent Standard Normal entries at
any `(x, y)` with `x ≠ 0`. -/
theorem ex3_gaussian_symm_tendsto_jointCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hmX : Measurable X) (hmY : Measurable Y) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Tendsto
      (fun n ↦ P.real {ω |
        minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ x ∧
        maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ y})
      atTop
      (nhds (P.real {ω | symmLimitMax (X ω) (Y ω) ≤ y} -
        P.real {ω | x < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧ symmLimitMax (X ω) (Y ω) ≤ y ∧
          Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} -
        P.real {ω | x < affineAbsMin (X ω) (2 * |Y ω|) ∧
          affineAbsMin (X ω) (2 * |Y ω|) ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ y ∧
          ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)})) :=
  tendsto_jointCDF_symmTridiagToeplitz P hmX hmY
    (ex3_gaussian_symm_prob_W_eq_zero_of_ne hXY hX hY hx)

/-- **Example 3h (`sec:Examples`, item 3)**: For every finite `n ≥ 1`, a symmetric tridiagonal
Toeplitz matrix with independent Standard Normal entries is almost surely invertible
(`P(σ_min(T_n^{(3)}) = 0) = 0`). -/
theorem ex3_gaussian_symm_finite_n_singular_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0} = 0 := by
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine prob_symmTridiagToeplitz_singular_eq_zero_of_indepFun hXY hX.aemeasurable
    hY.aemeasurable (fun r ↦ ?_) hn
  have hpre : {ω | X ω = r} = X ⁻¹' {r} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable (MeasurableSet.singleton r),
    hX.map_eq]
  exact measure_singleton r

/-- **Example 3i (`sec:Examples`, lines 94 & 266)**: Because exact finite-`n` singularity has
probability `0` for every `n ≥ 1` while `c_0 = P(W = 0) > 7 / 10 > 0`,
`P(σ_min(T_n^{(3)}) = 0)` does not converge to `c_0` as `n → ∞`. -/
theorem ex3_gaussian_symm_not_tendsto_prob_min_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    ¬ Tendsto (fun n ↦ P.real {ω |
      minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0})
      atTop (nhds (P.real {ω | symmLimitMin (X ω) (Y ω) = 0})) := by
  intro htend
  have htend0 : Tendsto (fun n ↦ P.real {ω |
      minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0})
      atTop (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨1, fun n hn ↦ (ex3_gaussian_symm_finite_n_singular_zero hXY hX hY hn).symm⟩)
  have hc0_eq : P.real {ω | symmLimitMin (X ω) (Y ω) = 0} = 0 :=
    tendsto_nhds_unique htend htend0
  linarith [(ex3_gaussian_symm_c0_bounds hXY hX hY).1]

/-- Non-vacuity witness on `Ω := ℝ × ℝ`, `P := (gaussianReal 0 1).prod (gaussianReal 0 1)`,
`X := Prod.fst`, `Y := Prod.snd` jointly satisfying all hypotheses of Example 3, non-trivial
singularity probability `7 / 10 < P(W = 0) < 1`, positive `P(W > 0)`, and non-atomicity
`P(W = 1) = 0`. -/
theorem ex3_gaussian_symm_nonvacuity :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      Measurable X ∧
      Measurable Y ∧
      IndepFun X Y P ∧
      HasLaw X (gaussianReal 0 1) P ∧
      HasLaw Y (gaussianReal 0 1) P ∧
      (7 / 10 < P.real {ω | symmLimitMin (X ω) (Y ω) = 0} ∧
        P.real {ω | symmLimitMin (X ω) (Y ω) = 0} < 1) ∧
      0 < P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} ∧
      P {ω | symmLimitMin (X ω) (Y ω) = 1} = 0 := by
  dsimp only
  have hP : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  have hmX : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hmY : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw
  have hXY : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    indepFun_prod measurable_id measurable_id
  exact ⟨hP, hmX, hmY, hXY, hX, hY,
    ex3_gaussian_symm_c0_bounds hXY hX hY,
    (ex3_gaussian_symm_prob_W_pos hXY hX hY).2,
    ex3_gaussian_symm_prob_W_eq_zero_of_ne hXY hX hY one_ne_zero⟩

end

end

end Papers.arxiv_2305_11971
