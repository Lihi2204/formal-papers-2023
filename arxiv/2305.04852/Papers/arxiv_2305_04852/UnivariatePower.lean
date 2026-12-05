module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.PowerBase

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Tail-to-Expectation Integration and Univariate Power Bounds for Isotonic Subgroup Selection

This module formalizes the tail-to-expectation integration estimates
`(Eq:Integrate1)–(Eq:Integrate3)`, shared product-measure Chernoff and conditioning helpers, and
the univariate (`d = 1`) high-probability and expected regret upper bounds (Theorem 8) from
Section 3.2 and Appendix A.2 of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».integral_le_of_measureReal_gt_min_one_le`,
  `Papers.«arxiv-2305.04852».setIntegral_logPlus_div_min_le`,
  `Papers.«arxiv-2305.04852».setIntegral_rpow_logPlus_div_min_le`,
  `Papers.«arxiv-2305.04852».setIntegral_rpow_logPlus_div_le`:
  tail-to-expectation integration over `δ ∈ (0, 1)` and concave Jensen integral estimates.
* `Papers.«arxiv-2305.04852».thm_powerBound_1d`:
  univariate (`d = 1`) high-probability and expected regret upper bounds over
  `classMon 1 σ ∩ classMar 1 τ β ν` (Theorem 8).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-- Integrating a high-probability tail bound over `δ ∈ (0, 1)`: if `Z : Ω → [0, 1]` is measurable
on `(Ω, P₀)` and `B : ℝ → ℝ` is measurable and nonnegative on `(0, 1)` with
`P₀.real {ω | min 1 (B δ) < Z ω} ≤ δ` on `(0, 1)`, then
`∫ ω, Z ω ∂P₀ ≤ ∫ δ in Set.Ioo 0 1, min 1 (B δ)`. -/
lemma integral_le_of_measureReal_gt_min_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_Icc : ∀ ω, Z ω ∈ Set.Icc (0 : ℝ) 1) {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_nn : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ B δ)
    (htail : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, P₀.real {ω | min 1 (B δ) < Z ω} ≤ δ) :
    ∫ ω, Z ω ∂P₀ ≤ ∫ δ in Set.Ioo (0 : ℝ) 1, min 1 (B δ) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioo]⟩
  let p : ℝ → ℝ := fun x ↦ P₀.real {ω | x < Z ω}
  have hp_meas : Measurable p :=
    (Antitone.measurable fun _ _ hxy ↦
      measureReal_mono (fun _ hω ↦ lt_of_le_of_lt hxy hω) (measure_ne_top P₀ _))
  have hp_Icc : ∀ x : ℝ, p x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hZ_eq_int : ∫ ω, Z ω ∂P₀ = ∫ x, p x ∂μ₁ := by
    let E : Set (Ω × ℝ) := {q | q.2 < Z q.1}
    have hE_m : MeasurableSet E := measurableSet_lt measurable_snd (hZ_meas.comp measurable_fst)
    let f : Ω × ℝ → ℝ := E.indicator 1
    have hf : Integrable f (P₀.prod μ₁) := Integrable.of_mem_Icc 0 1
      (measurable_const.indicator hE_m).aemeasurable
      (Eventually.of_forall fun q ↦ by by_cases hq : q ∈ E <;> simp [f, hq])
    have hleft : ∀ ω : Ω, ∫ x, f (ω, x) ∂μ₁ = Z ω := fun ω ↦ by
      have hind : (fun x : ℝ ↦ f (ω, x)) = (Set.Iio (Z ω)).indicator 1 := by
        ext x; by_cases hx : x < Z ω <;> simp [f, E, hx]
      have hinter : Set.Iio (Z ω) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (Z ω) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le (hZ_Icc ω).2⟩⟩
      rw [hind, integral_indicator_one measurableSet_Iio, Measure.real,
        Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (hZ_Icc ω).1]
    have hright : ∀ x : ℝ, ∫ ω, f (ω, x) ∂P₀ = p x := fun x ↦ by
      have hind : (fun ω : Ω ↦ f (ω, x)) = ({ω : Ω | x < Z ω}).indicator 1 := by
        ext ω; by_cases hx : x < Z ω <;> simp [f, E, hx]
      rw [hind, integral_indicator_one (measurableSet_lt measurable_const hZ_meas)]
    simp_rw [← hleft, ← hright]; rw [← integral_prod f hf, integral_prod_symm f hf]
  rw [hZ_eq_int]
  let L : Set (ℝ × ℝ) := {q | q.2 < p q.1}
  let R : Set (ℝ × ℝ) := {q | q.1 ≤ min 1 (B q.2)}
  have hL_m : MeasurableSet L := measurableSet_lt measurable_snd (hp_meas.comp measurable_fst)
  have hR_m : MeasurableSet R :=
    measurableSet_le measurable_fst ((measurable_const.min hB_meas).comp measurable_snd)
  have hLR_ae : ∀ᵐ q ∂(μ₁.prod μ₁), (L.indicator (1 : ℝ × ℝ → ℝ) q) ≤ R.indicator 1 q := by
    have hprod_one : (μ₁.prod μ₁) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = 1 := by
      rw [Measure.prod_prod]; simp [μ₁, Real.volume_Ioo]
    refine (ae_iff.mpr ((prob_compl_eq_zero_iff
      (measurableSet_Ioo.prod measurableSet_Ioo)).mpr hprod_one)).mono fun ⟨x, δ⟩ ⟨_, hδ⟩ ↦ ?_
    by_cases hL : (x, δ) ∈ L
    · have hR : (x, δ) ∈ R := by
        dsimp [L, R] at hL ⊢; by_contra hgt; push Not at hgt
        have hp_le : p x ≤ P₀.real {ω | min 1 (B δ) < Z ω} :=
          measureReal_mono (fun _ hω ↦ hgt.trans hω) (measure_ne_top P₀ _)
        linarith [htail δ hδ]
      rw [Set.indicator_of_mem hL, Set.indicator_of_mem hR]
    · rw [Set.indicator_of_notMem hL]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hintL : Integrable (L.indicator (1 : ℝ × ℝ → ℝ)) (μ₁.prod μ₁) :=
    (integrable_const (1 : ℝ)).indicator hL_m
  have hintR : Integrable (R.indicator (1 : ℝ × ℝ → ℝ)) (μ₁.prod μ₁) :=
    (integrable_const (1 : ℝ)).indicator hR_m
  have hLHS : ∫ q, L.indicator (1 : ℝ × ℝ → ℝ) q ∂(μ₁.prod μ₁) = ∫ x, p x ∂μ₁ := by
    rw [integral_prod _ hintL]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hind : (fun δ : ℝ ↦ L.indicator (1 : ℝ × ℝ → ℝ) (x, δ)) = (Set.Iio (p x)).indicator 1 := by
      ext δ; by_cases h : δ < p x
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    have hinter : Set.Iio (p x) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (p x) := by
      ext δ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le (hp_Icc x).2⟩⟩
    dsimp only; rw [hind, integral_indicator_one measurableSet_Iio, Measure.real,
      Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (hp_Icc x).1]
  have hRHS : ∫ q, R.indicator (1 : ℝ × ℝ → ℝ) q ∂(μ₁.prod μ₁) =
      ∫ δ in Set.Ioo (0 : ℝ) 1, min 1 (B δ) := by
    rw [integral_prod_symm _ hintR]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun δ hδ ↦ ?_)
    have hind : (fun x : ℝ ↦ R.indicator (1 : ℝ × ℝ → ℝ) (x, δ)) =
        (Set.Iic (min 1 (B δ))).indicator 1 := by
      ext x; by_cases h : x ≤ min 1 (B δ)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    have hs1 : Set.Iic (min 1 (B δ)) ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 (min 1 (B δ)) :=
      fun _ hx ↦ ⟨hx.2.1, hx.1⟩
    have hs2 : Set.Ioo (0 : ℝ) (min 1 (B δ)) ⊆ Set.Iic (min 1 (B δ)) ∩ Set.Ioo (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨hx.2.le, hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hvol : (volume : Measure ℝ) (Set.Iic (min 1 (B δ)) ∩ Set.Ioo (0 : ℝ) 1) =
        ENNReal.ofReal (min 1 (B δ)) :=
      le_antisymm ((measure_mono hs1).trans_eq (by rw [Real.volume_Ioc, sub_zero]))
        ((by rw [Real.volume_Ioo, sub_zero] :
          ENNReal.ofReal (min 1 (B δ)) = volume (Set.Ioo 0 (min 1 (B δ)))).trans_le
          (measure_mono hs2))
    dsimp only; rw [hind, integral_indicator_one measurableSet_Iic, Measure.real,
      Measure.restrict_apply measurableSet_Iic, hvol,
      ENNReal.toReal_ofReal (le_min zero_le_one (hB_nn δ hδ))]
  linarith [integral_mono_ae hintL hintR hLR_ae]

private lemma setIntegral_rpow_le_of_setIntegral_le {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_one : ∀ δ, 1 ≤ f δ) (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) {B p : ℝ}
    (hB : ∫ δ in Set.Ioo (0 : ℝ) 1, f δ ≤ B) (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    IntegrableOn (fun δ : ℝ ↦ (f δ) ^ p) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ δ in Set.Ioo (0 : ℝ) 1, (f δ) ^ p ≤ B ^ p := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioo]⟩
  have hgp : Integrable (fun δ : ℝ ↦ (f δ) ^ p) μ₁ := by
    refine hf_int.mono' (hf_meas.pow_const p).aestronglyMeasurable (Eventually.of_forall fun δ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hf_one δ)) p)]
    exact (Real.rpow_le_rpow_of_exponent_le (hf_one δ) hp.2).trans_eq (Real.rpow_one _)
  refine ⟨hgp, ?_⟩
  have hj := (Real.concaveOn_rpow hp.1.le hp.2).le_map_integral
    (continuous_id.rpow_const fun _ ↦ Or.inr hp.1.le).continuousOn isClosed_Ici
    (Eventually.of_forall fun δ ↦ zero_le_one.trans (hf_one δ)) hf_int hgp
  change ∫ δ, (f δ) ^ p ∂μ₁ ≤ B ^ p
  exact hj.trans (Real.rpow_le_rpow (integral_nonneg fun δ ↦ zero_le_one.trans (hf_one δ)) hB
    hp.1.le)

/-- Logarithmic integral bound `(Eq:Integrate1)`: for `1 ≤ M` and `α ∈ (0, 1)`,
`∫ δ in Set.Ioo 0 1, logPlus (M / min α δ) ≤ 3 * logPlus (M / α)`. -/
lemma setIntegral_logPlus_div_min_le {M α : ℝ} (hM : 1 ≤ M) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun δ : ℝ ↦ logPlus (M / min α δ)) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ δ in Set.Ioo (0 : ℝ) 1, logPlus (M / min α δ) ≤ 3 * logPlus (M / α) := by
  let M' : ℝ := max M (Real.exp 1)
  have hM'_ge_e : Real.exp 1 ≤ M' := le_max_right _ _
  have hM'_pos : 0 < M' := (Real.exp_pos 1).trans_le hM'_ge_e
  have hsub1 : IntervalIntegrable (fun δ : ℝ ↦ Real.log (min α δ)) volume 0 α :=
    intervalIntegral.intervalIntegrable_log'.congr fun x hx ↦ by
      rw [Set.uIoc_of_le hα.1.le] at hx; exact congrArg Real.log (min_eq_right hx.2).symm
  have hsub2 : IntervalIntegrable (fun δ : ℝ ↦ Real.log (min α δ)) volume α 1 :=
    (intervalIntegrable_const (c := Real.log α)).congr fun x hx ↦ by
      rw [Set.uIoc_of_le hα.2.le] at hx; exact congrArg Real.log (min_eq_left hx.1.le).symm
  have hmaj_intOn : IntegrableOn (fun δ : ℝ ↦ Real.log M' - Real.log (min α δ))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_const.sub (hsub1.trans hsub2))
  have hmeas_f : Measurable (fun δ : ℝ ↦ logPlus (M / min α δ)) := by
    simp_rw [logPlus_def]
    exact Real.measurable_log.comp
      ((measurable_const.div (measurable_const.min measurable_id)).max measurable_const)
  have hpt_le : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      logPlus (M / min α δ) ≤ Real.log M' - Real.log (min α δ) := fun δ hδ ↦ by
    have hmin_pos : 0 < min α δ := lt_min hα.1 hδ.1
    have hdiv_ge_e : Real.exp 1 ≤ M' / min α δ := hM'_ge_e.trans
      ((div_one M').symm.le.trans
        (div_le_div_of_nonneg_left hM'_pos.le hmin_pos ((min_le_right α δ).trans hδ.2.le)))
    calc logPlus (M / min α δ)
        ≤ logPlus (M' / min α δ) :=
          monotone_logPlus (div_le_div_of_nonneg_right (le_max_left M _) hmin_pos.le)
      _ = Real.log M' - Real.log (min α δ) := by
          rw [logPlus_of_exp_one_le hdiv_ge_e, Real.log_div hM'_pos.ne' hmin_pos.ne']
  have hf_intOn : IntegrableOn (fun δ : ℝ ↦ logPlus (M / min α δ)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine hmaj_intOn.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
    rw [Real.norm_of_nonneg (logPlus_pos _).le]; exact hpt_le δ hδ
  refine ⟨hf_intOn, ?_⟩
  have hint_val : ∫ δ in Set.Ioo (0 : ℝ) 1, (Real.log M' - Real.log (min α δ)) =
      Real.log (M' / α) + α := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const (hsub1.trans hsub2),
      intervalIntegral.integral_const, sub_zero, one_smul,
      ← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
    have hi1 : ∫ x in (0 : ℝ)..α, Real.log (min α x) = α * Real.log α - α := by
      calc ∫ x in (0 : ℝ)..α, Real.log (min α x)
          = ∫ x in (0 : ℝ)..α, Real.log x :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
              rw [Set.uIoc_of_le hα.1.le] at hx; exact congrArg Real.log (min_eq_right hx.2))
        _ = α * Real.log α - α := by simp [integral_log]
    have hi2 : ∫ x in α..1, Real.log (min α x) = (1 - α) * Real.log α := by
      calc ∫ x in α..1, Real.log (min α x)
          = ∫ _x in α..1, Real.log α :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
              rw [Set.uIoc_of_le hα.2.le] at hx; exact congrArg Real.log (min_eq_left hx.1.le))
        _ = (1 - α) * Real.log α := by simp
    rw [hi1, hi2, Real.log_div hM'_pos.ne' hα.1.ne']; ring
  have hM'_le : M' ≤ Real.exp 1 * M :=
    max_le (le_mul_of_one_le_left (zero_le_one.trans hM) (Real.one_le_exp zero_le_one))
      (le_mul_of_one_le_right (Real.exp_nonneg 1) hM)
  have hMa_pos : 0 < M / α := div_pos (zero_lt_one.trans_le hM) hα.1
  have hlog_M' : Real.log (M' / α) ≤ 2 * logPlus (M / α) := by
    calc Real.log (M' / α)
        ≤ Real.log ((Real.exp 1 * M) / α) :=
          Real.log_le_log (div_pos hM'_pos hα.1) (div_le_div_of_nonneg_right hM'_le hα.1.le)
      _ = 1 + Real.log (M / α) := by
          rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' hMa_pos.ne', Real.log_exp]
      _ ≤ 2 * logPlus (M / α) := by
          linarith [one_le_logPlus (M / α), le_logPlus_of_pos hMa_pos]
  calc ∫ δ in Set.Ioo (0 : ℝ) 1, logPlus (M / min α δ)
      ≤ Real.log (M' / α) + α :=
        (setIntegral_mono_on hf_intOn hmaj_intOn measurableSet_Ioo hpt_le).trans_eq hint_val
    _ ≤ 3 * logPlus (M / α) := by linarith [hα.2, one_le_logPlus (M / α)]

/-- Concave Jensen integral bound `(Eq:Integrate2)`: for `1 ≤ M`, `α ∈ (0, 1)`, and `p ∈ (0, 1]`,
`∫ δ in Set.Ioo 0 1, (logPlus (M / min α δ)) ^ p ≤ (3 * logPlus (M / α)) ^ p`. -/
lemma setIntegral_rpow_logPlus_div_min_le {M α p : ℝ} (hM : 1 ≤ M) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    IntegrableOn (fun δ : ℝ ↦ (logPlus (M / min α δ)) ^ p) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ δ in Set.Ioo (0 : ℝ) 1, (logPlus (M / min α δ)) ^ p ≤ (3 * logPlus (M / α)) ^ p := by
  obtain ⟨hf_int, hf_bd⟩ := setIntegral_logPlus_div_min_le hM hα
  refine setIntegral_rpow_le_of_setIntegral_le ?_ (fun _ ↦ one_le_logPlus _) hf_int hf_bd hp
  simp_rw [logPlus_def]
  exact Real.measurable_log.comp
    ((measurable_const.div (measurable_const.min measurable_id)).max measurable_const)

/-- Concave Jensen integral bound `(Eq:Integrate3)`: for every `M : ℝ` and `p ∈ (0, 1]`,
`∫ δ in Set.Ioo 0 1, (logPlus (M / δ)) ^ p ≤ (2 * logPlus M) ^ p`. -/
lemma setIntegral_rpow_logPlus_div_le (M : ℝ) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    IntegrableOn (fun δ : ℝ ↦ (logPlus (M / δ)) ^ p) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫ δ in Set.Ioo (0 : ℝ) 1, (logPlus (M / δ)) ^ p ≤ (2 * logPlus M) ^ p := by
  let M' : ℝ := max M (Real.exp 1)
  have hM'_ge_e : Real.exp 1 ≤ M' := le_max_right _ _
  have hM'_pos : 0 < M' := (Real.exp_pos 1).trans_le hM'_ge_e
  have hmaj_int : IntegrableOn (fun δ : ℝ ↦ Real.log M' - Real.log δ)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')
  have hmeas_f : Measurable (fun δ : ℝ ↦ logPlus (M / δ)) := by
    simp_rw [logPlus_def]
    exact Real.measurable_log.comp ((measurable_const.div measurable_id).max measurable_const)
  have hpt_le : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, logPlus (M / δ) ≤ Real.log M' - Real.log δ :=
    fun δ hδ ↦ by
      have hdiv_ge_e : Real.exp 1 ≤ M' / δ :=
        hM'_ge_e.trans ((div_one M').symm.le.trans
          (div_le_div_of_nonneg_left hM'_pos.le hδ.1 hδ.2.le))
      calc logPlus (M / δ)
          ≤ logPlus (M' / δ) :=
            monotone_logPlus (div_le_div_of_nonneg_right (le_max_left M _) hδ.1.le)
        _ = Real.log M' - Real.log δ := by
            rw [logPlus_of_exp_one_le hdiv_ge_e, Real.log_div hM'_pos.ne' hδ.1.ne']
  have hf_int : IntegrableOn (fun δ : ℝ ↦ logPlus (M / δ)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine hmaj_int.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
    rw [Real.norm_of_nonneg (logPlus_pos _).le]; exact hpt_le δ hδ
  have hf_bd : ∫ δ in Set.Ioo (0 : ℝ) 1, logPlus (M / δ) ≤ 2 * logPlus M := by
    calc ∫ δ in Set.Ioo (0 : ℝ) 1, logPlus (M / δ)
        ≤ ∫ δ in Set.Ioo (0 : ℝ) 1, (Real.log M' - Real.log δ) :=
          setIntegral_mono_on hf_int hmaj_int measurableSet_Ioo hpt_le
      _ = logPlus M + 1 := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_sub intervalIntegrable_const
              intervalIntegral.intervalIntegrable_log',
            intervalIntegral.integral_const, sub_zero, one_smul, integral_log, logPlus_def]
          dsimp [M']; simp [add_comm]
      _ ≤ 2 * logPlus M := by linarith [one_le_logPlus M]
  exact setIntegral_rpow_le_of_setIntegral_le hmeas_f (fun _ ↦ one_le_logPlus _) hf_int hf_bd hp

/-- Multiplicative Chernoff lower-tail bound for empirical counts under `Measure.pi` of
`P.marginal`. -/
lemma pi_marginal_count_lt_half_le_exp {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (s : Finset (Fin n)) {B : Set (Fin d → ℝ)} (hB : MeasurableSet B)
    {p : ℝ} (hpB : p ≤ P.marginal.real B) :
    (Measure.pi fun _ : Fin n ↦ P.marginal).real
      {X : Fin n → (Fin d → ℝ) |
        (∑ i ∈ s, B.indicator (1 : (Fin d → ℝ) → ℝ) (X i)) < (s.card : ℝ) * p / 2} ≤
      Real.exp (-(s.card : ℝ) * p / 8) := by
  let _ := (isJointProbLaw_def P).mp hP |>.1
  let μX : Measure (Fin n → (Fin d → ℝ)) := Measure.pi fun _ : Fin n ↦ P.marginal
  let Z : Fin n → (Fin n → (Fin d → ℝ)) → ℝ := fun i X ↦ B.indicator 1 (X i)
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦
    (measurable_const.indicator hB).comp (measurable_pi_apply i)
  have hZ_indep : iIndepFun Z μX := iIndepFun_pi fun _ ↦
    (measurable_const.indicator hB).aemeasurable
  have hZ_01 : ∀ i ∈ s, ∀ᵐ X ∂μX, Z i X ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    Eventually.of_forall fun X ↦ by by_cases hx : X i ∈ B <;> simp [Z, hx]
  have hZ_mean : ∀ i : Fin n, μX[Z i] = P.marginal.real B := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P.marginal) i
    have hind : Z i = (Function.eval i ⁻¹' B).indicator 1 := by
      ext X; by_cases hx : X i ∈ B <;> simp [Z, hx]
    rw [hind, integral_indicator_one (hB.preimage (measurable_pi_apply i)),
      Measure.real, hmp.measure_preimage hB.nullMeasurableSet, ← Measure.real]
  have hsum_mean : ∑ i ∈ s, μX[Z i] = (s.card : ℝ) * P.marginal.real B := by simp [hZ_mean]
  have hmul : (s.card : ℝ) * p ≤ (s.card : ℝ) * P.marginal.real B :=
    mul_le_mul_of_nonneg_left hpB (Nat.cast_nonneg _)
  have hsub : {X : Fin n → (Fin d → ℝ) |
        (∑ i ∈ s, B.indicator (1 : (Fin d → ℝ) → ℝ) (X i)) < (s.card : ℝ) * p / 2} ⊆
      {X : Fin n → (Fin d → ℝ) | ∑ i ∈ s, Z i X ≤ (1 - 1 / 2) * ∑ i ∈ s, μX[Z i]} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX ⊢; rw [hsum_mean]; linarith
  calc μX.real {X | (∑ i ∈ s, B.indicator (1 : (Fin d → ℝ) → ℝ) (X i)) < (s.card : ℝ) * p / 2}
      ≤ Real.exp (-(∑ i ∈ s, μX[Z i]) * (1 / 2 : ℝ) ^ 2 / 2) :=
        (measureReal_mono hsub (measure_ne_top μX _)).trans
          (hZ_indep.measureReal_sum_le_one_sub_mul_le_exp
            (fun i _ ↦ (hZ_meas i).aemeasurable) hZ_01 (by norm_num))
    _ ≤ Real.exp (-(s.card : ℝ) * p / 8) := by
        rw [hsum_mean]; exact Real.exp_le_exp.mpr (by linarith)

/-- Integrating a two-term `logPlus`-power high-probability tail bound over `δ ∈ (0, 1)`. -/
lemma integral_le_min_one_of_tail_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z P₀)
    (hZ_Icc : ∀ ω, Z ω ∈ Set.Icc (0 : ℝ) 1)
    {C₀ C A₁ A₂ M₁ M₂ α p₁ p₂ : ℝ} (hC₀ : 0 ≤ C₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hM₁ : 1 ≤ M₁) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Set.Ioc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hC₁ : C₀ * 3 ^ p₁ ≤ C) (hC₂ : C₀ * 2 ^ p₂ ≤ C)
    (htail : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      P₀.real {ω | min 1 (C₀ * ((A₁ * logPlus (M₁ / min α δ)) ^ p₁ +
        A₂ * (logPlus (M₂ / δ)) ^ p₂)) < Z ω} ≤ δ) :
    ∫ ω, Z ω ∂P₀ ≤ min 1 (C * ((A₁ * logPlus (M₁ / α)) ^ p₁ + A₂ * (logPlus M₂) ^ p₂)) := by
  refine le_min ((integral_mono hZ_int (integrable_const (1 : ℝ)) fun ω ↦ (hZ_Icc ω).2).trans_eq
    (by simp)) ?_
  let B : ℝ → ℝ := fun δ ↦
    C₀ * ((A₁ * logPlus (M₁ / min α δ)) ^ p₁ + A₂ * (logPlus (M₂ / δ)) ^ p₂)
  have hB_meas : Measurable B := by
    dsimp only [B]; simp_rw [logPlus_def]
    have hm1 : Measurable fun δ : ℝ ↦ Real.log (max (M₁ / min α δ) (Real.exp 1)) :=
      Real.measurable_log.comp
        ((measurable_const.div (measurable_const.min measurable_id)).max measurable_const)
    have hm2 : Measurable fun δ : ℝ ↦ Real.log (max (M₂ / δ) (Real.exp 1)) :=
      Real.measurable_log.comp ((measurable_const.div measurable_id).max measurable_const)
    exact measurable_const.mul
      (((measurable_const.mul hm1).pow_const p₁).add (measurable_const.mul (hm2.pow_const p₂)))
  have hB_nn : ∀ δ : ℝ, 0 ≤ B δ := fun δ ↦
    mul_nonneg hC₀ (add_nonneg (Real.rpow_nonneg (mul_nonneg hA₁ (logPlus_pos _).le) _)
      (mul_nonneg hA₂ (Real.rpow_nonneg (logPlus_pos _).le _)))
  obtain ⟨hint1, hbd1⟩ := setIntegral_rpow_logPlus_div_min_le hM₁ hα hp₁
  obtain ⟨hint2, hbd2⟩ := setIntegral_rpow_logPlus_div_le M₂ hp₂
  have hB_eq : B = fun δ : ℝ ↦
      C₀ * (A₁ ^ p₁ * (logPlus (M₁ / min α δ)) ^ p₁ + A₂ * (logPlus (M₂ / δ)) ^ p₂) := by
    ext δ; dsimp only [B]; rw [Real.mul_rpow hA₁ (logPlus_pos _).le]
  have hB_int : IntegrableOn B (Set.Ioo (0 : ℝ) 1) volume := by
    rw [hB_eq]; exact ((hint1.const_mul (A₁ ^ p₁)).add (hint2.const_mul A₂)).const_mul C₀
  have hmin_int : IntegrableOn (fun δ : ℝ ↦ min 1 (B δ)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine hB_int.mono' (measurable_const.min hB_meas).aestronglyMeasurable
      (Eventually.of_forall fun δ ↦ ?_)
    rw [Real.norm_of_nonneg (le_min zero_le_one (hB_nn δ))]; exact min_le_right 1 (B δ)
  refine (integral_le_of_measureReal_gt_min_one_le hZ_meas hZ_Icc hB_meas
    (fun δ _ ↦ hB_nn δ) htail).trans
    ((setIntegral_mono hmin_int hB_int fun _ ↦ min_le_right 1 _).trans ?_)
  rw [hB_eq, integral_const_mul, integral_add (hint1.const_mul (A₁ ^ p₁)) (hint2.const_mul A₂),
    integral_const_mul, integral_const_mul]
  have ht1 : C₀ * (A₁ ^ p₁ * ∫ δ in Set.Ioo (0 : ℝ) 1, (logPlus (M₁ / min α δ)) ^ p₁) ≤
      C * (A₁ * logPlus (M₁ / α)) ^ p₁ := by
    calc C₀ * (A₁ ^ p₁ * ∫ δ in Set.Ioo (0 : ℝ) 1, (logPlus (M₁ / min α δ)) ^ p₁)
        ≤ C₀ * (A₁ ^ p₁ * (3 * logPlus (M₁ / α)) ^ p₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd1 (Real.rpow_nonneg hA₁ _)) hC₀
      _ = (C₀ * 3 ^ p₁) * (A₁ * logPlus (M₁ / α)) ^ p₁ := by
          rw [Real.mul_rpow (by norm_num) (logPlus_pos _).le,
            Real.mul_rpow hA₁ (logPlus_pos _).le]; ring
      _ ≤ C * (A₁ * logPlus (M₁ / α)) ^ p₁ :=
          mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg (mul_nonneg hA₁ (logPlus_pos _).le) _)
  have ht2 : C₀ * (A₂ * ∫ δ in Set.Ioo (0 : ℝ) 1, (logPlus (M₂ / δ)) ^ p₂) ≤
      C * (A₂ * (logPlus M₂) ^ p₂) := by
    calc C₀ * (A₂ * ∫ δ in Set.Ioo (0 : ℝ) 1, (logPlus (M₂ / δ)) ^ p₂)
        ≤ C₀ * (A₂ * (2 * logPlus M₂) ^ p₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd2 hA₂) hC₀
      _ = (C₀ * 2 ^ p₂) * (A₂ * (logPlus M₂) ^ p₂) := by
          rw [Real.mul_rpow zero_le_two (logPlus_pos _).le]; ring
      _ ≤ C * (A₂ * (logPlus M₂) ^ p₂) :=
          mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hA₂ (Real.rpow_nonneg (logPlus_pos _).le _))
  linarith

/-- Fubini conditioning bound splitting `(P.sampleMeasure n).real E` on a good covariate
event `Ω₀`. -/
lemma sampleMeasure_real_le_of_good_covariates {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) {E : Set (Sample d n)} (hE : MeasurableSet E)
    {Ω₀ : Set (Fin n → (Fin d → ℝ))} (hΩ₀ : MeasurableSet Ω₀) {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hbad : (Measure.pi fun _ : Fin n ↦ P.marginal).real Ω₀ᶜ ≤ c₁)
    (hgood : ∀ X ∈ Ω₀, (P.condSampleMeasure X).real E ≤ c₂) :
    (P.sampleMeasure n).real E ≤ c₁ + c₂ := by
  let _ := (isJointProbLaw_def P).mp hP |>.1
  let μX : Measure (Fin n → (Fin d → ℝ)) := Measure.pi fun _ : Fin n ↦ P.marginal
  rw [hP.sampleMeasure_real_apply_eq_integral hE]
  have hmeas : Measurable fun X : Fin n → (Fin d → ℝ) ↦ (P.condSampleMeasure X).real E :=
    ((Measure.measurable_coe hE).comp (hP.measurable_condSampleMeasure n)).ennreal_toReal
  have hint_f : Integrable (fun X : Fin n → (Fin d → ℝ) ↦ (P.condSampleMeasure X).real E) μX :=
    Integrable.of_mem_Icc 0 1 hmeas.aemeasurable (Eventually.of_forall fun X ↦ by
      let _ := hP.isProbabilityMeasure_condSampleMeasure X
      exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ⟩)
  let indC : (Fin n → (Fin d → ℝ)) → ℝ := Ω₀ᶜ.indicator 1
  have hint_ind : Integrable indC μX := (integrable_const (1 : ℝ)).indicator hΩ₀.compl
  have hpt : ∀ X : Fin n → (Fin d → ℝ), (P.condSampleMeasure X).real E ≤ indC X + c₂ := fun X ↦ by
    by_cases hX : X ∈ Ω₀
    · rw [show indC X = 0 from Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hX) _, zero_add]
      exact hgood X hX
    · rw [show indC X = 1 from Set.indicator_of_mem hX _]
      let _ := hP.isProbabilityMeasure_condSampleMeasure X
      linarith [(measureReal_mono (Set.subset_univ E)).trans_eq
        (probReal_univ : (P.condSampleMeasure X).real Set.univ = 1)]
  calc ∫ X, (P.condSampleMeasure X).real E ∂μX
      ≤ ∫ X, (indC X + c₂) ∂μX := integral_mono hint_f (hint_ind.add (integrable_const c₂)) hpt
    _ = μX.real Ω₀ᶜ + c₂ := by
        rw [integral_add hint_ind (integrable_const c₂), integral_indicator_one hΩ₀.compl,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ c₁ + c₂ := by linarith

private lemma iIndepFun_nat_pad_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (K : ℕ) {f : {j : ℕ // j < K} → Ω → ℝ} (hf : iIndepFun f μ) :
    iIndepFun (fun j ω ↦ if hj : j < K then f ⟨j, hj⟩ ω else 0) μ := by
  classical
  let Z : ℕ → Ω → ℝ := fun j ω ↦ if hj : j < K then f ⟨j, hj⟩ ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  by_cases hex : ∃ j ∈ S, ¬(j < K) ∧ (0 : ℝ) ∉ sets j
  · obtain ⟨j₀, hj₀S, hj₀K, h0not⟩ := hex
    have hpre0 : Z j₀ ⁻¹' sets j₀ = ∅ := by ext ω; simp [Z, hj₀K, h0not]
    have hinter0 : (⋂ j ∈ S, Z j ⁻¹' sets j) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have hm := Set.mem_iInter₂.mp hω j₀ hj₀S; rwa [hpre0] at hm
    rw [hinter0, measure_empty, Finset.prod_eq_zero hj₀S (by rw [hpre0, measure_empty])]
  · push Not at hex
    let T : Finset {j : ℕ // j < K} := S.subtype (· < K)
    have hinter_eq : (⋂ j ∈ S, Z j ⁻¹' sets j) = ⋂ q ∈ T, f q ⁻¹' sets q.1 := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_subtype, T]
      refine ⟨fun h q hq ↦ by simpa [Z, q.2] using h q.1 hq, fun h j hj ↦ ?_⟩
      by_cases hjK : j < K
      · simpa [Z, hjK] using h ⟨j, hjK⟩ hj
      · simp [Z, hjK, hex j hj (Nat.le_of_not_lt hjK)]
    rw [hinter_eq, hf.measure_inter_preimage_eq_mul T (sets := fun q ↦ sets q.1)
      (fun q hq ↦ hs q.1 (Finset.mem_subtype.mp hq))]
    have hsub_prod : (∏ q ∈ T, μ (f q ⁻¹' sets q.1)) =
        ∏ j ∈ S.filter (· < K), μ (Z j ⁻¹' sets j) :=
      Finset.prod_bij (fun q _ ↦ q.1)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hq, q.2⟩)
        (fun _ _ _ _ hab ↦ Subtype.ext hab)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1, rfl⟩) fun q _ ↦ by
        have hZ : Z q.1 = f q := by ext ω; simp [Z, q.2]
        rw [hZ]
    have hrest : ∏ j ∈ S.filter (fun j ↦ ¬(j < K)), μ (Z j ⁻¹' sets j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Finset.mem_filter] at hj
        have huniv : Z j ⁻¹' sets j = Set.univ := by
          ext ω; simp [Z, hj.2, hex j hj.1 (Nat.le_of_not_lt hj.2)]
        rw [huniv, measure_univ]
    have hsplit := Finset.prod_filter_mul_prod_filter_not S (· < K) (fun j ↦ μ (Z j ⁻¹' sets j))
    rw [hsub_prod]; rw [hrest, mul_one] at hsplit; simpa only [Z] using hsplit

private lemma toFinset_take_sort_eq_of_sep {α : Type*} [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    {S B : Finset α} (hBS : B ⊆ S) (hsep : ∀ a ∈ B, ∀ b ∈ S, b ∉ B → r a b) :
    ((S.sort r).take B.card).toFinset = B := by
  let L := S.sort r
  have hlen : B.card ≤ L.length := by rw [Finset.length_sort]; exact Finset.card_le_card hBS
  have hnodup : L.Nodup := Finset.sort_nodup S r
  have hcard : ((L.take B.card).toFinset).card = B.card := by
    rw [List.toFinset_card_of_nodup hnodup.take, List.length_take_of_le hlen]
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) hcard.symm.le
  rw [List.mem_toFinset] at hx
  have hxS : x ∈ S := (Finset.mem_sort r).mp (List.mem_of_mem_take hx)
  by_contra hxB
  obtain ⟨idx, hidx_take, hget_x⟩ := List.getElem_of_mem hx
  have hidx_B : idx < B.card := by rwa [List.length_take_of_le hlen] at hidx_take
  have hidx_L : idx < L.length := lt_of_lt_of_le hidx_B hlen
  have hLx : L[idx]'hidx_L = x := by simpa [List.getElem_take] using hget_x
  have hB_pre : B ⊆ (L.take idx).toFinset := fun a ha ↦ by
    obtain ⟨j, hjL, hLa⟩ := List.getElem_of_mem ((Finset.mem_sort r).mpr (hBS ha))
    have hj_lt : j < idx := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
      · exact hxB (hLx ▸ hLa ▸ ha)
      · have hxa : r x a := hLx ▸ hLa ▸
          List.pairwise_iff_getElem.mp (Finset.pairwise_sort S r) idx j hidx_L hjL hlt
        exact hxB (Std.Antisymm.antisymm a x (hsep a ha x hxS hxB) hxa ▸ ha)
    rw [List.mem_toFinset, List.mem_take_iff_getElem]; exact ⟨j, by omega, hLa⟩
  have hpre_card : ((L.take idx).toFinset).card ≤ idx := by
    rw [List.toFinset_card_of_nodup hnodup.take]; exact List.length_take_le idx L
  exact Nat.not_lt.mpr ((Finset.card_le_card hB_pre).trans hpre_card) hidx_B

/-! ### Section 2: Univariate Power and Regret Upper Bounds (Theorem 8) -/

/-- On `Fin 1 → ℝ`, the sup norm `‖v‖` equals `|v 0|`. -/
lemma norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i : Fin 1 ↦ by
      rw [Subsingleton.elim i 0, Real.norm_eq_abs])
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0)

private lemma exists_quantile_threshold_dim_one {μ : Measure (Fin 1 → ℝ)}
    [IsProbabilityMeasure μ] {S : Set (Fin 1 → ℝ)} (hS : MeasurableSet S)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξS : ξ < μ.real S) :
    ∃ x₀ : ℝ, ξ ≤ μ.real (S ∩ {x : Fin 1 → ℝ | x 0 ≤ x₀}) ∧
      μ.real (S ∩ {x : Fin 1 → ℝ | x 0 < x₀}) ≤ ξ := by
  let slice (t : ℝ) : Set (Fin 1 → ℝ) := S ∩ {x : Fin 1 → ℝ | x 0 ≤ t}
  have hslice_m : ∀ t : ℝ, MeasurableSet (slice t) := fun _ ↦
    hS.inter (measurableSet_le (measurable_pi_apply 0) measurable_const)
  have hslice_mono : Monotone slice := fun _ _ hab _ hx ↦ ⟨hx.1, hx.2.trans hab⟩
  let A_set : Set ℝ := {t : ℝ | ξ ≤ μ.real (slice t)}
  have hA_ne : A_set.Nonempty := by
    have hunion : (⋃ k : ℕ, slice (k : ℝ)) = S := by
      ext x; simp only [Set.mem_iUnion, slice, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨⌈x 0⌉₊, hx, Nat.le_ceil (x 0)⟩⟩
    have ht : Tendsto (fun k : ℕ ↦ μ.real (slice (k : ℝ))) atTop (𝓝 (μ.real S)) := by
      simp only [Measure.real]
      refine (ENNReal.continuousAt_toReal (measure_ne_top μ S)).tendsto.comp ?_
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun _ _ h ↦ hslice_mono (by exact_mod_cast h)
    obtain ⟨k, hk⟩ := (ht.eventually (Ioi_mem_nhds hξS)).exists; exact ⟨(k : ℝ), le_of_lt hk⟩
  have hA_bdd : BddBelow A_set := by
    have hinter : (⋂ k : ℕ, slice (-(k : ℝ))) = ∅ := by
      ext x; simp only [Set.mem_iInter, slice, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨k, hk⟩ := exists_nat_gt (-x 0); exact ⟨k, fun ⟨_, hle⟩ ↦ by linarith⟩
    have ht : Tendsto (fun k : ℕ ↦ μ.real (slice (-(k : ℝ)))) atTop (𝓝 0) := by
      rw [← measureReal_empty (μ := μ)]; simp only [Measure.real]
      refine (ENNReal.continuousAt_toReal (measure_ne_top μ ∅)).tendsto.comp ?_
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ (hslice_m _).nullMeasurableSet)
        (fun _ _ h ↦ hslice_mono (neg_le_neg (by exact_mod_cast h))) ⟨0, measure_ne_top μ _⟩
    obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hξ0)).exists
    refine ⟨-(k : ℝ), fun t ht_mem ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hlt_ξ : μ.real (slice (-(k : ℝ))) < ξ := hk
    linarith [show ξ ≤ μ.real (slice t) from ht_mem,
      measureReal_mono (hslice_mono hlt.le) (measure_ne_top μ _)]
  let x₀ : ℝ := sInf A_set
  refine ⟨x₀, ?_, ?_⟩
  · have hinter : (⋂ k : ℕ, slice (x₀ + 1 / ((k : ℝ) + 1))) = slice x₀ := by
      ext x; simp only [Set.mem_iInter, slice, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, fun ⟨hxS, hle⟩ k ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; exact (h k).2.trans (by linarith)
      · have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨hxS, by linarith⟩
    have ht : Tendsto (fun k : ℕ ↦ μ.real (slice (x₀ + 1 / ((k : ℝ) + 1)))) atTop
        (𝓝 (μ.real (slice x₀))) := by
      simp only [Measure.real]
      refine (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ?_
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ (hslice_m _).nullMeasurableSet)
        (fun _ _ hab ↦ hslice_mono (add_le_add_right
          (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hab) 1))
          x₀)) ⟨0, measure_ne_top μ _⟩
    refine ge_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨t, htA, htx⟩ := exists_lt_of_csInf_lt hA_ne
      (lt_add_of_pos_right x₀ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact htA.trans (measureReal_mono (hslice_mono htx.le) (measure_ne_top μ _))
  · have hunion : (⋃ k : ℕ, slice (x₀ - 1 / ((k : ℝ) + 1))) =
        S ∩ {x : Fin 1 → ℝ | x 0 < x₀} := by
      ext x; simp only [Set.mem_iUnion, slice, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hxS, hle⟩ ↦ ?_, fun ⟨hxS, hlt⟩ ↦ ?_⟩
      · have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨hxS, by linarith⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨k, hxS, by linarith⟩
    have ht : Tendsto (fun k : ℕ ↦ μ.real (slice (x₀ - 1 / ((k : ℝ) + 1)))) atTop
        (𝓝 (μ.real (S ∩ {x : Fin 1 → ℝ | x 0 < x₀}))) := by
      simp only [Measure.real]
      refine (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ?_
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun _ _ hab ↦ hslice_mono (sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hab) 1)) x₀)
    refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
    by_contra hgt; push Not at hgt
    exact (csInf_le hA_bdd hgt.le).not_gt (sub_lt_self x₀ (by positivity))

private lemma lil_sum_sq_le_of_count_ge {α δ : ℝ} {n N : ℕ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    (issLILBoundary α N + issLILBoundary (δ / 2) N) ^ 2 ≤
      (240.5 : ℝ) * (N : ℝ) * logPlus (logPlus (n : ℝ) / min α δ) := by
  have hα0 : 0 < α := hα.1
  have hδ0 : 0 < δ := hδ.1
  let L : ℝ := logPlus (logPlus (n : ℝ) / min α δ)
  have hL1 : 1 ≤ L := one_le_logPlus _
  have hmin_pos : 0 < min α δ := lt_min hα0 hδ0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN_pos (by exact_mod_cast hNn)
  have hrad_nn : ∀ η : ℝ, 0 < issLILBoundary η N →
      0 ≤ (N : ℝ) * (Real.log (Real.log (2 * (N : ℝ))) + (0.72 : ℝ) * Real.log ((5.2 : ℝ) / η)) :=
    fun η hp ↦ by
      by_contra hneg; push Not at hneg
      rw [issLILBoundary_def, Real.sqrt_eq_zero_of_nonpos hneg.le, mul_zero] at hp
      exact lt_irrefl 0 hp
  have ha_sq : issLILBoundary α N ^ 2 = (2.89 : ℝ) * (N : ℝ) *
      (Real.log (Real.log (2 * (N : ℝ))) + (0.72 : ℝ) * Real.log ((5.2 : ℝ) / α)) := by
    rw [issLILBoundary_def, mul_pow, Real.sq_sqrt (hrad_nn α (issLILBoundary_pos hα0 hα.2.le hN1))]
    ring
  have hb_sq : issLILBoundary (δ / 2) N ^ 2 = (2.89 : ℝ) * (N : ℝ) *
      (Real.log (Real.log (2 * (N : ℝ))) + (0.72 : ℝ) * Real.log ((10.4 : ℝ) / δ)) := by
    rw [issLILBoundary_def, mul_pow,
      Real.sq_sqrt (hrad_nn _ (issLILBoundary_pos (by linarith) (by linarith [hδ.2]) hN1)),
      show (5.2 : ℝ) / (δ / 2) = (10.4 : ℝ) / δ by ring]
    ring
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) :=
    Real.log_pos (by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1])
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * logPlus (n : ℝ) := by
    rw [Real.log_mul two_pos.ne' hN_pos.ne']
    have hlogN : Real.log (N : ℝ) ≤ logPlus (n : ℝ) :=
      (Real.log_le_log hN_pos (by exact_mod_cast hNn)).trans (le_logPlus_of_pos hn_pos)
    linarith [Real.log_le_sub_one_of_pos two_pos, one_le_logPlus (n : ℝ)]
  have hllog_le : Real.log (Real.log (2 * (N : ℝ))) ≤ 2 * L := by
    have hle_div : logPlus (n : ℝ) ≤ logPlus (n : ℝ) / min α δ :=
      (div_one _).symm.le.trans
        (div_le_div_of_nonneg_left (logPlus_pos _).le hmin_pos ((min_le_left α δ).trans hα.2.le))
    have h1 : Real.log (logPlus (n : ℝ)) ≤ L :=
      (Real.log_le_log (logPlus_pos _) hle_div).trans
        (le_logPlus_of_pos (div_pos (logPlus_pos _) hmin_pos))
    calc Real.log (Real.log (2 * (N : ℝ)))
        ≤ Real.log 2 + Real.log (logPlus (n : ℝ)) :=
          (Real.log_le_log hlog2N_pos hlog2N_le).trans_eq
            (Real.log_mul two_pos.ne' (logPlus_pos _).ne')
      _ ≤ 2 * L := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hlog_c : ∀ {c η : ℝ}, 1 ≤ c → 0 < η → min α δ ≤ η → Real.log (c / η) ≤ c * L :=
    fun {c η} hc1 hη0 hmin_le ↦ by
      have hc0 : 0 < c := zero_lt_one.trans_le hc1
      have hle : c / η ≤ c * (logPlus (n : ℝ) / min α δ) := by
        rw [mul_div_assoc']
        exact div_le_div₀ (mul_nonneg hc0.le (logPlus_pos _).le)
          (le_mul_of_one_le_right hc0.le (one_le_logPlus _)) hmin_pos hmin_le
      calc Real.log (c / η)
          ≤ Real.log c + Real.log (logPlus (n : ℝ) / min α δ) :=
            (Real.log_le_log (div_pos hc0 hη0) hle).trans_eq
              (Real.log_mul hc0.ne' (div_pos (logPlus_pos _) hmin_pos).ne')
        _ ≤ (c - 1) + L := add_le_add (Real.log_le_sub_one_of_pos hc0)
            (le_logPlus_of_pos (div_pos (logPlus_pos _) hmin_pos))
        _ ≤ c * L := by nlinarith
  have hlog_α := hlog_c (c := 5.2) (by norm_num) hα0 (min_le_left α δ)
  have hlog_δ := hlog_c (c := 10.4) (by norm_num) hδ0 (min_le_right α δ)
  calc (issLILBoundary α N + issLILBoundary (δ / 2) N) ^ 2
      ≤ 2 * (issLILBoundary α N ^ 2 + issLILBoundary (δ / 2) N ^ 2) := by
        nlinarith [sq_nonneg (issLILBoundary α N - issLILBoundary (δ / 2) N)]
    _ = (5.78 : ℝ) * (N : ℝ) * (2 * Real.log (Real.log (2 * (N : ℝ))) +
          (0.72 : ℝ) * (Real.log ((5.2 : ℝ) / α) + Real.log ((10.4 : ℝ) / δ))) := by
        rw [ha_sq, hb_sq]; ring
    _ ≤ (5.78 : ℝ) * (N : ℝ) *
          (2 * (2 * L) + (0.72 : ℝ) * ((5.2 : ℝ) * L + (10.4 : ℝ) * L)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (240.5 : ℝ) * (N : ℝ) * L := by
        have hNL : 0 ≤ (N : ℝ) * L := mul_nonneg hN_pos.le (zero_le_one.trans hL1)
        nlinarith

private lemma powerBound_1d_tail_962 {σ β ν α δ : ℝ} (τ : ℝ) {n : ℕ}
    (hσ : 0 < σ) (hβ : 0 < β) (hν : 0 < ν) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    {P : CovariateResponseLaw 1} (hP : P ∈ classMon 1 σ ∩ classMar 1 τ β ν) :
    (P.sampleMeasure n).real {𝒟 : Sample 1 n |
      min 1 ((962 : ℝ) *
        ((σ ^ 2 / ((n : ℝ) * ν ^ 2) * logPlus (logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * β + 1)) +
          logPlus (1 / δ) / (n : ℝ))) <
        P.marginal.real (superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟)} ≤
      δ := by
  classical
  obtain ⟨hprob, hmono, hsubG⟩ := mem_classMon_iff.mp hP.1
  obtain ⟨_, hmar⟩ := mem_classMar_iff.mp hP.2
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  let _ := hprob.isProbabilityMeasure_sampleMeasure n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ0 : 0 < δ := hδ.1
  let L : ℝ := logPlus (logPlus (n : ℝ) / min α δ)
  have hL_pos : 0 < L := logPlus_pos _
  let p_exp : ℝ := 1 / (2 * β + 1)
  let E_term : ℝ := (σ ^ 2 / ((n : ℝ) * ν ^ 2) * L) ^ p_exp + logPlus (1 / δ) / (n : ℝ)
  let ξ : ℝ := (481 : ℝ) * E_term
  have h2ξ : 2 * ξ = (962 : ℝ) * E_term := by dsimp [ξ]; ring
  rw [← h2ξ]
  have hξ_pos : 0 < ξ := by
    have hE_pos : 0 < E_term := add_pos
      (Real.rpow_pos_of_pos (by positivity) _) (div_pos (logPlus_pos _) hn_pos)
    positivity
  let Z_reg : Sample 1 n → ℝ := fun 𝒟 ↦
    P.marginal.real (superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟)
  have hZ_meas : Measurable Z_reg :=
    (measurable_regret_of_isBorelSelectionRule (isBorelSelectionRule_issSelectionSet σ τ α le_rfl)
      hprob (measurableSet_superLevelSet_regFun P τ)).1
  by_cases htrivial : 1 ≤ 2 * ξ ∨ P.marginal.real (superLevelSet τ P.regFun) ≤ 2 * ξ
  · have hemp : {𝒟 : Sample 1 n | min 1 (2 * ξ) < Z_reg 𝒟} = ∅ := by
      ext 𝒟; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rcases htrivial with h1 | hsup
      · rw [min_eq_left h1]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      · exact (measureReal_mono Set.sdiff_subset (measure_ne_top P.marginal _)).trans
          (le_min ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) hsup)
    rw [hemp, measureReal_empty]; exact hδ0.le
  · push Not at htrivial; obtain ⟨h2ξ_lt1, hsup_gt⟩ := htrivial
    let S_hi : Set (Fin 1 → ℝ) := superLevelSet (τ + ν * ξ ^ β) P.regFun
    have hShi_meas : MeasurableSet S_hi := measurableSet_superLevelSet_regFun P _
    have hdiff_le : P.marginal.real (superLevelSet τ P.regFun \ S_hi) ≤ ξ := by
      have hsub : superLevelSet τ P.regFun \ S_hi ⊆ P.regFun ⁻¹' Set.Icc τ (τ + ν * ξ ^ β) :=
        fun _ ⟨hx1, hx2⟩ ↦ ⟨mem_superLevelSet_iff.mp hx1,
          le_of_not_ge fun hge ↦ hx2 (mem_superLevelSet_iff.mpr hge)⟩
      exact (measureReal_mono hsub (measure_ne_top P.marginal _)).trans
        (hmar ξ ⟨hξ_pos, by linarith⟩)
    have hShi_gt : ξ < P.marginal.real S_hi := by
      have hcov : superLevelSet τ P.regFun ⊆ (superLevelSet τ P.regFun \ S_hi) ∪ S_hi :=
        fun x hx ↦ if hxS : x ∈ S_hi then Or.inr hxS else Or.inl ⟨hx, hxS⟩
      linarith [(measureReal_mono hcov (measure_ne_top P.marginal _)).trans
        (measureReal_union_le _ _)]
    obtain ⟨x₀, hx₀_ge, hx₀_lt_le⟩ := exists_quantile_threshold_dim_one hShi_meas hξ_pos hShi_gt
    let I_ξ : Set (Fin 1 → ℝ) := S_hi ∩ {x : Fin 1 → ℝ | x 0 ≤ x₀}
    have hIξ_meas : MeasurableSet I_ξ :=
      hShi_meas.inter (measurableSet_le (measurable_pi_apply 0) measurable_const)
    let Ω₀ : Set (Fin n → (Fin 1 → ℝ)) :=
      {X | (n : ℝ) * ξ / 2 ≤ ∑ i : Fin n, I_ξ.indicator (1 : (Fin 1 → ℝ) → ℝ) (X i)}
    have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_le measurable_const
      (Finset.measurable_fun_sum Finset.univ fun i _ ↦
        (measurable_const.indicator hIξ_meas).comp (measurable_pi_apply i))
    have hnξ_ge : 8 * Real.log (2 / δ) ≤ (n : ℝ) * ξ := by
      have hterm2 : (481 : ℝ) * (logPlus (1 / δ) / (n : ℝ)) ≤ ξ := by
        dsimp [ξ, E_term]
        linarith [Real.rpow_nonneg (by positivity : 0 ≤ σ ^ 2 / ((n : ℝ) * ν ^ 2) * L) p_exp]
      have hm := mul_le_mul_of_nonneg_left hterm2 hn_pos.le
      rw [← mul_assoc, mul_comm (n : ℝ) 481, mul_assoc, mul_div_cancel₀ _ hn_pos.ne'] at hm
      have h2 : Real.log (2 / δ) ≤ 2 * logPlus (1 / δ) :=
        (le_logPlus_of_pos (by positivity)).trans (by
          rw [show 2 / δ = (1 / δ) * 2 by ring]; exact logPlus_mul_le (by positivity) one_le_two)
      linarith [logPlus_pos (1 / δ)]
    have hΩ₀_compl : (Measure.pi fun _ : Fin n ↦ P.marginal).real Ω₀ᶜ ≤ δ / 2 := by
      have hcompl_eq : Ω₀ᶜ = {X : Fin n → (Fin 1 → ℝ) |
          (∑ i ∈ (Finset.univ : Finset (Fin n)), I_ξ.indicator (1 : (Fin 1 → ℝ) → ℝ) (X i)) <
            ((Finset.univ : Finset (Fin n)).card : ℝ) * ξ / 2} := by ext X; simp [Ω₀]
      rw [hcompl_eq]
      refine (pi_marginal_count_lt_half_le_exp hprob Finset.univ hIξ_meas hx₀_ge).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      exact (Real.exp_le_exp.mpr (by linarith : -(n : ℝ) * ξ / 8 ≤ -Real.log (2 / δ))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    have hE_meas : MeasurableSet {𝒟 : Sample 1 n | min 1 (2 * ξ) < Z_reg 𝒟} :=
      measurableSet_lt measurable_const hZ_meas
    refine (sampleMeasure_real_le_of_good_covariates (c₁ := δ / 2) (c₂ := δ / 2)
      hprob hE_meas hΩ₀_meas (by positivity) hΩ₀_compl fun X hX ↦ ?_).trans_eq (by ring)
    let J : Finset (Fin n) := Finset.univ.filter fun i ↦ X i ∈ I_ξ
    have hJ_card_eq : (J.card : ℝ) = ∑ i : Fin n, I_ξ.indicator (1 : (Fin 1 → ℝ) → ℝ) (X i) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : X i ∈ I_ξ <;> simp [hi]
    have hJ_ge_nξ : (n : ℝ) * ξ / 2 ≤ (J.card : ℝ) := hJ_card_eq ▸ hX
    have hJ_ne : J.Nonempty := Finset.card_pos.mp (by
      exact_mod_cast (by
        linarith [Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith [hδ.2] : 1 < 2 / δ)] :
          (0 : ℝ) < (J.card : ℝ)))
    have hJ_ge_lil : (240.5 : ℝ) * (σ ^ 2 / (ν ^ 2 * ξ ^ (2 * β))) * L ≤ (J.card : ℝ) := by
      have hξ_ge1 : (481 : ℝ) * (σ ^ 2 / ((n : ℝ) * ν ^ 2) * L) ^ p_exp ≤ ξ := by
        dsimp [ξ, E_term]; linarith [div_nonneg (logPlus_pos (1 / δ)).le hn_pos.le]
      have hexp_pos : 0 < 2 * β + 1 := by linarith
      have hpow := Real.rpow_le_rpow (by positivity) hξ_ge1 hexp_pos.le
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity),
        show p_exp * (2 * β + 1) = 1 from one_div_mul_cancel hexp_pos.ne',
        Real.rpow_one, Real.rpow_add hξ_pos (2 * β) 1, Real.rpow_one] at hpow
      have h481 : (481 : ℝ) ≤ (481 : ℝ) ^ (2 * β + 1) := (Real.rpow_one 481).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have hpos_ξ2 : 0 < ξ ^ (2 * β) := Real.rpow_pos_of_pos hξ_pos (2 * β)
      have hdiv_ξ : (481 : ℝ) * (σ ^ 2 / ((n : ℝ) * ν ^ 2 * ξ ^ (2 * β)) * L) ≤ ξ := by
        refine le_of_mul_le_mul_right ?_ hpos_ξ2
        calc (481 : ℝ) * (σ ^ 2 / ((n : ℝ) * ν ^ 2 * ξ ^ (2 * β)) * L) * ξ ^ (2 * β)
            = (481 : ℝ) * (σ ^ 2 / ((n : ℝ) * ν ^ 2) * L) := by
                field_simp [hn_pos.ne', hν.ne', hpos_ξ2.ne']
          _ ≤ (481 : ℝ) ^ (2 * β + 1) * (σ ^ 2 / ((n : ℝ) * ν ^ 2) * L) :=
                mul_le_mul_of_nonneg_right h481 (by positivity)
          _ ≤ ξ * ξ ^ (2 * β) := by linarith [hpow]
      calc (240.5 : ℝ) * (σ ^ 2 / (ν ^ 2 * ξ ^ (2 * β))) * L
          = (n : ℝ) * ((481 : ℝ) * (σ ^ 2 / ((n : ℝ) * ν ^ 2 * ξ ^ (2 * β)) * L)) / 2 := by
              field_simp [hn_pos.ne', hν.ne', hpos_ξ2.ne']; ring
        _ ≤ (J.card : ℝ) := (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_ξ hn_pos.le) zero_le_two).trans hJ_ge_nξ
    obtain ⟨i_min, hi_min_J, hi_min_le⟩ := J.exists_min_image (fun i ↦ X i 0) hJ_ne
    obtain ⟨i_max, hi_max_J, hi_max_ge⟩ := J.exists_max_image (fun i ↦ X i 0) hJ_ne
    have hi_min_Iξ : X i_min ∈ I_ξ := (Finset.mem_filter.mp hi_min_J).2
    have hi_max_Iξ : X i_max ∈ I_ξ := (Finset.mem_filter.mp hi_max_J).2
    have hreg_ge : ∀ i : Fin n, X i_min 0 ≤ X i 0 → τ + ν * ξ ^ β ≤ P.regFun (X i) :=
      fun i hle0 ↦ (mem_superLevelSet_iff.mp hi_min_Iξ.1).trans
        (hmono fun c : Fin 1 ↦ by rw [Subsingleton.elim c 0]; exact hle0)
    let S_ge : Finset (Fin n) := Finset.univ.filter fun i ↦ X i_min 0 ≤ X i 0
    let L_inc : List (Fin n) := S_ge.sort (nnDistOrder (X i_min) X)
    let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
      fun i ↦ hprob.isProbabilityMeasure_cond (X i)
    let μY : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ P.cond (X i)
    let W : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ (P.regFun (X i) - y i) / σ
    let Z_seq : ℕ → (Fin n → ℝ) → ℝ :=
      fun t y ↦ if ht : t < L_inc.length then W (L_inc[t]'ht) y else 0
    have hW_indep : iIndepFun W μY :=
      iIndepFun_pi fun _ ↦ ((measurable_const.sub measurable_id).div_const σ).aemeasurable
    have hidx_inj : Function.Injective (fun q : {t : ℕ // t < L_inc.length} ↦ L_inc[q.1]'q.2) :=
      fun _ _ hab ↦ Subtype.ext ((Finset.sort_nodup _ _).getElem_inj_iff.mp hab)
    have hZ_indep : iIndepFun Z_seq μY :=
      iIndepFun_nat_pad_zero L_inc.length (hW_indep.precomp hidx_inj)
    have hZ_subG : ∀ t : ℕ, HasSubgaussianMGF (Z_seq t) 1 μY := fun t ↦ by
      by_cases ht : t < L_inc.length
      · let i₀ : Fin n := L_inc[t]'ht
        have hZ_eq : Z_seq t = (fun u : ℝ ↦ σ⁻¹ * -(u - P.regFun (X i₀))) ∘ Function.eval i₀ := by
          ext y; simp [Z_seq, ht, W, i₀, div_eq_inv_mul]
        rw [hZ_eq]
        have h1 : HasSubgaussianMGF (fun u : ℝ ↦ σ⁻¹ * -(u - P.regFun (X i₀))) 1
            (P.cond (X i₀)) := by
          convert (hsubG (X i₀)).neg.const_mul σ⁻¹ using 2
          ext; change (1 : ℝ) = σ⁻¹ ^ 2 * σ ^ 2
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
        have hmp := (measurePreserving_eval (fun i : Fin n ↦ P.cond (X i)) i₀).map_eq
        exact HasSubgaussianMGF.of_map (measurable_pi_apply i₀).aemeasurable
          (by simpa only [μY, hmp] using h1)
      · have hZ0 : Z_seq t = fun _ ↦ 0 := by ext y; simp [Z_seq, ht]
        rw [hZ0]; refine ⟨fun _ ↦ by simp, fun s ↦ ?_⟩
        simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
          mul_one]
        exact Real.one_le_exp (by positivity)
    rw [P.condSampleMeasure_real_apply X hE_meas]
    have hsub_lil : {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈
        {𝒟 : Sample 1 n | min 1 (2 * ξ) < Z_reg 𝒟}} ⊆
        {y : Fin n → ℝ | ∃ m_len : ℕ, 1 ≤ m_len ∧
          issLILBoundary (δ / 2) m_len ≤ ∑ t ∈ Finset.range m_len, Z_seq t y} := by
      intro y hy; by_contra hno_cross
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hno_cross
      let 𝒟_y : Sample 1 n := fun i ↦ (X i, y i)
      have hX_cov : sampleCovariates 𝒟_y = X := sampleCovariates_mk X y
      have hrej_all : ∀ k : Fin n, X i_max 0 ≤ X k 0 → pHat (X k) σ τ 𝒟_y ≤ α := by
        intro k hk_ge
        let r_k : ℝ := X k 0 - X i_min 0
        let B_k : Finset (Fin n) := lowerBallIndices (X k) r_k X
        have hBk_iff : ∀ i : Fin n, i ∈ B_k ↔ X i_min 0 ≤ X i 0 ∧ X i 0 ≤ X k 0 := fun i ↦ by
          rw [mem_lowerBallIndices_iff, Pi.le_def, norm_fin_one]; simp only [Pi.sub_apply]
          refine ⟨fun ⟨hle, habs⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
          · have h0 : X i 0 ≤ X k 0 := hle 0
            rw [abs_of_nonpos (by linarith)] at habs; exact ⟨by linarith [r_k], h0⟩
          · refine ⟨fun c ↦ by rw [Subsingleton.elim c 0]; exact hhi, ?_⟩
            rw [abs_of_nonpos (by linarith)]; dsimp [r_k]; linarith
        have hJ_sub_Bk : J ⊆ B_k := fun i hiJ ↦
          (hBk_iff i).mpr ⟨hi_min_le i hiJ, (hi_max_ge i hiJ).trans hk_ge⟩
        have hBk_sub_Sge : B_k ⊆ S_ge := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, ((hBk_iff i).mp hi).1⟩
        have hBk_take : (L_inc.take B_k.card).toFinset = B_k := by
          refine toFinset_take_sort_eq_of_sep (nnDistOrder (X i_min) X) hBk_sub_Sge
            fun a ha b hbS hbnot ↦ (nnDistOrder_def _ _ _ _).mpr (Or.inl ?_)
          have ha' := (hBk_iff a).mp ha
          have hb0 : X i_min 0 ≤ X b 0 := (Finset.mem_filter.mp hbS).2
          have hb_gt : X k 0 < X b 0 := by
            by_contra hle; exact hbnot ((hBk_iff b).mpr ⟨hb0, not_lt.mp hle⟩)
          rw [norm_fin_one, norm_fin_one]; simp only [Pi.sub_apply]
          rw [abs_of_nonneg (by linarith [ha'.1]), abs_of_nonneg (by linarith)]; linarith [ha'.2]
        let N_k : ℕ := B_k.card
        have hNk_ge_J : J.card ≤ N_k := Finset.card_le_card hJ_sub_Bk
        have hNk1 : 1 ≤ N_k := (Nat.succ_le_of_lt (Finset.card_pos.mpr hJ_ne)).trans hNk_ge_J
        have hNk_n : N_k ≤ n := (Finset.card_le_univ B_k).trans_eq (Fintype.card_fin n)
        have hNk_len : N_k ≤ L_inc.length := by
          rw [Finset.length_sort]; exact Finset.card_le_card hBk_sub_Sge
        have hsum_Z_eq : ∑ t ∈ Finset.range N_k, Z_seq t y =
            ∑ i ∈ B_k, (P.regFun (X i) - y i) / σ := by
          have h1 : ∀ m_t : ℕ, m_t ≤ L_inc.length →
              ∑ t ∈ Finset.range m_t, Z_seq t y = ((L_inc.take m_t).map (fun i ↦ W i y)).sum := by
            intro m_t hm_t; induction m_t with
            | zero => simp
            | succ m_t ih =>
              have hlt : m_t < L_inc.length := Nat.lt_of_succ_le hm_t
              rw [Finset.sum_range_succ, ih hlt.le, List.take_add_one,
                List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
                List.sum_append, List.map_singleton, List.sum_singleton]
              simp [Z_seq, hlt]
          rw [h1 N_k hNk_len, ← List.sum_toFinset _ ((Finset.sort_nodup _ _).take), hBk_take]
        have hZ_lt : ∑ i ∈ B_k, (P.regFun (X i) - y i) / σ < issLILBoundary (δ / 2) N_k :=
          hsum_Z_eq ▸ hno_cross N_k hNk1
        have hmargin_sum : (N_k : ℝ) * (ν * ξ ^ β / σ) - ∑ i ∈ B_k, (y i - τ) / σ ≤
            ∑ i ∈ B_k, (P.regFun (X i) - y i) / σ := by
          have hsplit : (N_k : ℝ) * (ν * ξ ^ β / σ) - ∑ i ∈ B_k, (y i - τ) / σ =
              ∑ i ∈ B_k, ((τ + ν * ξ ^ β) - y i) / σ := by
            simp_rw [show ∀ i : Fin n, ((τ + ν * ξ ^ β) - y i) / σ =
              ν * ξ ^ β / σ - (y i - τ) / σ from fun _ ↦ by ring,
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
          rw [hsplit]
          exact Finset.sum_le_sum fun i hi ↦
            div_le_div_of_nonneg_right (by linarith [hreg_ge i ((hBk_iff i).mp hi).1]) hσ.le
        have hlil_gap : issLILBoundary α N_k + issLILBoundary (δ / 2) N_k ≤
            (N_k : ℝ) * (ν * ξ ^ β / σ) := by
          have hsq1 := lil_sum_sq_le_of_count_ge hα hδ hNk1 hNk_n
          have hNk_real_ge : (240.5 : ℝ) * (σ ^ 2 / (ν ^ 2 * ξ ^ (2 * β))) * L ≤ (N_k : ℝ) :=
            hJ_ge_lil.trans (by exact_mod_cast hNk_ge_J)
          have hξ2β : (ξ ^ β) ^ 2 = ξ ^ (2 * β) := by
            rw [← Real.rpow_natCast (ξ ^ β) 2, ← Real.rpow_mul hξ_pos.le]; congr 1; ring
          have hsq2 : (240.5 : ℝ) * (N_k : ℝ) * L ≤ ((N_k : ℝ) * (ν * ξ ^ β / σ)) ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hNk_real_ge
              (mul_nonneg (Nat.cast_nonneg N_k) (div_nonneg (mul_nonneg (sq_nonneg ν)
                (Real.rpow_nonneg hξ_pos.le (2 * β))) (sq_nonneg σ)))
            calc (240.5 : ℝ) * (N_k : ℝ) * L
                = ((N_k : ℝ) * (ν ^ 2 * ξ ^ (2 * β) / σ ^ 2)) *
                    ((240.5 : ℝ) * (σ ^ 2 / (ν ^ 2 * ξ ^ (2 * β))) * L) := by
                  field_simp [hσ.ne', hν.ne', (Real.rpow_pos_of_pos hξ_pos (2 * β)).ne']
              _ ≤ ((N_k : ℝ) * (ν ^ 2 * ξ ^ (2 * β) / σ ^ 2)) * (N_k : ℝ) := hm
              _ = ((N_k : ℝ) * (ν * ξ ^ β / σ)) ^ 2 := by
                  rw [mul_pow, div_pow, mul_pow, hξ2β]; ring
          exact le_of_sq_le_sq (hsq1.trans hsq2) (by positivity)
        have hms_ge : issLILBoundary α N_k ≤ martingaleSum (X k) σ τ 𝒟_y N_k := by
          dsimp only [N_k, B_k]; rw [← hX_cov, martingaleSum_lowerBallIndices, hX_cov]; linarith
        have hNk_lc : N_k ≤ lowerCount (X k) (sampleCovariates 𝒟_y) := by
          rw [hX_cov, lowerCount_def]
          exact Finset.card_le_card fun _ hi ↦
            mem_lowerIndices_iff.mpr (mem_lowerBallIndices_iff.mp hi).1
        exact (pHat_le_pHatTerm hNk1 hNk_lc).trans
          ((pHatTerm_le_iff_issLILBoundary_le hNk1 hα.1 hα.2.le).mpr hms_ge)
      have hi_max_rISS : i_max ∈ rISS α (inducedWeightedDAG X)
          (fun j : Fin n ↦ pHat (X j) σ τ 𝒟_y) := by
        rw [mem_rISS_inducedWeightedDAG_dim_one_iff α X (fun j ↦ pHat_pos (X j) σ τ 𝒟_y)]
        intro k hk; refine hrej_all k ?_
        rcases hk with rfl | hlex
        · exact le_rfl
        · exact (covLexLt_le hlex) 0
      have hray_sub : {x : Fin 1 → ℝ | x₀ ≤ x 0} ⊆ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟_y :=
        fun x hx ↦ mem_issSelectionSet_iff.mpr ⟨i_max, by simpa [𝒟_y] using hi_max_rISS,
          fun c ↦ by rw [Subsingleton.elim c 0]; exact hi_max_Iξ.2.trans hx⟩
      have hmiss_sub : superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟_y ⊆
          (superLevelSet τ P.regFun \ S_hi) ∪ (S_hi ∩ {x : Fin 1 → ℝ | x 0 < x₀}) := by
        intro x ⟨hx_sup, hx_not⟩
        by_cases hxS : x ∈ S_hi
        · refine Or.inr ⟨hxS, ?_⟩
          by_contra hge
          have hx_ge : x ∈ {x : Fin 1 → ℝ | x₀ ≤ x 0} := Set.mem_ofPred_eq.mpr (not_lt.mp hge)
          exact hx_not (hray_sub hx_ge)
        · exact Or.inl ⟨hx_sup, hxS⟩
      have hreg_le : Z_reg 𝒟_y ≤ 2 * ξ :=
        (measureReal_mono hmiss_sub (measure_ne_top P.marginal _)).trans
          ((measureReal_union_le _ _).trans (by linarith))
      have hy_lt : min 1 (2 * ξ) < Z_reg 𝒟_y := hy
      rw [min_eq_right h2ξ_lt1.le] at hy_lt; linarith
    exact (measureReal_mono hsub_lil (measure_ne_top μY _)).trans
      (howard_uniform_bound_lil (α := δ / 2) hZ_indep hZ_subG
        ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)

/-- Univariate (`d = 1`) high-probability and expectation regret upper bounds for `issSelectionSet`
over `classMon 1 σ ∩ classMar 1 τ β ν` (Theorem 8): there exists an explicit universal constant
`C > 0` (`C = 2886`) bounding both the `(1 - δ)`-quantile and expectation of the regret
`P.marginal.real (superLevelSet τ P.regFun \ issSelectionSet σ τ α le_rfl 𝒟)`. -/
theorem thm_powerBound_1d :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ β ν α : ℝ} (τ : ℝ) {n : ℕ},
        0 < σ → 0 < β → 0 < ν → α ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ n →
        ∀ {P : CovariateResponseLaw 1}, P ∈ classMon 1 σ ∩ classMar 1 τ β ν →
          (∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
            (P.sampleMeasure n).real {𝒟 : Sample 1 n |
              min 1 (C *
                ((σ ^ 2 / ((n : ℝ) * ν ^ 2) *
                    logPlus (logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * β + 1)) +
                  logPlus (1 / δ) / (n : ℝ))) <
                P.marginal.real
                  (superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟)} ≤ δ) ∧
          ∫ 𝒟, P.marginal.real
              (superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟)
              ∂(P.sampleMeasure n) ≤
            min 1 (C *
              ((σ ^ 2 / ((n : ℝ) * ν ^ 2) *
                  logPlus (logPlus (n : ℝ) / α)) ^ (1 / (2 * β + 1)) +
                1 / (n : ℝ))) := by
  refine ⟨(2886 : ℝ), by norm_num, fun {σ β ν α} τ {n} hσ hβ hν hα hn {P} hP ↦ ?_⟩
  have hprob : IsJointProbLaw P := (mem_classMon_iff.mp hP.1).1
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  let _ := hprob.isProbabilityMeasure_sampleMeasure n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc_nn : 0 ≤ σ ^ 2 / ((n : ℝ) * ν ^ 2) := by positivity
  let p_exp : ℝ := 1 / (2 * β + 1)
  have hp_mem : p_exp ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  let Z_reg : Sample 1 n → ℝ := fun 𝒟 ↦
    P.marginal.real (superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟)
  obtain ⟨hZ_meas, hZ_int⟩ := measurable_regret_of_isBorelSelectionRule
    (isBorelSelectionRule_issSelectionSet σ τ α le_rfl) hprob
    (measurableSet_superLevelSet_regFun P τ)
  refine ⟨fun {δ} hδ ↦ ?_, ?_⟩
  · have hsub : {𝒟 : Sample 1 n |
        min 1 ((2886 : ℝ) *
          ((σ ^ 2 / ((n : ℝ) * ν ^ 2) * logPlus (logPlus (n : ℝ) / min α δ)) ^ p_exp +
            logPlus (1 / δ) / (n : ℝ))) < Z_reg 𝒟} ⊆
        {𝒟 : Sample 1 n |
          min 1 ((962 : ℝ) *
            ((σ ^ 2 / ((n : ℝ) * ν ^ 2) * logPlus (logPlus (n : ℝ) / min α δ)) ^ p_exp +
              logPlus (1 / δ) / (n : ℝ))) < Z_reg 𝒟} := fun 𝒟 h𝒟 ↦ by
      dsimp only [Set.mem_ofPred_eq] at h𝒟 ⊢
      have hterm_nn : 0 ≤ (σ ^ 2 / ((n : ℝ) * ν ^ 2) *
            logPlus (logPlus (n : ℝ) / min α δ)) ^ p_exp + logPlus (1 / δ) / (n : ℝ) :=
        add_nonneg (Real.rpow_nonneg (mul_nonneg hc_nn (logPlus_pos _).le) _)
          (div_nonneg (logPlus_pos _).le hn_pos.le)
      exact lt_of_le_of_lt (min_le_min_left 1 (by linarith)) h𝒟
    exact (measureReal_mono hsub (measure_ne_top (P.sampleMeasure n) _)).trans
      (powerBound_1d_tail_962 τ hσ hβ hν hα hδ hn hP)
  · have h3p : (962 : ℝ) * 3 ^ p_exp ≤ 2886 := by
      have hp := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_mem.2).trans_eq
        (Real.rpow_one (3 : ℝ))
      linarith
    have hexp := integral_le_min_one_of_tail_rpow hZ_meas hZ_int
      (fun _ ↦ ⟨measureReal_nonneg,
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
      (C₀ := 962) (C := 2886) (A₁ := σ ^ 2 / ((n : ℝ) * ν ^ 2)) (A₂ := 1 / (n : ℝ))
      (M₁ := logPlus (n : ℝ)) (M₂ := 1) (p₁ := p_exp) (p₂ := 1)
      (by norm_num) hc_nn (by positivity) (one_le_logPlus _) hα hp_mem ⟨zero_lt_one, le_rfl⟩
      h3p (by norm_num) fun δ hδ ↦ by
        convert powerBound_1d_tail_962 τ hσ hβ hν hα hδ hn hP using 3
        dsimp only [p_exp]; ext 𝒟; rw [Real.rpow_one]; ring_nf
    simpa only [Real.rpow_one, logPlus_of_le_exp_one (Real.one_le_exp zero_le_one), mul_one]
      using hexp
end

end Papers.arxiv_2305_04852
