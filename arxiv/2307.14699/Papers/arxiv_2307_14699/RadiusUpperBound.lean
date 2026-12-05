/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Adrián Llinares, Dragan
   Vukotić, "Korenblum's principle for Bergman spaces with radial weights", arXiv:2307.14699,
   https://arxiv.org/abs/2307.14699, DOI: https://doi.org/10.1007/s40315-024-00543-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14699.WeightedBergman

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Strict Upper Bound on the Korenblum Radius

Proves that whenever the Korenblum domination principle holds for a nontrivial weighted Bergman
space $A^p_w(\mathbb{D})$ ($0 < p < \infty$, where $w$ is a weight that need not be integrable),
the Korenblum radius satisfies $c(p) < 1$. Also constructs an explicit non-integrable singular
weight `z ↦ ‖z‖ ^ (-2 : ℝ)` for which `WeightedBergmanSpace p w` is nontrivial for every `0 < p`.

## Main declarations

* `Papers.arxiv_2307_14699.korenblumRadius_lt_one`: for `0 < p`, a weight `w`, nontrivial
  `WeightedBergmanSpace p w`, and `HoldsKorenblumPrinciple p w`, one has `korenblumRadius p w < 1`.
* `Papers.arxiv_2307_14699.nonIntegrableSingularWeight`,
  `Papers.arxiv_2307_14699.nonIntegrableSingularWeight_def`: the singular radial weight
  `z ↦ ‖z‖ ^ (-2 : ℝ)`.
* `Papers.arxiv_2307_14699.isWeight_nonIntegrableSingularWeight`: `nonIntegrableSingularWeight`
  satisfies `IsWeight`.
* `Papers.arxiv_2307_14699.not_integrable_nonIntegrableSingularWeight`:
  `nonIntegrableSingularWeight` is not integrable against `Complex.diskAreaMeasure`.
* `Papers.arxiv_2307_14699.nontrivial_weightedBergmanSpace_nonIntegrableSingularWeight`:
  `WeightedBergmanSpace p nonIntegrableSingularWeight` is nontrivial for every `0 < p`.

## Source correspondence

Anchored to `main.tex` (arXiv:2307.14699):

*  (`main.tex` lines 165–183):
  `Papers.arxiv_2307_14699.korenblumRadius_lt_one`.
*  (`main.tex` lines 163, 166):
  `Papers.arxiv_2307_14699.nonIntegrableSingularWeight`,
  `Papers.arxiv_2307_14699.isWeight_nonIntegrableSingularWeight`,
  `Papers.arxiv_2307_14699.not_integrable_nonIntegrableSingularWeight`,
  `Papers.arxiv_2307_14699.nontrivial_weightedBergmanSpace_nonIntegrableSingularWeight`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2307_14699

/-! ### Strict Upper Bound on the Korenblum Radius -/

section RadiusUpperBound

/-- If `0 < p`, `w` is a weight (not necessarily integrable), `WeightedBergmanSpace p w` is
nontrivial, and the Korenblum domination principle holds for `WeightedBergmanSpace p w`, then
`korenblumRadius p w < 1`. -/
theorem korenblumRadius_lt_one {p : ℝ} {w : ℂ → ℝ} (hp : 0 < p) (hw : IsWeight w)
    (hnt : Nontrivial (WeightedBergmanSpace p w)) (hK : HoldsKorenblumPrinciple p w) :
    korenblumRadius p w < 1 := by
  obtain ⟨f, hne⟩ : ∃ f : WeightedBergmanSpace p w, ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 := by
    obtain ⟨f₁, f₂, hf₁₂⟩ := hnt
    by_contra hall
    push Not at hall
    exact hf₁₂ (WeightedBergmanSpace.ext fun z hz ↦ by rw [hall f₁ z hz, hall f₂ z hz])
  by_contra hnot
  have hk1 : korenblumRadius p w = 1 :=
    le_antisymm (korenblumRadius_le_one p w) (not_lt.mp hnot)
  obtain ⟨c₀, hc₀⟩ := (holdsKorenblumPrinciple_iff p w).mp hK
  have ⟨hc₀_pos, hc₀_lt⟩ := ((isAdmissibleRadius_iff p w c₀).mp hc₀).1
  let c : ℕ → ℝ := fun n ↦ 1 - (1 - c₀) / (n + 2 : ℝ)
  have hc_pos : ∀ n : ℕ, 0 < c n := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have hdiv : (1 - c₀) / (n + 2 : ℝ) ≤ 1 - c₀ :=
      div_le_self (sub_pos.mpr hc₀_lt).le hn1
    dsimp [c]
    linarith
  have hc_lt : ∀ n : ℕ, c n < 1 := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hdiv_pos : 0 < (1 - c₀) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hc₀_lt) hn_pos
    dsimp [c]
    linarith
  have hc_adm : ∀ n : ℕ, IsAdmissibleRadius p w (c n) := fun n ↦
    isAdmissibleRadius_of_lt_korenblumRadius (hc_pos n) (hk1 ▸ hc_lt n)
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - c₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [c] using tendsto_const_nhds.sub hdiv
  let fn : ℕ → WeightedBergmanSpace p w := fun n ↦
    WeightedBergmanSpace.mkOfDifferentiableOn p w (fun z ↦ (z / (c n : ℂ)) * f z)
      ((differentiableOn_id.div_const (c n : ℂ)).mul f.differentiableOn) <| by
        have hdiff : DifferentiableOn ℂ (fun z ↦ (z / (c n : ℂ)) * f z)
            (Metric.ball (0 : ℂ) 1) :=
          (differentiableOn_id.div_const (c n : ℂ)).mul f.differentiableOn
        have hmeas : AEStronglyMeasurable (fun z ↦ ‖(z / (c n : ℂ)) * f z‖ ^ p * w z)
            Complex.diskAreaMeasure :=
          (((continuous_norm.measurable.pow_const p).comp_aemeasurable
            (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
              hdiff.continuousOn).aemeasurable).aestronglyMeasurable).mul hw.aestronglyMeasurable
        refine (f.integrable_rpow_mul.const_mul ((c n)⁻¹ ^ p)).mono' hmeas ?_
        filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure, hw.ae_nonneg] with z hz1 hwz
        have hcn_pos : 0 < c n := hc_pos n
        have hnorm_cn : ‖(c n : ℂ)‖ = c n := by
          rw [Complex.norm_real, Real.norm_of_nonneg hcn_pos.le]
        have hle_base : ‖(z / (c n : ℂ)) * f z‖ ≤ (c n)⁻¹ * ‖f z‖ := by
          rw [norm_mul, norm_div, hnorm_cn, div_eq_mul_inv, mul_comm ‖z‖ (c n)⁻¹, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcn_pos.le)
          calc ‖z‖ * ‖f z‖ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right hz1.le (norm_nonneg _)
            _ = ‖f z‖ := one_mul _
        have hle_pow : ‖(z / (c n : ℂ)) * f z‖ ^ p ≤ (c n)⁻¹ ^ p * ‖f z‖ ^ p := by
          calc ‖(z / (c n : ℂ)) * f z‖ ^ p
              ≤ ((c n)⁻¹ * ‖f z‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle_base hp.le
            _ = (c n)⁻¹ ^ p * ‖f z‖ ^ p :=
                Real.mul_rpow (inv_nonneg.mpr hcn_pos.le) (norm_nonneg _)
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
          Real.norm_of_nonneg hwz]
        calc ‖(z / (c n : ℂ)) * f z‖ ^ p * w z
            ≤ ((c n)⁻¹ ^ p * ‖f z‖ ^ p) * w z := mul_le_mul_of_nonneg_right hle_pow hwz
          _ = (c n)⁻¹ ^ p * (‖f z‖ ^ p * w z) := mul_assoc _ _ _
  have hnorm_le : ∀ n : ℕ, WeightedBergmanSpace.weightedBergmanNorm f ≤
      WeightedBergmanSpace.weightedBergmanNorm (fn n) := by
    intro n
    refine ((isAdmissibleRadius_iff p w (c n)).mp (hc_adm n)).2 f (fn n) fun z hcz hz1 ↦ ?_
    have hzball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
    rw [WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hzball, norm_mul,
      norm_div, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
    have hratio : 1 ≤ ‖z‖ / c n := (one_le_div (hc_pos n)).mpr hcz
    calc ‖f z‖ = 1 * ‖f z‖ := (one_mul _).symm
      _ ≤ (‖z‖ / c n) * ‖f z‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  have hint_le : ∀ n : ℕ, ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure ≤
      (c n)⁻¹ ^ p * ∫ z, ‖z‖ ^ p * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
    intro n
    have hle := (WeightedBergmanSpace.weightedBergmanNorm_le_iff_integral_le hp hw f (fn n)).mp
      (hnorm_le n)
    have heq : ∫ z, ‖fn n z‖ ^ p * w z ∂Complex.diskAreaMeasure =
        (c n)⁻¹ ^ p * ∫ z, ‖z‖ ^ p * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
      rw [WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz, norm_mul,
        norm_div, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le, div_eq_mul_inv,
        Real.mul_rpow (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (hc_pos n).le)) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr (hc_pos n).le)]
      ring
    rwa [heq] at hle
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ (c n)⁻¹ ^ p) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (c n)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hc_tendsto.inv₀ one_ne_zero
    rw [inv_one] at hinv
    simpa only [Function.comp_def, Real.one_rpow] using
      ((Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hinv)
  have hrhs_tendsto : Tendsto
      (fun n : ℕ ↦ (c n)⁻¹ ^ p * ∫ z, ‖z‖ ^ p * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure)
      atTop (𝓝 (∫ z, ‖z‖ ^ p * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure)) := by
    simpa only [one_mul] using
      hinv_tendsto.mul_const (∫ z, ‖z‖ ^ p * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure)
  have h_le_J : ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure ≤
      ∫ z, ‖z‖ ^ p * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure :=
    ge_of_tendsto hrhs_tendsto (Eventually.of_forall hint_le)
  have h_int_J : Integrable (fun z ↦ ‖z‖ ^ p * ‖f z‖ ^ p * w z) Complex.diskAreaMeasure := by
    have hmeas : AEStronglyMeasurable (fun z ↦ ‖z‖ ^ p * ‖f z‖ ^ p * w z)
        Complex.diskAreaMeasure :=
      ((continuous_norm.measurable.pow_const p).aestronglyMeasurable.mul
        ((continuous_norm.measurable.pow_const p).comp_aemeasurable
          (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
            f.continuousOn).aemeasurable).aestronglyMeasurable).mul hw.aestronglyMeasurable
    refine f.integrable_rpow_mul.mono' hmeas ?_
    filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure, hw.ae_nonneg] with z hz1 hwz
    have hz_pow : ‖z‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg z) hz1.le hp.le
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) p)), Real.norm_of_nonneg hwz]
    calc ‖z‖ ^ p * ‖f z‖ ^ p * w z
        ≤ 1 * ‖f z‖ ^ p * w z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hz_pow (Real.rpow_nonneg (norm_nonneg _) p)) hwz
      _ = ‖f z‖ ^ p * w z := by rw [one_mul]
  have hdiff_nonneg : ∀ᵐ z ∂Complex.diskAreaMeasure, 0 ≤ (1 - ‖z‖ ^ p) * ‖f z‖ ^ p * w z := by
    filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure, hw.ae_nonneg] with z hz1 hwz
    have hz_pow : ‖z‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg z) hz1.le hp.le
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hz_pow) (Real.rpow_nonneg (norm_nonneg _) p)) hwz
  have hdiff_int : Integrable (fun z ↦ (1 - ‖z‖ ^ p) * ‖f z‖ ^ p * w z)
      Complex.diskAreaMeasure := by
    refine (f.integrable_rpow_mul.sub h_int_J).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [Pi.sub_apply]; ring
  have hdiff_eq : ∫ z, (1 - ‖z‖ ^ p) * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure =
      ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure -
        ∫ z, ‖z‖ ^ p * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
    rw [← integral_sub f.integrable_rpow_mul h_int_J]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; ring
  have hdiff_zero : ∫ z, (1 - ‖z‖ ^ p) * ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure = 0 :=
    le_antisymm (by rw [hdiff_eq]; linarith) (integral_nonneg_of_ae hdiff_nonneg)
  have hae_zero : (fun z ↦ (1 - ‖z‖ ^ p) * ‖f z‖ ^ p * w z) =ᵐ[Complex.diskAreaMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_zero
  refine hw.not_ae_eq_zero ?_
  filter_upwards [hae_zero, Complex.ae_norm_lt_one_diskAreaMeasure,
    analyticOnNhd_ne_zero_ae_diskAreaMeasure f.differentiableOn hne] with z hprod hz1 hfz
  have h1z_pos : 0 < 1 - ‖z‖ ^ p := sub_pos.mpr (Real.rpow_lt_one (norm_nonneg z) hz1 hp)
  have hf_pos : 0 < ‖f z‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p
  exact (mul_eq_zero.mp hprod).resolve_left (mul_pos h1z_pos hf_pos).ne'

end RadiusUpperBound

/-! ### Non-Integrable Weight Witness -/

section NonIntegrableWeight

/-- The singular radial weight `z ↦ ‖z‖ ^ (-2 : ℝ)` on `ℂ`, which satisfies `IsWeight` and
yields a nontrivial `WeightedBergmanSpace p` for every `0 < p`, yet is not integrable against
`Complex.diskAreaMeasure`. -/
noncomputable def nonIntegrableSingularWeight (z : ℂ) : ℝ := ‖z‖ ^ (-2 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2307_14699.nonIntegrableSingularWeight`. -/
theorem nonIntegrableSingularWeight_def (z : ℂ) :
    nonIntegrableSingularWeight z = ‖z‖ ^ (-2 : ℝ) := rfl

/-- `Papers.arxiv_2307_14699.nonIntegrableSingularWeight` satisfies
`Papers.arxiv_2307_14699.IsWeight`. -/
theorem isWeight_nonIntegrableSingularWeight : IsWeight nonIntegrableSingularWeight := by
  refine (isWeight_iff _).mpr ⟨?_, ?_, ?_⟩
  · exact (continuous_norm.measurable.pow_const (-2 : ℝ)).aestronglyMeasurable
  · intro z _
    exact Real.rpow_nonneg (norm_nonneg z) (-2 : ℝ)
  · have hne0 : ∀ᵐ z ∂Complex.diskAreaMeasure, z ≠ (0 : ℂ) := by
      rw [ae_iff]
      have hset : {z : ℂ | ¬ z ≠ (0 : ℂ)} = Metric.sphere (0 : ℂ) 0 := by
        ext z; simp
      rw [hset, diskAreaMeasure_sphere_eq_zero 0]
    have hle : ∀ᵐ z ∂Complex.diskAreaMeasure,
        (1 : ℝ≥0∞) ≤ ENNReal.ofReal (nonIntegrableSingularWeight z) := by
      filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure, hne0] with z hz1 hz0
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h1 : (1 : ℝ) ≤ ‖z‖ ^ (-2 : ℝ) := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos hz_pos hz1.le (by norm_num : (-2 : ℝ) ≤ 0)
      simpa only [ENNReal.ofReal_one, nonIntegrableSingularWeight_def] using
        ENNReal.ofReal_le_ofReal h1
    have h_one : (0 : ℝ≥0∞) < ∫⁻ _, (1 : ℝ≥0∞) ∂Complex.diskAreaMeasure := by simp
    exact h_one.trans_le (lintegral_mono_ae hle)

/-- `Papers.arxiv_2307_14699.nonIntegrableSingularWeight` is not integrable against
`Complex.diskAreaMeasure`. -/
theorem not_integrable_nonIntegrableSingularWeight :
    ¬ Integrable nonIntegrableSingularWeight Complex.diskAreaMeasure := by
  intro hint
  have hrad := Complex.integrableOn_radial_circleAverage hint
  have hcongr : IntegrableOn (fun r : ℝ ↦ 2 * r⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
    refine hrad.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    have hca : Real.circleAverage nonIntegrableSingularWeight 0 r = r ^ (-2 : ℝ) := by
      have hsphere : Real.circleAverage nonIntegrableSingularWeight 0 r =
          Real.circleAverage (fun _ ↦ r ^ (-2 : ℝ)) 0 r := by
        refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
        have hnorm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz
        rw [nonIntegrableSingularWeight_def, hnorm]
      rw [hsphere, Real.circleAverage_const]
    dsimp only
    rw [hca, mul_assoc, show r * r ^ (-2 : ℝ) = r ^ (1 : ℝ) * r ^ (-2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hr.1]
    norm_num [Real.rpow_neg_one]
  have hinv_Ioo : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
    have hmul : IntegrableOn (fun r : ℝ ↦ (2 : ℝ)⁻¹ * (2 * r⁻¹)) (Set.Ioo (0 : ℝ) 1) volume :=
      hcongr.const_mul (2 : ℝ)⁻¹
    refine hmul.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only; ring
  have hinv_Ioc : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioc (0 : ℝ) 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hinv_Ioo
  have hinv_int : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_Ioc
  rw [intervalIntegrable_inv_iff] at hinv_int
  rcases hinv_int with h01 | h0mem
  · exact zero_ne_one h01
  · exact h0mem Set.left_mem_uIcc

/-- For every `0 < p`, `WeightedBergmanSpace p nonIntegrableSingularWeight` is nontrivial
(witnessed by `z ↦ z` and `0`). -/
theorem nontrivial_weightedBergmanSpace_nonIntegrableSingularWeight {p : ℝ} (hp : 0 < p) :
    Nontrivial (WeightedBergmanSpace p nonIntegrableSingularWeight) := by
  let f₀ : WeightedBergmanSpace p nonIntegrableSingularWeight :=
    WeightedBergmanSpace.mkOfDifferentiableOn p nonIntegrableSingularWeight (fun _ ↦ 0)
      (differentiableOn_const 0) <| by
        simp [Real.zero_rpow hp.ne']
  have hint₁ : Integrable (fun z : ℂ ↦ ‖z‖ ^ p * nonIntegrableSingularWeight z)
      Complex.diskAreaMeasure := by
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ p * nonIntegrableSingularWeight z)
        Complex.diskAreaMeasure :=
      ((continuous_norm.measurable.pow_const p).mul
        (continuous_norm.measurable.pow_const (-2 : ℝ))).aestronglyMeasurable
    have hnonneg : 0 ≤ᵐ[Complex.diskAreaMeasure]
        fun z : ℂ ↦ ‖z‖ ^ p * nonIntegrableSingularWeight z :=
      Eventually.of_forall fun z ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg z) p) (Real.rpow_nonneg (norm_nonneg z) (-2 : ℝ))
    rw [Integrable, hasFiniteIntegral_iff_ofReal hnonneg]
    refine ⟨hmeas, ?_⟩
    let G : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z‖ ^ p * nonIntegrableSingularWeight z)
    have hG_meas : Measurable G :=
      ENNReal.measurable_ofReal.comp
        ((continuous_norm.measurable.pow_const p).mul
          (continuous_norm.measurable.pow_const (-2 : ℝ)))
    change ∫⁻ z, G z ∂Complex.diskAreaMeasure < ⊤
    rw [Complex.lintegral_diskAreaMeasure_eq_polar G hG_meas]
    have hpolar_eq :
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal r * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, G (circleMap 0 r θ) =
          ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (p - 1)) := by
      have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (p - 1))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))
      rw [← lintegral_const_mul _ hmeas_r]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hG_circle : ∀ θ : ℝ, G (circleMap 0 r θ) = ENNReal.ofReal (r ^ (p - 2)) := by
        intro θ
        have hnorm : ‖circleMap 0 r θ‖ = r := by
          rw [norm_circleMap_zero, abs_of_pos hr.1]
        simp only [G, nonIntegrableSingularWeight_def, hnorm]
        rw [← Real.rpow_add hr.1, sub_eq_add_neg]
      simp_rw [hG_circle, setLIntegral_const]
      have hvol : volume (Set.Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
        rw [Real.volume_Ioo]
        ring_nf
      rw [hvol, mul_comm (ENNReal.ofReal (r ^ (p - 2))),
        ← mul_assoc, mul_comm (ENNReal.ofReal r) (ENNReal.ofReal (2 * Real.pi)), mul_assoc,
        ← ENNReal.ofReal_mul hr.1.le,
        show r * r ^ (p - 2) = r ^ (1 : ℝ) * r ^ (p - 2) by rw [Real.rpow_one],
        ← Real.rpow_add hr.1, show (1 : ℝ) + (p - 2) = p - 1 by ring]
    rw [hpolar_eq]
    have h_r_int : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)
    have h_r_Ioo : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1)) (Set.Ioo (0 : ℝ) 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h_r_int).mono_set
        Set.Ioo_subset_Ioc_self
    have h_r_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun r : ℝ ↦ r ^ (p - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact Real.rpow_nonneg hr.1.le (p - 1)
    have h_r_lt_top : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (p - 1)) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal h_r_nonneg).mp h_r_Ioo.hasFiniteIntegral
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_r_lt_top)
  let f₁ : WeightedBergmanSpace p nonIntegrableSingularWeight :=
    WeightedBergmanSpace.mkOfDifferentiableOn p nonIntegrableSingularWeight (fun z ↦ z)
      differentiableOn_id hint₁
  refine ⟨⟨f₁, f₀, fun h ↦ ?_⟩⟩
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have hval :=
    congrArg (fun f : WeightedBergmanSpace p nonIntegrableSingularWeight ↦ f (1 / 2 : ℂ)) h
  simp only [f₁, f₀,
    WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hhalf] at hval
  norm_num at hval

end NonIntegrableWeight

end Papers.arxiv_2307_14699
