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

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bergman

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Weighted Bergman Spaces with Radial Weights and Korenblum Domination

Foundational definitions and polar-integration API for weighted Bergman spaces $A^p_w(\mathbb{D})$
on the open unit disc `Metric.ball (0 : ℂ) 1` with general non-negative weights and radial weights,
together with the Korenblum domination principle and Korenblum radius.

## Main declarations

* **Disc and area helpers**: `Papers.arxiv_2307_14699.radialMean_eq_circleAverage`,
  `Papers.arxiv_2307_14699.analyticOnNhd_ne_zero_ae_diskAreaMeasure`,
  `Papers.arxiv_2307_14699.diskAreaMeasure_sphere_eq_zero`.
* **Weight predicates and polar integration**: `Papers.arxiv_2307_14699.IsWeight`,
  `Papers.arxiv_2307_14699.IsIntegrableWeight`, `Papers.arxiv_2307_14699.IsRadialWeight`,
  `Papers.arxiv_2307_14699.IsRadialWeight.aestronglyMeasurable_radial`,
  `Papers.arxiv_2307_14699.IsRadialWeight.integrableOn_mul_radial`,
  `Papers.arxiv_2307_14699.IsRadialWeight.integral_eq_polar`,
  `Papers.arxiv_2307_14699.IsRadialWeight.set_pos_measure_Ioo`,
  `Papers.arxiv_2307_14699.IsRadialWeight.tendsto_integral_Ioo_zero`.
* **Weighted Bergman spaces**: `Papers.arxiv_2307_14699.WeightedBergmanSpace`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.mkOfDifferentiableOn`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.ofBounded`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.const`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.const_mem_iff_integrable`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.monomial`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.equivDiskBergmanSpace`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.weightedBergmanNorm`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.weightedBergmanNorm_rpow_eq_polar`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.setIntegral_ball_eq_polar`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.setIntegral_annulus_eq_polar`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.setIntegral_ball_add_annulus_eq`.
* **Korenblum domination principle and radius**:
  `Papers.arxiv_2307_14699.IsAdmissibleRadius`,
  `Papers.arxiv_2307_14699.HoldsKorenblumPrinciple`, `Papers.arxiv_2307_14699.korenblumRadius`,
  `Papers.arxiv_2307_14699.isInterval_admissibleRadii`,
  `Papers.arxiv_2307_14699.korenblumRadius_pos`,
  `Papers.arxiv_2307_14699.korenblumRadius_le_one`.

## Source correspondence

Anchored to `main.tex` (arXiv:2307.14699):

*  (`main.tex` lines 124–140):
  `Papers.arxiv_2307_14699.radialMean_eq_circleAverage`.
*  (`main.tex` lines 143–156): `Papers.arxiv_2307_14699.IsWeight`,
  `Papers.arxiv_2307_14699.IsIntegrableWeight`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.const_mem_iff_integrable`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.weightedBergmanNorm`,
  `Papers.arxiv_2307_14699.IsAdmissibleRadius`,
  `Papers.arxiv_2307_14699.HoldsKorenblumPrinciple`,
  `Papers.arxiv_2307_14699.korenblumRadius`,
  `Papers.arxiv_2307_14699.isAdmissibleRadius_of_le`,
  `Papers.arxiv_2307_14699.isInterval_admissibleRadii`.
*  (`main.tex` lines 187–199):
  `Papers.arxiv_2307_14699.IsRadialWeight`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.ofBounded`,
  `Papers.arxiv_2307_14699.IsRadialWeight.integral_eq_polar`,
  `Papers.arxiv_2307_14699.IsRadialWeight.set_pos_measure_Ioo`,
  `Papers.arxiv_2307_14699.WeightedBergmanSpace.weightedBergmanNorm_rpow_eq_polar`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2307_14699

/-! ### Disc and Area Helpers -/

section DiscHelpers

/-- The Hardy radial $p$-mean `Complex.DiskHardySpace.radialMean p f r` coincides with
`Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r`. -/
theorem radialMean_eq_circleAverage {p : ℝ} {f : ℂ → ℂ} {r : ℝ} :
    Complex.DiskHardySpace.radialMean p f r = Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap, mul_comm Complex.I (θ : ℂ)]

/-- A holomorphic function on `Metric.ball (0 : ℂ) 1` that does not vanish identically is
nonzero almost everywhere with respect to `Complex.diskAreaMeasure`. -/
theorem analyticOnNhd_ne_zero_ae_diskAreaMeasure {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) : ∀ᵐ z ∂Complex.diskAreaMeasure, f z ≠ 0 := by
  have hcod : ∀ᶠ z in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1), f z ≠ 0 := by
    rcases (hf.analyticOnNhd isOpen_ball).eqOn_zero_or_eventually_ne_zero_of_preconnected
        (convex_ball (0 : ℂ) 1).isPreconnected with h0 | hne'
    · rcases hne with ⟨z₀, hz₀, hfz₀⟩; exact False.elim (hfz₀ (h0 hz₀))
    · exact hne'
  rw [Complex.diskAreaMeasure_def]
  exact (Measure.smul_absolutelyContinuous).ae_le
    (ae_restrict_le_codiscreteWithin isOpen_ball.measurableSet hcod)

/-- Every circle `Metric.sphere (0 : ℂ) r` has zero measure under `Complex.diskAreaMeasure`. -/
theorem diskAreaMeasure_sphere_eq_zero (r : ℝ) :
    Complex.diskAreaMeasure (Metric.sphere (0 : ℂ) r) = 0 := by
  rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply isClosed_sphere.measurableSet,
    measure_mono_null Set.inter_subset_left (Measure.addHaar_sphere volume (0 : ℂ) r), mul_zero]

end DiscHelpers

/-! ### Weight Predicates and Polar Integration -/

section Weights

/-- A weight on the unit disc: a `Complex.diskAreaMeasure`-a.e. strongly measurable function
`w : ℂ → ℝ` that is non-negative on `Metric.ball (0 : ℂ) 1` and has strictly positive Lebesgue
integral. -/
def IsWeight (w : ℂ → ℝ) : Prop :=
  AEStronglyMeasurable w Complex.diskAreaMeasure ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ w z) ∧
    0 < ∫⁻ z, ENNReal.ofReal (w z) ∂Complex.diskAreaMeasure

/-- Definitional expansion of `Papers.arxiv_2307_14699.IsWeight`. -/
theorem isWeight_def (w : ℂ → ℝ) :
    IsWeight w =
      (AEStronglyMeasurable w Complex.diskAreaMeasure ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ w z) ∧
        0 < ∫⁻ z, ENNReal.ofReal (w z) ∂Complex.diskAreaMeasure) := rfl

/-- Characterization of `Papers.arxiv_2307_14699.IsWeight`. -/
theorem isWeight_iff (w : ℂ → ℝ) :
    IsWeight w ↔
      AEStronglyMeasurable w Complex.diskAreaMeasure ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ w z) ∧
        0 < ∫⁻ z, ENNReal.ofReal (w z) ∂Complex.diskAreaMeasure := Iff.rfl

/-- A weight is `AEStronglyMeasurable` with respect to `Complex.diskAreaMeasure`. -/
theorem IsWeight.aestronglyMeasurable {w : ℂ → ℝ} (hw : IsWeight w) :
    AEStronglyMeasurable w Complex.diskAreaMeasure := hw.1

/-- A weight is non-negative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsWeight.nonneg {w : ℂ → ℝ} (hw : IsWeight w) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 ≤ w z := hw.2.1 z hz

/-- A weight is almost everywhere non-negative under `Complex.diskAreaMeasure`. -/
theorem IsWeight.ae_nonneg {w : ℂ → ℝ} (hw : IsWeight w) :
    ∀ᵐ z ∂Complex.diskAreaMeasure, 0 ≤ w z :=
  Complex.ae_mem_ball_diskAreaMeasure.mono fun _ hz ↦ hw.nonneg hz

/-- A weight has strictly positive `ℝ≥0∞` integral over `Complex.diskAreaMeasure`. -/
theorem IsWeight.lintegral_pos {w : ℂ → ℝ} (hw : IsWeight w) :
    0 < ∫⁻ z, ENNReal.ofReal (w z) ∂Complex.diskAreaMeasure := hw.2.2

/-- A weight is not almost everywhere equal to `0` under `Complex.diskAreaMeasure`. -/
theorem IsWeight.not_ae_eq_zero {w : ℂ → ℝ} (hw : IsWeight w) :
    ¬ w =ᵐ[Complex.diskAreaMeasure] 0 := fun h0 ↦
  hw.lintegral_pos.ne' <|
    (lintegral_congr_ae (h0.mono fun _ hz ↦ by simp [hz])).trans lintegral_zero

/-- The positivity set `{z : ℂ | 0 < w z}` of a weight has strictly positive
`Complex.diskAreaMeasure`. -/
theorem IsWeight.pos_measure_setOf_pos {w : ℂ → ℝ} (hw : IsWeight w) :
    0 < Complex.diskAreaMeasure {z : ℂ | 0 < w z} := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ hw.not_ae_eq_zero ?_
  have hle : ∀ᵐ z ∂Complex.diskAreaMeasure, ¬ 0 < w z := by rw [ae_iff]; simpa only [not_not]
  filter_upwards [hw.ae_nonneg, hle] with z hge hnot
  exact le_antisymm (not_lt.mp hnot) hge

/-- The constant function `1` is a weight on the unit disc. -/
theorem isWeight_one : IsWeight (fun _ ↦ 1) :=
  ⟨aestronglyMeasurable_const, fun _ _ ↦ zero_le_one, by simp⟩

/-- An integrable weight on the unit disc: a weight `w` that is integrable against
`Complex.diskAreaMeasure`. -/
def IsIntegrableWeight (w : ℂ → ℝ) : Prop :=
  IsWeight w ∧ Integrable w Complex.diskAreaMeasure

/-- Definitional expansion of `Papers.arxiv_2307_14699.IsIntegrableWeight`. -/
theorem isIntegrableWeight_def (w : ℂ → ℝ) :
    IsIntegrableWeight w = (IsWeight w ∧ Integrable w Complex.diskAreaMeasure) := rfl

/-- Characterization of `Papers.arxiv_2307_14699.IsIntegrableWeight`. -/
theorem isIntegrableWeight_iff (w : ℂ → ℝ) :
    IsIntegrableWeight w ↔ IsWeight w ∧ Integrable w Complex.diskAreaMeasure := Iff.rfl

/-- Every integrable weight is a weight. -/
theorem IsIntegrableWeight.isWeight {w : ℂ → ℝ} (hw : IsIntegrableWeight w) : IsWeight w := hw.1

/-- An integrable weight is integrable against `Complex.diskAreaMeasure`. -/
theorem IsIntegrableWeight.integrable {w : ℂ → ℝ} (hw : IsIntegrableWeight w) :
    Integrable w Complex.diskAreaMeasure := hw.2

/-- An integrable weight has strictly positive Bochner integral against
`Complex.diskAreaMeasure`. -/
theorem IsIntegrableWeight.integral_pos {w : ℂ → ℝ} (hw : IsIntegrableWeight w) :
    0 < ∫ z, w z ∂Complex.diskAreaMeasure := by
  rw [← ENNReal.ofReal_pos, ofReal_integral_eq_lintegral_ofReal hw.integrable hw.isWeight.ae_nonneg]
  exact hw.isWeight.lintegral_pos

/-- The constant function `1` is an integrable weight on the unit disc. -/
theorem isIntegrableWeight_one : IsIntegrableWeight (fun _ ↦ 1) :=
  ⟨isWeight_one, integrable_const 1⟩

/-- A radial weight on the unit disc: an integrable weight satisfying `w z = w (‖z‖ : ℂ)` on
`Metric.ball (0 : ℂ) 1`. -/
def IsRadialWeight (w : ℂ → ℝ) : Prop :=
  IsIntegrableWeight w ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, w z = w (‖z‖ : ℂ)

/-- Definitional expansion of `Papers.arxiv_2307_14699.IsRadialWeight`. -/
theorem isRadialWeight_def (w : ℂ → ℝ) :
    IsRadialWeight w =
      (IsIntegrableWeight w ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, w z = w (‖z‖ : ℂ)) := rfl

/-- Characterization of `Papers.arxiv_2307_14699.IsRadialWeight`. -/
theorem isRadialWeight_iff (w : ℂ → ℝ) :
    IsRadialWeight w ↔
      IsIntegrableWeight w ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, w z = w (‖z‖ : ℂ) := Iff.rfl

/-- Every radial weight is an integrable weight. -/
theorem IsRadialWeight.isIntegrableWeight {w : ℂ → ℝ} (hw : IsRadialWeight w) :
    IsIntegrableWeight w := hw.1

/-- Every radial weight is a weight. -/
theorem IsRadialWeight.isWeight {w : ℂ → ℝ} (hw : IsRadialWeight w) : IsWeight w := hw.1.isWeight

/-- A radial weight satisfies `w z = w (‖z‖ : ℂ)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsRadialWeight.radial {w : ℂ → ℝ} (hw : IsRadialWeight w) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : w z = w (‖z‖ : ℂ) := hw.2 z hz

/-- The constant function `1` is a radial weight on the unit disc. -/
theorem isRadialWeight_one : IsRadialWeight (fun _ ↦ 1) :=
  ⟨isIntegrableWeight_one, fun _ _ ↦ rfl⟩

private lemma IsRadialWeight.circleAverage_eq {w : ℂ → ℝ} (hw : IsRadialWeight w)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage w 0 r = w (r : ℂ) := by
  have hcongr : Real.circleAverage w 0 r = Real.circleAverage (fun _ ↦ w (r : ℂ)) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hnorm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
    have hball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm]; exact hr1
    rw [hw.radial hball, hnorm]
  rw [hcongr, Real.circleAverage_const]

/-- For a radial weight `w`, the radial profile `r ↦ 2 * r * w (r : ℂ)` is integrable on
`Set.Ioo (0 : ℝ) 1`. -/
theorem IsRadialWeight.integrableOn_mul_radial {w : ℂ → ℝ} (hw : IsRadialWeight w) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * w (r : ℂ)) (Set.Ioo (0 : ℝ) 1) volume := by
  refine (Complex.integrableOn_radial_circleAverage hw.isIntegrableWeight.integrable).congr_fun
    (fun r hr ↦ ?_) measurableSet_Ioo
  dsimp only; rw [hw.circleAverage_eq hr.1 hr.2]

/-- For a radial weight `w`, `r ↦ w (r : ℂ)` is `AEStronglyMeasurable` on `(0, 1)`. -/
theorem IsRadialWeight.aestronglyMeasurable_radial {w : ℂ → ℝ} (hw : IsRadialWeight w) :
    AEStronglyMeasurable (fun r : ℝ ↦ w (r : ℂ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmul : AEStronglyMeasurable (fun r : ℝ ↦ (2 * r)⁻¹ * (2 * r * w (r : ℂ)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((continuous_const.mul continuous_id).measurable.inv).aestronglyMeasurable.mul
      hw.integrableOn_mul_radial.aestronglyMeasurable
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [← mul_assoc, inv_mul_cancel₀ (by linarith [hr.1] : 2 * r ≠ 0), one_mul]

/-- Polar integration formula for a radial weight `w`:
`∫ z, w z ∂Complex.diskAreaMeasure = ∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * w (r : ℂ)`. -/
theorem IsRadialWeight.integral_eq_polar {w : ℂ → ℝ} (hw : IsRadialWeight w) :
    ∫ z, w z ∂Complex.diskAreaMeasure = ∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * w (r : ℂ) := by
  rw [Complex.integral_diskAreaMeasure_eq_integral_circleAverage_real
    hw.isIntegrableWeight.integrable]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hw.circleAverage_eq hr.1 hr.2]

/-- For a radial weight `w`, the positivity locus `{r ∈ Set.Ioo (0 : ℝ) 1 | 0 < w (r : ℂ)}` has
strictly positive Lebesgue measure. -/
theorem IsRadialWeight.set_pos_measure_Ioo {w : ℂ → ℝ} (hw : IsRadialWeight w) :
    0 < volume {r ∈ Set.Ioo (0 : ℝ) 1 | 0 < w (r : ℂ)} := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ hw.isIntegrableWeight.integral_pos.ne' ?_
  have hrestrict : (volume.restrict (Set.Ioo (0 : ℝ) 1)) {r : ℝ | 0 < w (r : ℂ)} = 0 := by
    rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]; exact h0
  have hle : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ¬ 0 < w (r : ℂ) := by
    rw [ae_iff]; simpa only [not_not] using hrestrict
  have hae0 : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 2 * r * w (r : ℂ) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hle] with r hr hnot
    have hrball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    rw [le_antisymm (not_lt.mp hnot) (hw.isWeight.nonneg hrball), mul_zero]
  rw [hw.integral_eq_polar, integral_eq_zero_of_ae hae0]

/-- For a radial weight `w`, `∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ) → 0` as `c → 0⁺`. -/
theorem IsRadialWeight.tendsto_integral_Ioo_zero {w : ℂ → ℝ} (hw : IsRadialWeight w) :
    Tendsto (fun c : ℝ ↦ ∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hle : ∀ c : ℝ, μ (Set.Ioo (0 : ℝ) c) ≤ ENNReal.ofReal c := fun c ↦
    (Measure.restrict_le_self (Set.Ioo (0 : ℝ) c)).trans_eq (by simp [Real.volume_Ioo])
  have htend : Tendsto (fun c : ℝ ↦ ENNReal.ofReal c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmeas : Tendsto (μ ∘ fun c : ℝ ↦ Set.Ioo (0 : ℝ) c) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ bot_le) hle
  refine (hw.integrableOn_mul_radial.integrable.tendsto_setIntegral_nhds_zero hmeas).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
  rw [Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hc.2.le)]

end Weights

/-! ### Weighted Bergman Spaces `WeightedBergmanSpace p w` -/

/-- The weighted Bergman space $A^p_w(\mathbb{D})$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) for which
`z ↦ ‖f z‖ ^ p * w z` is integrable with respect to `Complex.diskAreaMeasure`. -/
structure WeightedBergmanSpace (p : ℝ) (w : ℂ → ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- Weighted `L^p` integrability against `Complex.diskAreaMeasure`. -/
  integrable_rpow_mul' :
    Integrable (fun z ↦ ‖toFun z‖ ^ p * w z) Complex.diskAreaMeasure
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0

namespace WeightedBergmanSpace

section BasicAPI

variable {p : ℝ} {w : ℂ → ℝ}

/-- `FunLike` instance viewing an element of `WeightedBergmanSpace p w` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (WeightedBergmanSpace p w) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ Metric.ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hi, h0⟩ : WeightedBergmanSpace p w) z = f z := rfl

/-- Every element of `WeightedBergmanSpace p w` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeightedBergmanSpace p w) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := f.differentiableOn'

/-- Every element of `WeightedBergmanSpace p w` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeightedBergmanSpace p w) :
    ContinuousOn f (Metric.ball (0 : ℂ) 1) := f.differentiableOn.continuousOn

/-- Every element of `WeightedBergmanSpace p w` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : WeightedBergmanSpace p w) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `WeightedBergmanSpace p w` satisfies
`Integrable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure`. -/
theorem integrable_rpow_mul (f : WeightedBergmanSpace p w) :
    Integrable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure := f.integrable_rpow_mul'

/-- Every element of `WeightedBergmanSpace p w` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : WeightedBergmanSpace p w) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `WeightedBergmanSpace p w` are equal iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : WeightedBergmanSpace p w}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `WeightedBergmanSpace p w` from any holomorphic function on
`Metric.ball (0 : ℂ) 1` whose weighted `p`-th power is integrable against
`Complex.diskAreaMeasure`, extending by `0` outside the disc. -/
def mkOfDifferentiableOn (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure) :
    WeightedBergmanSpace p w where
  toFun := (Metric.ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ Set.indicator_of_mem hz f
  integrable_rpow_mul' :=
    hi.congr <| Complex.ae_mem_ball_diskAreaMeasure.mono fun _ hz ↦ by
      simp only [Set.indicator_of_mem hz]
  eq_zero_of_notMem' _ hz := Set.indicator_of_notMem hz f

/-- Definitional expansion of `WeightedBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure) (z : ℂ) :
    mkOfDifferentiableOn p w f hf hi z = (Metric.ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p w f hf hi z = f z := Set.indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p w f hf hi z = 0 := Set.indicator_of_notMem hz f

end BasicAPI

section AlgebraicInstances

variable {p : ℝ} {w : ℂ → ℝ}

/-- Pointwise negation on `WeightedBergmanSpace p w`. -/
instance instNeg : Neg (WeightedBergmanSpace p w) where
  neg f := ⟨-f, f.differentiableOn.neg,
    f.integrable_rpow_mul.congr (Eventually.of_forall fun z ↦ by simp),
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `WeightedBergmanSpace p w`. -/
instance instSMulComplex : SMul ℂ (WeightedBergmanSpace p w) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
    (f.integrable_rpow_mul.const_mul (‖c‖ ^ p)).congr (Eventually.of_forall fun z ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.mul_rpow (norm_nonneg c) (norm_nonneg (f z)), mul_assoc]),
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `WeightedBergmanSpace p w`. -/
instance instSMulReal : SMul ℝ (WeightedBergmanSpace p w) where
  smul r f := ⟨r • (f : ℂ → ℂ),
    by simpa [Complex.real_smul] using f.differentiableOn.const_smul (r : ℂ),
    (f.integrable_rpow_mul.const_mul (‖(r : ℂ)‖ ^ p)).congr (Eventually.of_forall fun z ↦ by
      simp only [Pi.smul_apply, Complex.real_smul, norm_mul,
        Real.mul_rpow (norm_nonneg (r : ℂ)) (norm_nonneg (f z)), mul_assoc]),
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem neg_apply (f : WeightedBergmanSpace p w) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =]
theorem smul_apply (c : ℂ) (f : WeightedBergmanSpace p w) (z : ℂ) : (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : WeightedBergmanSpace p w) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := by change r • f z = _; rw [Complex.real_smul]

section PosExponent

variable [Fact (0 < p)]

/-- Sum of two elements of `WeightedBergmanSpace p w` satisfies weighted `L^p` integrability when
`0 < p`. -/
theorem integrable_rpow_add_mul (f g : WeightedBergmanSpace p w) :
    Integrable (fun z ↦ ‖f z + g z‖ ^ p * w z) Complex.diskAreaMeasure := by
  have hp0 : 0 < p := Fact.out
  by_cases hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0
  · have hfae : ∀ᵐ z ∂Complex.diskAreaMeasure, f z ≠ 0 :=
      analyticOnNhd_ne_zero_ae_diskAreaMeasure f.differentiableOn hne
    have hf_meas : AEStronglyMeasurable (fun z ↦ (‖f z‖ ^ p)⁻¹) Complex.diskAreaMeasure :=
      ((continuous_norm.measurable.pow_const p).inv.comp_aemeasurable
        (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
          f.continuousOn).aemeasurable).aestronglyMeasurable
    have hw_meas : AEStronglyMeasurable w Complex.diskAreaMeasure := by
      refine (hf_meas.mul f.integrable_rpow_mul.aestronglyMeasurable).congr ?_
      filter_upwards [hfae] with z hfz
      have hpos : 0 < ‖f z‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p
      simp only [Pi.mul_apply]
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hfg_meas : AEStronglyMeasurable (fun z ↦ ‖f z + g z‖ ^ p * w z) Complex.diskAreaMeasure :=
      (((continuous_norm.measurable.pow_const p).comp_aemeasurable
        (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
          (f.continuousOn.add g.continuousOn)).aemeasurable).aestronglyMeasurable).mul hw_meas
    refine ((f.integrable_rpow_mul.norm.add g.integrable_rpow_mul.norm).const_mul
      ((2 : ℝ) ^ p)).mono' hfg_meas (Eventually.of_forall fun z ↦ ?_)
    have hrpow : (max ‖f z‖ ‖g z‖) ^ p ≤ ‖f z‖ ^ p + ‖g z‖ ^ p := by
      rcases le_total ‖f z‖ ‖g z‖ with hfg | hfg
      · rw [max_eq_right hfg]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p)
      · rw [max_eq_left hfg]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p)
    have hle : ‖f z + g z‖ ^ p ≤ (2 : ℝ) ^ p * (‖f z‖ ^ p + ‖g z‖ ^ p) := by
      have hmax : ‖f z + g z‖ ≤ 2 * max ‖f z‖ ‖g z‖ :=
        (norm_add_le _ _).trans (by linarith [le_max_left ‖f z‖ ‖g z‖, le_max_right ‖f z‖ ‖g z‖])
      calc ‖f z + g z‖ ^ p
          ≤ (2 * max ‖f z‖ ‖g z‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hmax hp0.le
        _ = (2 : ℝ) ^ p * (max ‖f z‖ ‖g z‖) ^ p :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
        _ ≤ (2 : ℝ) ^ p * (‖f z‖ ^ p + ‖g z‖ ^ p) :=
            mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg zero_le_two p)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    calc ‖f z + g z‖ ^ p * ‖w z‖
        ≤ ((2 : ℝ) ^ p * (‖f z‖ ^ p + ‖g z‖ ^ p)) * ‖w z‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (2 : ℝ) ^ p * (‖‖f z‖ ^ p * w z‖ + ‖‖g z‖ ^ p * w z‖) := by
          simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; ring
  · push Not at hne
    exact g.integrable_rpow_mul.congr <|
      Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by simp [hne z hz]

/-- Zero element of `WeightedBergmanSpace p w` when `0 < p`. -/
instance instZero : Zero (WeightedBergmanSpace p w) where
  zero := ⟨0, differentiableOn_const 0, by
    have hp0 : (0 : ℝ) < p := Fact.out; simp [Real.zero_rpow hp0.ne'], fun _ _ ↦ rfl⟩

/-- Addition on `WeightedBergmanSpace p w` when `0 < p`. -/
instance instAdd : Add (WeightedBergmanSpace p w) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, integrable_rpow_add_mul f g,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Subtraction on `WeightedBergmanSpace p w` when `0 < p`. -/
instance instSub : Sub (WeightedBergmanSpace p w) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, by
    simpa [sub_eq_add_neg] using integrable_rpow_add_mul f (-g),
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedBergmanSpace p w) z = 0 := rfl

@[simp, grind =]
theorem add_apply (f g : WeightedBergmanSpace p w) (z : ℂ) : (f + g) z = f z + g z := rfl

@[simp, grind =]
theorem sub_apply (f g : WeightedBergmanSpace p w) (z : ℂ) : (f - g) z = f z - g z := rfl

/-- `AddCommGroup` structure on `WeightedBergmanSpace p w` when `0 < p`. -/
instance instAddCommGroup : AddCommGroup (WeightedBergmanSpace p w) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Complex `Module` structure on `WeightedBergmanSpace p w` when `0 < p`. -/
instance instModuleComplex : Module ℂ (WeightedBergmanSpace p w) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `WeightedBergmanSpace p w` when `0 < p`. -/
instance instModuleReal : Module ℝ (WeightedBergmanSpace p w) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → WeightedBergmanSpace p w` when `0 < p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedBergmanSpace p w) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

end PosExponent

end AlgebraicInstances

/-! ### Constructors, Constant Membership, Monomials, and Equivalence with `DiskBergmanSpace` -/

section Constructors

/-- Constant function `z ↦ c` on `Metric.ball (0 : ℂ) 1` as an element of
`WeightedBergmanSpace p w` for any integrable weight `w`. -/
def const (p : ℝ) (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (c : ℂ) :
    WeightedBergmanSpace p w :=
  mkOfDifferentiableOn p w (fun _ ↦ c) (differentiableOn_const c) <|
    (hw.integrable.const_mul (‖c‖ ^ p)).congr (Eventually.of_forall fun _ ↦ rfl)

/-- Definitional expansion of `WeightedBergmanSpace.const`. -/
theorem const_def (p : ℝ) (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (c : ℂ) (z : ℂ) :
    const p w hw c z = (Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ c) z := rfl

@[simp, grind =]
theorem const_apply_of_mem (p : ℝ) (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (c : ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : const p w hw c z = c :=
  mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `const` vanishes. -/
@[grind =]
theorem const_apply_of_notMem (p : ℝ) (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (c : ℂ)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : const p w hw c z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz

/-- For a weight `w`, the constant function `1` belongs to `WeightedBergmanSpace p w` if and
only if `w` is integrable against `Complex.diskAreaMeasure`. -/
theorem const_mem_iff_integrable (p : ℝ) {w : ℂ → ℝ} (hw : IsWeight w) :
    (∃ f : WeightedBergmanSpace p w, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 1) ↔
      Integrable w Complex.diskAreaMeasure := by
  constructor
  · rintro ⟨f, hf⟩
    exact f.integrable_rpow_mul.congr <| Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      simp [hf z hz]
  · intro hint
    exact ⟨const p w ⟨hw, hint⟩ 1, fun _ hz ↦ const_apply_of_mem p w ⟨hw, hint⟩ 1 hz⟩

/-- Any bounded holomorphic function on `Metric.ball (0 : ℂ) 1` belongs to
`WeightedBergmanSpace p w` when `0 < p` and `w` is an integrable weight. -/
def ofBounded (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {C : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) : WeightedBergmanSpace p w :=
  mkOfDifferentiableOn p w f hf <| by
    have hp0 : (0 : ℝ) < p := Fact.out
    have hmeas : AEStronglyMeasurable (fun z ↦ ‖f z‖ ^ p * w z) Complex.diskAreaMeasure :=
      (((continuous_norm.measurable.pow_const p).comp_aemeasurable
        (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
          hf.continuousOn).aemeasurable).aestronglyMeasurable).mul
        hw.isWeight.aestronglyMeasurable
    refine (hw.integrable.const_mul ((max C 0) ^ p)).mono' hmeas ?_
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    have hw_nn : 0 ≤ w z := hw.isWeight.nonneg hz
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      Real.norm_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) ((hb z hz).trans (le_max_left _ _)) hp0.le) hw_nn

/-- Definitional expansion of `WeightedBergmanSpace.ofBounded`. -/
theorem ofBounded_def (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {C : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) (z : ℂ) :
    ofBounded p w hw f hf hb z = (Metric.ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem ofBounded_apply_of_mem (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {C : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofBounded p w hw f hf hb z = f z := mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `ofBounded` vanishes. -/
@[grind =]
theorem ofBounded_apply_of_notMem (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {C : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofBounded p w hw f hf hb z = 0 := mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz

/-- The monomial `z ↦ z ^ n` in `WeightedBergmanSpace p w` when `0 < p` and `w` is an integrable
weight. -/
def monomial (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (n : ℕ) :
    WeightedBergmanSpace p w :=
  ofBounded p w hw (fun z ↦ z ^ n) (differentiableOn_pow n) (C := 1) fun z hz ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le

/-- Definitional expansion of `WeightedBergmanSpace.monomial`. -/
theorem monomial_def (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w) (n : ℕ)
    (z : ℂ) :
    monomial p w hw n z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := rfl

@[simp, grind =]
theorem monomial_apply_of_mem (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w)
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial p w hw n z = z ^ n :=
  ofBounded_apply_of_mem _ _ _ _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `monomial` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (p : ℝ) [Fact (0 < p)] (w : ℂ → ℝ) (hw : IsIntegrableWeight w)
    (n : ℕ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial p w hw n z = 0 :=
  ofBounded_apply_of_notMem _ _ _ _ _ _ hz

/-- When `0 < p` and `w` is an integrable weight, `WeightedBergmanSpace p w` is nontrivial. -/
theorem nontrivial {p : ℝ} {w : ℂ → ℝ} [Fact (0 < p)] (hw : IsIntegrableWeight w) :
    Nontrivial (WeightedBergmanSpace p w) :=
  ⟨⟨const p w hw 1, 0, fun h ↦ by
    simpa [mem_ball_self zero_lt_one] using congrArg (fun f : WeightedBergmanSpace p w ↦ f 0) h⟩⟩

/-- When `0 < p` and `[Fact (IsIntegrableWeight w)]`, `WeightedBergmanSpace p w` is nontrivial. -/
instance instNontrivial (p : ℝ) (w : ℂ → ℝ) [Fact (0 < p)] [hw : Fact (IsIntegrableWeight w)] :
    Nontrivial (WeightedBergmanSpace p w) := nontrivial hw.out

/-- Low-priority bridge deriving `Fact (0 < p)` from `Fact (1 ≤ p)`. -/
scoped instance (priority := low) instFactZeroLtOfFactOneLe (p : ℝ) [Fact (1 ≤ p)] :
    Fact (0 < p) :=
  ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩

/-- Canonical `ℂ`-linear equivalence between `WeightedBergmanSpace p (fun _ ↦ 1)` and
`Complex.DiskBergmanSpace p` when `1 ≤ p`. -/
def equivDiskBergmanSpace (p : ℝ) [Fact (1 ≤ p)] :
    WeightedBergmanSpace p (fun _ ↦ 1) ≃ₗ[ℂ] Complex.DiskBergmanSpace p where
  toFun f := ⟨f, f.differentiableOn, by
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
    exact (integrable_norm_rpow_iff
      (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn f.continuousOn)
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hp0.le, mul_one] using f.integrable_rpow_mul),
    fun _ hz ↦ f.apply_of_notMem hz⟩
  invFun g := ⟨g, g.differentiableOn, by
    simpa only [mul_one] using g.integrable_norm_rpow, fun _ hz ↦ g.apply_of_notMem hz⟩
  left_inv _ := by ext z _; rfl
  right_inv _ := by ext z _; rfl
  map_add' _ _ := by ext z _; rfl
  map_smul' _ _ := by ext z _; rfl

@[simp, grind =] theorem equivDiskBergmanSpace_apply (p : ℝ) [Fact (1 ≤ p)]
    (f : WeightedBergmanSpace p (fun _ ↦ 1)) (z : ℂ) : equivDiskBergmanSpace p f z = f z := rfl

@[simp, grind =] theorem equivDiskBergmanSpace_symm_apply (p : ℝ) [Fact (1 ≤ p)]
    (g : Complex.DiskBergmanSpace p) (z : ℂ) : (equivDiskBergmanSpace p).symm g z = g z := rfl

end Constructors

/-! ### Weighted Bergman Norm and Polar Partial Integrals -/

section NormAndPolar

variable {p : ℝ} {w : ℂ → ℝ}

/-- The weighted Bergman quasi-norm $\|f\|_{p,w} = (\int_{\mathbb{D}} |f|^p w \, \mathrm{d}A)^{1/p}$
on `WeightedBergmanSpace p w`. -/
def weightedBergmanNorm (f : WeightedBergmanSpace p w) : ℝ :=
  (∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure) ^ (1 / p)

/-- Definitional expansion of `WeightedBergmanSpace.weightedBergmanNorm`. -/
theorem weightedBergmanNorm_def (f : WeightedBergmanSpace p w) :
    weightedBergmanNorm f = (∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure) ^ (1 / p) := rfl

private lemma integral_rpow_mul_nonneg (hw : IsWeight w) (f : WeightedBergmanSpace p w) :
    0 ≤ ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure :=
  integral_nonneg_of_ae <| hw.ae_nonneg.mono fun _ hz ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hz

/-- Non-negativity of `weightedBergmanNorm` for any weight `w`. -/
theorem weightedBergmanNorm_nonneg (hw : IsWeight w) (f : WeightedBergmanSpace p w) :
    0 ≤ weightedBergmanNorm f := Real.rpow_nonneg (integral_rpow_mul_nonneg hw f) _

/-- The `p`-th power of `weightedBergmanNorm f` equals
`∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure` when `0 < p` and `w` is a weight. -/
theorem weightedBergmanNorm_rpow_eq_integral (hp : 0 < p) (hw : IsWeight w)
    (f : WeightedBergmanSpace p w) :
    weightedBergmanNorm f ^ p = ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
  rw [weightedBergmanNorm_def, ← Real.rpow_mul (integral_rpow_mul_nonneg hw f),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Comparison of `weightedBergmanNorm` reduces to comparison of area integrals when `0 < p` and
`w` is a weight. -/
theorem weightedBergmanNorm_le_iff_integral_le (hp : 0 < p) (hw : IsWeight w)
    (f g : WeightedBergmanSpace p w) :
    weightedBergmanNorm f ≤ weightedBergmanNorm g ↔
      ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure ≤
        ∫ z, ‖g z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
  rw [weightedBergmanNorm_def, weightedBergmanNorm_def]
  exact Real.rpow_le_rpow_iff (integral_rpow_mul_nonneg hw f)
    (integral_rpow_mul_nonneg hw g) (one_div_pos.mpr hp)

/-- Positive homogeneity of `weightedBergmanNorm` under complex scalar multiplication. -/
theorem weightedBergmanNorm_smul [Fact (0 < p)] (hw : IsWeight w) (c : ℂ)
    (f : WeightedBergmanSpace p w) : weightedBergmanNorm (c • f) = ‖c‖ * weightedBergmanNorm f := by
  have hp0 : (0 : ℝ) < p := Fact.out
  rw [weightedBergmanNorm_def, weightedBergmanNorm_def]
  have hint : ∫ z, ‖(c • f) z‖ ^ p * w z ∂Complex.diskAreaMeasure =
      ‖c‖ ^ p * ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_apply, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (f z)), mul_assoc]
  rw [hint, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) (integral_rpow_mul_nonneg hw f),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Definiteness of `weightedBergmanNorm`: for `0 < p` and a weight `w`,
`weightedBergmanNorm f = 0 ↔ f = 0`. -/
theorem weightedBergmanNorm_eq_zero_iff [Fact (0 < p)] (hw : IsWeight w)
    (f : WeightedBergmanSpace p w) : weightedBergmanNorm f = 0 ↔ f = 0 := by
  have hp0 : (0 : ℝ) < p := Fact.out
  constructor
  · intro h0
    have hint0 : ∫ z, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure = 0 := by
      rw [← weightedBergmanNorm_rpow_eq_integral hp0 hw f, h0, Real.zero_rpow hp0.ne']
    have hae0 : (fun z ↦ ‖f z‖ ^ p * w z) =ᵐ[Complex.diskAreaMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (hw.ae_nonneg.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hz)
        f.integrable_rpow_mul).mp hint0
    by_contra hne
    have hpt : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (ext fun z hz ↦ hall z hz)
    refine hw.not_ae_eq_zero ?_
    filter_upwards [hae0, analyticOnNhd_ne_zero_ae_diskAreaMeasure f.differentiableOn hpt] with
      z hmul hfz
    exact (mul_eq_zero.mp hmul).resolve_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p).ne'
  · rintro rfl
    rw [weightedBergmanNorm_def]
    have h0 : ∫ z, ‖(0 : WeightedBergmanSpace p w) z‖ ^ p * w z ∂Complex.diskAreaMeasure = 0 := by
      simp [Real.zero_rpow hp0.ne']
    rw [h0, Real.zero_rpow (one_div_pos.mpr hp0).ne']

/-- For `w = fun _ ↦ 1` and `1 ≤ p`, `weightedBergmanNorm f` coincides with the canonical norm on
`Complex.DiskBergmanSpace p` under `equivDiskBergmanSpace`. -/
theorem weightedBergmanNorm_eq_diskBergmanSpace_norm {p : ℝ} [Fact (1 ≤ p)]
    (f : WeightedBergmanSpace p (fun _ ↦ 1)) :
    weightedBergmanNorm f = ‖equivDiskBergmanSpace p f‖ := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hpow : weightedBergmanNorm f ^ p = ‖equivDiskBergmanSpace p f‖ ^ p := by
    rw [weightedBergmanNorm_rpow_eq_integral hp0 isWeight_one f,
      Complex.DiskBergmanSpace.norm_rpow_eq_integral]
    simp only [mul_one, equivDiskBergmanSpace_apply]
  exact Real.rpow_left_injOn hp0.ne' (weightedBergmanNorm_nonneg isWeight_one f) (norm_nonneg _)
    hpow

private lemma circleAverage_norm_rpow_mul_radial {p : ℝ} {w : ℂ → ℝ} (hw : IsRadialWeight w)
    (f : WeightedBergmanSpace p w) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p * w z) 0 r =
      w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  have hcongr : Real.circleAverage (fun z ↦ ‖f z‖ ^ p * w z) 0 r =
      Real.circleAverage (fun z ↦ w (r : ℂ) • (‖f z‖ ^ p)) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hnorm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
    have hball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hr1
    rw [hw.radial hball, hnorm, smul_eq_mul, mul_comm]
  rw [hcongr, ← smul_eq_mul, ← Real.circleAverage_smul]
  rfl

/-- For a radial weight `w` and `f : WeightedBergmanSpace p w`, the weighted radial mean
`r ↦ 2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r` is integrable on
`Set.Ioo (0 : ℝ) 1`. -/
theorem integrableOn_radial_mul_circleAverage (hw : IsRadialWeight w)
    (f : WeightedBergmanSpace p w) :
    IntegrableOn
      (fun r : ℝ ↦ 2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
      (Set.Ioo (0 : ℝ) 1) volume := by
  refine (Complex.integrableOn_radial_circleAverage f.integrable_rpow_mul).congr_fun
    (fun r hr ↦ ?_) measurableSet_Ioo
  dsimp only; rw [circleAverage_norm_rpow_mul_radial hw f hr.1 hr.2]; ring

/-- Polar integration formula on `Metric.ball (0 : ℂ) c` (`c ≤ 1`) for a radial weight `w`. -/
theorem setIntegral_ball_eq_polar (hw : IsRadialWeight w) (f : WeightedBergmanSpace p w)
    {c : ℝ} (hc : c ≤ 1) :
    ∫ z in Metric.ball (0 : ℂ) c, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure =
      ∫ r in Set.Ioo (0 : ℝ) c,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  have hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p * w z) (Metric.ball (0 : ℂ) c) volume :=
    (Complex.integrable_diskAreaMeasure_iff.mp f.integrable_rpow_mul).mono_set
      (Metric.ball_subset_ball hc)
  rw [Complex.setIntegral_ball_diskAreaMeasure_eq_circleAverage hc hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [smul_eq_mul, circleAverage_norm_rpow_mul_radial hw f hr.1 (hr.2.trans_le hc)]; ring

private lemma ae_eq_ball_closedBall (c : ℝ) :
    Metric.ball (0 : ℂ) c =ᵐ[Complex.diskAreaMeasure] Metric.closedBall (0 : ℂ) c := by
  rw [← measure_symmDiff_eq_zero_iff, symmDiff_of_le Metric.ball_subset_closedBall,
    Metric.closedBall_sdiff_ball, diskAreaMeasure_sphere_eq_zero c]

private lemma setIntegral_ball_add_annulus_eq_ball (f : WeightedBergmanSpace p w)
    {c : ℝ} (hc : c < 1) :
    (∫ z in Metric.ball (0 : ℂ) c, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure) +
      ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
        ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure =
      ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
  have hunion : Metric.closedBall (0 : ℂ) c ∪
      (Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c) = Metric.ball (0 : ℂ) 1 :=
    Set.union_sdiff_cancel (Metric.closedBall_subset_ball hc)
  rw [setIntegral_congr_set (ae_eq_ball_closedBall c),
    ← setIntegral_union disjoint_sdiff_self_right
      (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)
      f.integrable_rpow_mul.integrableOn f.integrable_rpow_mul.integrableOn, hunion]

private lemma ae_eq_ball_univ :
    Metric.ball (0 : ℂ) 1 =ᵐ[Complex.diskAreaMeasure] Set.univ :=
  ae_eq_univ.mpr Complex.ae_mem_ball_diskAreaMeasure

/-- Polar formula for `weightedBergmanNorm f ^ p` when `0 < p` and `w` is a radial weight. -/
theorem weightedBergmanNorm_rpow_eq_polar (hp : 0 < p) (hw : IsRadialWeight w)
    (f : WeightedBergmanSpace p w) :
    weightedBergmanNorm f ^ p =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  rw [weightedBergmanNorm_rpow_eq_integral hp hw.isWeight, ← setIntegral_univ,
    ← setIntegral_congr_set ae_eq_ball_univ]
  exact setIntegral_ball_eq_polar hw f le_rfl

/-- Splitting the weighted `L^p` integral over `Metric.ball (0 : ℂ) c` and the annulus
`Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c` for `c < 1`. -/
theorem setIntegral_ball_add_annulus_eq (hp : 0 < p) (hw : IsWeight w)
    (f : WeightedBergmanSpace p w) {c : ℝ} (hc : c < 1) :
    ∫ z in Metric.ball (0 : ℂ) c, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure +
      ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
        ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure =
      weightedBergmanNorm f ^ p := by
  rw [setIntegral_ball_add_annulus_eq_ball f hc,
    setIntegral_congr_set ae_eq_ball_univ, setIntegral_univ,
    weightedBergmanNorm_rpow_eq_integral hp hw]

/-- Polar integration formula on the annulus `Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c`
for `0 ≤ c ≤ 1` and a radial weight `w`. -/
theorem setIntegral_annulus_eq_polar (hw : IsRadialWeight w) (f : WeightedBergmanSpace p w)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
        ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure =
      ∫ r in Set.Ioo c 1,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  rcases hc1.eq_or_lt with rfl | hlt
  · simp [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall]
  · have hsplit_disk := setIntegral_ball_add_annulus_eq_ball f hlt
    have hIoo_ae : Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1 =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
      have hsub : Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
        Set.union_subset (Set.Ioo_subset_Ioo_right hlt.le) (Set.Ioo_subset_Ioo_left hc0)
      rw [← measure_symmDiff_eq_zero_iff, symmDiff_of_le hsub]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton c)
      rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
      rw [Set.mem_union, not_or] at hnot; simp only [Set.mem_Ioo, not_and, not_lt] at hnot
      exact le_antisymm (not_lt.mp fun hltc ↦ (hnot.2 hltc).not_gt hx1) (hnot.1 hx0)
    have hsplit_rad :
        (∫ r in Set.Ioo (0 : ℝ) c,
            2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) +
          ∫ r in Set.Ioo c 1,
            2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r =
          ∫ r in Set.Ioo (0 : ℝ) 1,
            2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
      have hint_rad := integrableOn_radial_mul_circleAverage hw f
      rw [← setIntegral_union (Set.disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1])
        measurableSet_Ioo (hint_rad.mono_set (Set.Ioo_subset_Ioo_right hlt.le))
        (hint_rad.mono_set (Set.Ioo_subset_Ioo_left hc0)), setIntegral_congr_set hIoo_ae]
    rw [setIntegral_ball_eq_polar hw f hlt.le, setIntegral_ball_eq_polar hw f le_rfl] at hsplit_disk
    linarith

end NormAndPolar

end WeightedBergmanSpace

/-! ### Korenblum Domination Principle and Korenblum Radius -/

section Korenblum

/-- A radius `c ∈ (0, 1)` is admissible for `WeightedBergmanSpace p w` if whenever `f, g` satisfy
`‖f z‖ ≤ ‖g z‖` for all `z` with `c ≤ ‖z‖ < 1`, we have
`weightedBergmanNorm f ≤ weightedBergmanNorm g`. -/
def IsAdmissibleRadius (p : ℝ) (w : ℂ → ℝ) (c : ℝ) : Prop :=
  c ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ f g : WeightedBergmanSpace p w,
      (∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖) →
        WeightedBergmanSpace.weightedBergmanNorm f ≤ WeightedBergmanSpace.weightedBergmanNorm g

/-- Characterization of `Papers.arxiv_2307_14699.IsAdmissibleRadius`. -/
theorem isAdmissibleRadius_iff (p : ℝ) (w : ℂ → ℝ) (c : ℝ) :
    IsAdmissibleRadius p w c ↔
      c ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ f g : WeightedBergmanSpace p w,
          (∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖) →
            WeightedBergmanSpace.weightedBergmanNorm f ≤
              WeightedBergmanSpace.weightedBergmanNorm g := Iff.rfl

/-- The Korenblum domination principle holds for `WeightedBergmanSpace p w` if there exists at
least one admissible radius `c ∈ (0, 1)`. -/
def HoldsKorenblumPrinciple (p : ℝ) (w : ℂ → ℝ) : Prop :=
  ∃ c : ℝ, IsAdmissibleRadius p w c

/-- Characterization of `Papers.arxiv_2307_14699.HoldsKorenblumPrinciple`. -/
theorem holdsKorenblumPrinciple_iff (p : ℝ) (w : ℂ → ℝ) :
    HoldsKorenblumPrinciple p w ↔ ∃ c : ℝ, IsAdmissibleRadius p w c := Iff.rfl

/-- The Korenblum radius `c(p)` of `WeightedBergmanSpace p w`, defined as the supremum of all
admissible radii (and equal to `0` if none exist). -/
def korenblumRadius (p : ℝ) (w : ℂ → ℝ) : ℝ := sSup {c : ℝ | IsAdmissibleRadius p w c}

/-- Definitional expansion of `Papers.arxiv_2307_14699.korenblumRadius`. -/
theorem korenblumRadius_def (p : ℝ) (w : ℂ → ℝ) :
    korenblumRadius p w = sSup {c : ℝ | IsAdmissibleRadius p w c} := rfl

/-- Any positive value smaller than or equal to an admissible radius is also admissible. -/
theorem isAdmissibleRadius_of_le {p : ℝ} {w : ℂ → ℝ} {c c' : ℝ}
    (hc : IsAdmissibleRadius p w c) (hc'0 : 0 < c') (hc'c : c' ≤ c) :
    IsAdmissibleRadius p w c' :=
  ⟨⟨hc'0, hc'c.trans_lt hc.1.2⟩, fun f g hfg ↦ hc.2 f g fun z hcz hz1 ↦ hfg z (hc'c.trans hcz) hz1⟩

/-- The set of admissible radii for `WeightedBergmanSpace p w` is order-connected (an interval). -/
theorem isInterval_admissibleRadii (p : ℝ) (w : ℂ → ℝ) :
    Set.OrdConnected {c : ℝ | IsAdmissibleRadius p w c} :=
  Set.ordConnected_iff.mpr fun _ hx _ hy _ _ hz ↦
    isAdmissibleRadius_of_le hy (lt_of_lt_of_le hx.1.1 hz.1) hz.2

/-- Every admissible radius witnesses `HoldsKorenblumPrinciple`. -/
theorem holdsKorenblumPrinciple_of_isAdmissibleRadius {p : ℝ} {w : ℂ → ℝ} {c : ℝ}
    (hc : IsAdmissibleRadius p w c) : HoldsKorenblumPrinciple p w := ⟨c, hc⟩

/-- Every admissible radius is bounded above by `korenblumRadius p w`. -/
theorem le_korenblumRadius {p : ℝ} {w : ℂ → ℝ} {c : ℝ} (hc : IsAdmissibleRadius p w c) :
    c ≤ korenblumRadius p w := le_csSup ⟨1, fun _ hx ↦ hx.1.2.le⟩ hc

/-- Whenever the Korenblum domination principle holds, `korenblumRadius p w > 0`. -/
theorem korenblumRadius_pos {p : ℝ} {w : ℂ → ℝ} (h : HoldsKorenblumPrinciple p w) :
    0 < korenblumRadius p w := by
  rcases h with ⟨c, hc⟩; exact lt_of_lt_of_le hc.1.1 (le_korenblumRadius hc)

/-- For all `p` and `w`, `korenblumRadius p w ≤ 1`. -/
theorem korenblumRadius_le_one (p : ℝ) (w : ℂ → ℝ) : korenblumRadius p w ≤ 1 :=
  Real.sSup_le (fun _ hc ↦ hc.1.2.le) zero_le_one

/-- From an admissible radius `c`, we have `c ≤ korenblumRadius p w ≤ 1`. -/
theorem korenblumRadius_of_isAdmissibleRadius {p : ℝ} {w : ℂ → ℝ} {c : ℝ}
    (hc : IsAdmissibleRadius p w c) : c ≤ korenblumRadius p w ∧ korenblumRadius p w ≤ 1 :=
  ⟨le_korenblumRadius hc, korenblumRadius_le_one p w⟩

/-- Any `r ∈ (0, korenblumRadius p w)` is an admissible radius. -/
theorem isAdmissibleRadius_of_lt_korenblumRadius {p : ℝ} {w : ℂ → ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr : r < korenblumRadius p w) : IsAdmissibleRadius p w r := by
  have hne : {c : ℝ | IsAdmissibleRadius p w c}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : korenblumRadius p w = 0 := by rw [korenblumRadius_def, hemp, Real.sSup_empty]
    linarith
  obtain ⟨c, hc, hrc⟩ := exists_lt_of_lt_csSup hne hr
  exact isAdmissibleRadius_of_le hc hr0 hrc.le

end Korenblum

end Papers.arxiv_2307_14699
