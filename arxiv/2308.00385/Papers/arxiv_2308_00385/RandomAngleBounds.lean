module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Random Angle Bounds and Countable Borel--Cantelli Estimates

This module formalizes the probabilistic triangle-angle bounds and Borel--Cantelli union estimates
used in the random perturbation theorems of Philipp Grohs, Lukas Liehr, and Martin Rathmair's
*"Phase retrieval in Fock space and perturbation of Liouville sets"* (`arXiv:2308.00385`,
DOI `10.4171/rmi/1517`), proved entirely under standard Lean axioms.

## Main declarations

- Measurability and deterministic disk geometry: `measurable_triVertexAngle`,
  `measurable_triMiddleAngle`, `half_delta_le_triMiddleAngle_of_closedBall`,
  `volume_closedBall_inter_strip_le`, `prob_triMiddleAngle_lt_fixed`.
- Probabilistic angle estimates: `prob_triMiddleAngle_lt_of_indep_uniform`,
  `prob_triMiddleAngle_lt_three_uniform`, `prob_triMiddleAngle_conj_lt`,
  `isUniform_ball_iff_closedBall`, `prob_triMiddleAngle_lt_three_uniform_ball`,
  `prob_triMiddleAngle_conj_lt_ball`.
- Countable union and bounded-disk-count summability: `ae_isAngleCondition_of_countable`,
  `ae_isAngleCondition_of_countable_mem`,
  `summable_norm_mul_exp_neg_sq_of_hasBoundedDiskCounts`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 6.2 (`main.tex:1201-1285`): `prob_triMiddleAngle_lt_three_uniform` (`lem:3randompts`),
  `ae_isAngleCondition_of_countable` (used in `thm:Main4`).
- Section 6.4 (`main.tex:1374-1405`, `main.tex:1534-1553`): `prob_triMiddleAngle_conj_lt`
  (`lem:2randompts`), `prob_triMiddleAngle_lt_of_indep_uniform` (used in `thm:Main7` cases
  (b) and (c)).

## Formalization notes

None. The deterministic strip argument proves the sharper lower bound
`triMiddleAngle a b c ≥ δ / 2` directly from `sin θ ≤ θ` rather than `0.4 * δ`, yielding the same
`4 * ε` probability bound.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Measurability and Deterministic Disk Geometry -/

/-- Joint Borel measurability of `triVertexAngle` on `ℂ × ℂ × ℂ`. -/
theorem measurable_triVertexAngle :
    Measurable (fun p : ℂ × ℂ × ℂ ↦ triVertexAngle p.1 p.2.1 p.2.2) := by
  classical
  have hdef : (fun p : ℂ × ℂ × ℂ ↦ triVertexAngle p.1 p.2.1 p.2.2) =
      fun p ↦ if p.1 = p.2.1 ∨ p.1 = p.2.2 then 0
        else Real.arccos (((starRingEnd ℂ (p.2.1 - p.1) * (p.2.2 - p.1)).re) /
          (‖p.2.1 - p.1‖ * ‖p.2.2 - p.1‖)) := by
    ext p
    exact triVertexAngle_def p.1 p.2.1 p.2.2
  rw [hdef]
  have hcond : MeasurableSet {p : ℂ × ℂ × ℂ | p.1 = p.2.1 ∨ p.1 = p.2.2} := by
    have h1 : IsClosed {p : ℂ × ℂ × ℂ | p.1 = p.2.1} :=
      isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)
    have h2 : IsClosed {p : ℂ × ℂ × ℂ | p.1 = p.2.2} :=
      isClosed_eq continuous_fst (continuous_snd.comp continuous_snd)
    exact (h1.union h2).measurableSet
  refine Measurable.ite hcond measurable_const ?_
  have hnum : Measurable (fun p : ℂ × ℂ × ℂ ↦
      (starRingEnd ℂ (p.2.1 - p.1) * (p.2.2 - p.1)).re) := by
    refine Complex.continuous_re.measurable.comp ?_
    exact ((Complex.continuous_conj.comp ((continuous_fst.comp continuous_snd).sub
      continuous_fst)).mul ((continuous_snd.comp continuous_snd).sub continuous_fst)).measurable
  have hden : Measurable (fun p : ℂ × ℂ × ℂ ↦ ‖p.2.1 - p.1‖ * ‖p.2.2 - p.1‖) :=
    ((continuous_norm.comp ((continuous_fst.comp continuous_snd).sub continuous_fst)).mul
      (continuous_norm.comp ((continuous_snd.comp continuous_snd).sub continuous_fst))).measurable
  exact Real.continuous_arccos.measurable.comp (hnum.div hden)

/-- Joint Borel measurability of `triMiddleAngle` on `ℂ × ℂ × ℂ`. -/
theorem measurable_triMiddleAngle :
    Measurable (fun p : ℂ × ℂ × ℂ ↦ triMiddleAngle p.1 p.2.1 p.2.2) := by
  classical
  have hdef : (fun p : ℂ × ℂ × ℂ ↦ triMiddleAngle p.1 p.2.1 p.2.2) =
      fun p ↦ if (starRingEnd ℂ (p.2.1 - p.1) * (p.2.2 - p.1)).im = 0 then 0
        else
          let α := triVertexAngle p.1 p.2.1 p.2.2
          let β := triVertexAngle p.2.1 p.2.2 p.1
          let γ := triVertexAngle p.2.2 p.1 p.2.1
          max (min α β) (max (min β γ) (min γ α)) := by
    ext p
    exact triMiddleAngle_def p.1 p.2.1 p.2.2
  rw [hdef]
  have him : Continuous (fun p : ℂ × ℂ × ℂ ↦
      (starRingEnd ℂ (p.2.1 - p.1) * (p.2.2 - p.1)).im) :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp
      ((continuous_fst.comp continuous_snd).sub continuous_fst)).mul
        ((continuous_snd.comp continuous_snd).sub continuous_fst))
  have hcond : MeasurableSet
      {p : ℂ × ℂ × ℂ | (starRingEnd ℂ (p.2.1 - p.1) * (p.2.2 - p.1)).im = 0} :=
    (isClosed_eq him continuous_const).measurableSet
  refine Measurable.ite hcond measurable_const ?_
  have hα : Measurable (fun p : ℂ × ℂ × ℂ ↦ triVertexAngle p.1 p.2.1 p.2.2) :=
    measurable_triVertexAngle
  have hβ : Measurable (fun p : ℂ × ℂ × ℂ ↦ triVertexAngle p.2.1 p.2.2 p.1) :=
    measurable_triVertexAngle.comp (measurable_fst.comp measurable_snd |>.prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hγ : Measurable (fun p : ℂ × ℂ × ℂ ↦ triVertexAngle p.2.2 p.1 p.2.1) :=
    measurable_triVertexAngle.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  exact (hα.min hβ).max ((hβ.min hγ).max (hγ.min hα))

private lemma sin_triVertexAngle {p q r : ℂ} (hpq : p ≠ q) (hpr : p ≠ r) :
    Real.sin (triVertexAngle p q r) =
      |(starRingEnd ℂ (q - p) * (r - p)).im| / (‖q - p‖ * ‖r - p‖) := by
  rw [triVertexAngle_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hpq, hpr⟩),
    Real.sin_arccos]
  set w : ℂ := starRingEnd ℂ (q - p) * (r - p)
  have hqp_pos : 0 < ‖q - p‖ := norm_sub_pos_iff.mpr hpq.symm
  have hrp_pos : 0 < ‖r - p‖ := norm_sub_pos_iff.mpr hpr.symm
  have hden_pos : 0 < ‖q - p‖ * ‖r - p‖ := mul_pos hqp_pos hrp_pos
  have hw_norm : ‖w‖ = ‖q - p‖ * ‖r - p‖ := by
    simp only [w, norm_mul, Complex.norm_conj]
  have hw_sq : w.re ^ 2 + w.im ^ 2 = (‖q - p‖ * ‖r - p‖) ^ 2 := by
    rw [← hw_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, sq]
  have hsub : 1 - (w.re / (‖q - p‖ * ‖r - p‖)) ^ 2 =
      (w.im / (‖q - p‖ * ‖r - p‖)) ^ 2 := by
    field_simp [hden_pos.ne']
    linarith
  rw [hsub, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hden_pos]

/-- Deterministic lower bound on `triMiddleAngle`: if `a, b, c` lie in the closed unit disk with
`a ≠ b` and `c` has orthogonal distance at least `δ > 0` from the line through `a` and `b`, then
`triMiddleAngle a b c ≥ δ / 2`. -/
theorem half_delta_le_triMiddleAngle_of_closedBall {a b c : ℂ} {δ : ℝ}
    (ha : a ∈ Metric.closedBall (0 : ℂ) 1) (hb : b ∈ Metric.closedBall (0 : ℂ) 1)
    (hc : c ∈ Metric.closedBall (0 : ℂ) 1) (hab : a ≠ b) (hδ : 0 < δ)
    (hdist : δ ≤ |(starRingEnd ℂ (b - a) * (c - a)).im| / ‖b - a‖) :
    δ / 2 ≤ triMiddleAngle a b c := by
  have hba_pos : 0 < ‖b - a‖ := norm_sub_pos_iff.mpr hab.symm
  have him_pos : 0 < |(starRingEnd ℂ (b - a) * (c - a)).im| :=
    lt_of_lt_of_le (mul_pos hδ hba_pos) ((le_div_iff₀ hba_pos).mp hdist)
  have him_ne : (starRingEnd ℂ (b - a) * (c - a)).im ≠ 0 := abs_pos.mp him_pos
  have hca : a ≠ c := by
    rintro rfl
    simp at him_ne
  have hcb : b ≠ c := by
    rintro rfl
    have h0 : (starRingEnd ℂ (b - a) * (b - a)).im = 0 := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    exact him_ne h0
  have hca_norm_pos : 0 < ‖c - a‖ := norm_sub_pos_iff.mpr hca.symm
  have hcb_norm_pos : 0 < ‖c - b‖ := norm_sub_pos_iff.mpr hcb.symm
  have ha1 : ‖a‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using ha
  have hb1 : ‖b‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hb
  have hc1 : ‖c‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hc
  have hca_le : ‖c - a‖ ≤ 2 := (norm_sub_le c a).trans (by linarith)
  have hcb_le : ‖c - b‖ ≤ 2 := (norm_sub_le c b).trans (by linarith)
  have hα : δ / 2 ≤ triVertexAngle a b c := by
    have hsin : δ / 2 ≤ Real.sin (triVertexAngle a b c) := by
      rw [sin_triVertexAngle hab hca]
      have hdiv : δ / ‖c - a‖ ≤
          (|(starRingEnd ℂ (b - a) * (c - a)).im| / ‖b - a‖) / ‖c - a‖ :=
        div_le_div_of_nonneg_right hdist hca_norm_pos.le
      rw [div_div] at hdiv
      exact (div_le_div_of_nonneg_left hδ.le hca_norm_pos hca_le).trans hdiv
    exact hsin.trans (Real.sin_le (triVertexAngle_mem_Icc a b c).1)
  have hβ : δ / 2 ≤ triVertexAngle b c a := by
    have him_eq : |(starRingEnd ℂ (c - b) * (a - b)).im| =
        |(starRingEnd ℂ (b - a) * (c - a)).im| := by
      have hid : (starRingEnd ℂ (c - b) * (a - b)).im =
          (starRingEnd ℂ (b - a) * (c - a)).im := by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
          Complex.sub_im]
        ring
      rw [hid]
    have hsin : δ / 2 ≤ Real.sin (triVertexAngle b c a) := by
      rw [sin_triVertexAngle hcb hab.symm, him_eq, norm_sub_rev a b]
      have hdiv : δ / ‖c - b‖ ≤
          (|(starRingEnd ℂ (b - a) * (c - a)).im| / ‖b - a‖) / ‖c - b‖ :=
        div_le_div_of_nonneg_right hdist hcb_norm_pos.le
      rw [div_div, mul_comm ‖b - a‖ ‖c - b‖] at hdiv
      exact (div_le_div_of_nonneg_left hδ.le hcb_norm_pos hcb_le).trans hdiv
    exact hsin.trans (Real.sin_le (triVertexAngle_mem_Icc b c a).1)
  rw [triMiddleAngle_def, ite_eq_right_iff.mpr fun h ↦ absurd h him_ne]
  exact le_max_of_le_left (le_min hα hβ)

/-- Lebesgue area bound for a `δ`-strip around a line `L(a, b)` intersected with the closed unit
disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem volume_closedBall_inter_strip_le (a b : ℂ) (δ : ℝ) (hab : a ≠ b) :
    volume (Metric.closedBall (0 : ℂ) 1 ∩
        {z : ℂ | |(starRingEnd ℂ (b - a) * (z - a)).im| / ‖b - a‖ < δ}) ≤
      ENNReal.ofReal (4 * δ) := by
  set v : ℂ := b - a
  have hv_pos : 0 < ‖v‖ := norm_sub_pos_iff.mpr hab.symm
  set u : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, inv_mul_cancel₀ hv_pos.ne']
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ u * z
      invFun := fun z ↦ starRingEnd ℂ u * z
      left_inv := fun z ↦ by
        have h : starRingEnd ℂ u * u = 1 := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, hu_norm, one_pow, Complex.ofReal_one]
        calc starRingEnd ℂ u * (u * z) = (starRingEnd ℂ u * u) * z := by ring
          _ = 1 * z := by rw [h]
          _ = z := one_mul z
      right_inv := fun z ↦ by
        have h : u * starRingEnd ℂ u = 1 := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, hu_norm, one_pow, Complex.ofReal_one]
        calc u * (starRingEnd ℂ u * z) = (u * starRingEnd ℂ u) * z := by ring
          _ = 1 * z := by rw [h]
          _ = z := one_mul z
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun r x ↦ by
        simp [Complex.real_smul]
        ring
      norm_map' := fun z ↦ by dsimp; rw [norm_mul, hu_norm, one_mul] }
  have hmp : MeasurePreserving (fun z ↦ Complex.measurableEquivRealProd (rot z))
      (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod.comp rot.measurePreserving
  set y₀ : ℝ := (rot a).im
  set rect : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioo (y₀ - δ) (y₀ + δ)
  have hrect_meas : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Ioo
  have hsub : Metric.closedBall (0 : ℂ) 1 ∩
      {z : ℂ | |(starRingEnd ℂ (b - a) * (z - a)).im| / ‖b - a‖ < δ} ⊆
      (fun z ↦ Complex.measurableEquivRealProd (rot z)) ⁻¹' rect := by
    intro z ⟨hz_ball, hz_strip⟩
    have hz1 : ‖rot z‖ ≤ 1 := by
      simpa [rot, mem_closedBall, dist_zero_right, norm_mul, hu_norm] using hz_ball
    have hre : (rot z).re ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : |(rot z).re| ≤ 1 := (Complex.abs_re_le_norm (rot z)).trans hz1
      exact abs_le.mp h1
    have him_eq : (rot z).im - y₀ =
        (starRingEnd ℂ (b - a) * (z - a)).im / ‖b - a‖ := by
      have h1 : rot z - rot a = rot (z - a) := (rot.map_sub z a).symm
      rw [← Complex.sub_im, h1]
      simp only [rot, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, u, mul_assoc, Complex.im_ofReal_mul]
      ring
    have him : (rot z).im ∈ Set.Ioo (y₀ - δ) (y₀ + δ) := by
      have habs : |(rot z).im - y₀| < δ := by
        rw [him_eq, abs_div, abs_of_pos hv_pos]
        exact hz_strip
      obtain ⟨hl, hr⟩ := abs_lt.mp habs
      exact ⟨by linarith, by linarith⟩
    exact ⟨hre, him⟩
  calc volume (Metric.closedBall (0 : ℂ) 1 ∩
        {z : ℂ | |(starRingEnd ℂ (b - a) * (z - a)).im| / ‖b - a‖ < δ})
      ≤ volume ((fun z ↦ Complex.measurableEquivRealProd (rot z)) ⁻¹' rect) :=
        measure_mono hsub
    _ = volume rect := hmp.measure_preimage hrect_meas.nullMeasurableSet
    _ = ENNReal.ofReal (4 * δ) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
        have h1 : (1 : ℝ) - -1 = 2 := by norm_num
        have h2 : y₀ + δ - (y₀ - δ) = 2 * δ := by ring
        rw [h1, h2, ← ENNReal.ofReal_mul zero_le_two]
        ring_nf

/-- Fixed-base-points probability estimate on any disk `Metric.closedBall z₀ r` (`0 < r`):
when `a, b ∈ closedBall z₀ r` are distinct and `C` is uniform on `closedBall z₀ r`,
`P {ω | triMiddleAngle a b (C ω) < ε} ≤ ENNReal.ofReal (4 * ε)`. -/
theorem prob_triMiddleAngle_lt_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {C : Ω → ℂ}
    (hC : pdf.IsUniform C (Metric.closedBall z₀ r) P)
    {a b : ℂ} (ha : a ∈ Metric.closedBall z₀ r) (hb : b ∈ Metric.closedBall z₀ r)
    (hab : a ≠ b) {ε : ℝ} (hε : 0 < ε) :
    P {ω | triMiddleAngle a b (C ω) < ε} ≤ ENNReal.ofReal (4 * ε) := by
  set S : Set ℂ := {c : ℂ | triMiddleAngle a b c < ε}
  have hS_meas : MeasurableSet S := by
    have hm : Measurable (fun c : ℂ ↦ triMiddleAngle a b c) :=
      measurable_triMiddleAngle.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact measurableSet_lt hm measurable_const
  have hpre : P {ω | triMiddleAngle a b (C ω) < ε} =
      volume (Metric.closedBall z₀ r ∩ S) / volume (Metric.closedBall z₀ r) :=
    hC.measure_preimage hS_meas
  set a' : ℂ := ((r⁻¹ : ℝ) : ℂ) * (a - z₀)
  set b' : ℂ := ((r⁻¹ : ℝ) : ℂ) * (b - z₀)
  have hscaled_mem : ∀ x ∈ Metric.closedBall z₀ r,
      ((r⁻¹ : ℝ) : ℂ) * (x - z₀) ∈ Metric.closedBall (0 : ℂ) 1 := fun x hx ↦ by
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
    simpa [mem_closedBall, dist_eq_norm] using hx
  have ha' : a' ∈ Metric.closedBall (0 : ℂ) 1 := hscaled_mem a ha
  have hb' : b' ∈ Metric.closedBall (0 : ℂ) 1 := hscaled_mem b hb
  have hab' : a' ≠ b' := fun h ↦ hab (sub_left_inj.mp
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')) h))
  set S₀ : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ {c' : ℂ | triMiddleAngle a' b' c' < ε}
  have hset_eq : Metric.closedBall z₀ r ∩ S = (fun z ↦ (-z₀) + z) ⁻¹' (r • S₀) := by
    ext c
    have hrc : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hunscale : ∀ x : ℂ, ((r : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * (x - z₀)) + z₀ = x := fun x ↦ by
      simp only [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
        one_mul, sub_add_cancel]
    constructor
    · rintro ⟨hc_ball, hcS⟩
      change -z₀ + c ∈ r • S₀
      refine ⟨((r⁻¹ : ℝ) : ℂ) * (c - z₀), ⟨hscaled_mem c hc_ball, ?_⟩, ?_⟩
      · have htri : triMiddleAngle a' b' (((r⁻¹ : ℝ) : ℂ) * (c - z₀)) = triMiddleAngle a b c := by
          rw [triMiddleAngle_const_mul (a - z₀) (b - z₀) (c - z₀)
            (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')),
            ← triMiddleAngle_add_const (a - z₀) (b - z₀) (c - z₀) z₀]
          simp only [sub_add_cancel]
        change triMiddleAngle a' b' (((r⁻¹ : ℝ) : ℂ) * (c - z₀)) < ε
        rwa [htri]
      · simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
        ring
    · rintro ⟨c', ⟨hc'_ball, hc'_S⟩, hc_eq⟩
      have hc_val : c = ((r : ℝ) : ℂ) * c' + z₀ := by
        have h1 : (-z₀) + c = ((r : ℝ) : ℂ) * c' := by simpa [Complex.real_smul] using hc_eq.symm
        simpa [add_comm, add_left_comm, add_assoc] using congrArg (fun w ↦ z₀ + w) h1
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, hc_val, add_sub_cancel_right, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        have hc'1 : ‖c'‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hc'_ball
        nlinarith
      · have htri : triMiddleAngle a b c = triMiddleAngle a' b' c' := by
          conv_lhs => rw [← hunscale a, ← hunscale b, hc_val]
          rw [triMiddleAngle_add_const, triMiddleAngle_const_mul _ _ _ hrc]
        simpa [S, htri] using hc'_S
  have hvol_eq : volume (Metric.closedBall z₀ r ∩ S) =
      ENNReal.ofReal (r ^ 2) * volume S₀ := by
    rw [hset_eq]
    have hS₀_meas : MeasurableSet S₀ := by
      have hm : Measurable (fun c' : ℂ ↦ triMiddleAngle a' b' c') :=
        measurable_triMiddleAngle.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact isClosed_closedBall.measurableSet.inter (measurableSet_lt hm measurable_const)
    have hrS₀_eq : r • S₀ = (fun z : ℂ ↦ (r⁻¹ : ℝ) • z) ⁻¹' S₀ := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        change (r⁻¹ : ℝ) • (r • z) ∈ S₀
        rwa [inv_smul_smul₀ hr.ne']
      · intro hw
        exact ⟨r⁻¹ • w, hw, smul_inv_smul₀ hr.ne' w⟩
    have hrS₀_meas : MeasurableSet (r • S₀) := by
      rw [hrS₀_eq]
      exact hS₀_meas.preimage (continuous_const_smul (r⁻¹ : ℝ)).measurable
    rw [(measurePreserving_add_left (volume : Measure ℂ) (-z₀)).measure_preimage
      hrS₀_meas.nullMeasurableSet,
      Measure.addHaar_smul_of_nonneg volume hr.le S₀, Complex.finrank_real_complex]
  have hS₀_strip : S₀ ⊆ Metric.closedBall (0 : ℂ) 1 ∩
      {c' : ℂ | |(starRingEnd ℂ (b' - a') * (c' - a')).im| / ‖b' - a'‖ < 2 * ε} := by
    intro c' ⟨hc'_ball, hc'_lt⟩
    refine ⟨hc'_ball, ?_⟩
    rw [Set.mem_ofPred_eq]
    by_contra! hge
    have hle : (2 * ε) / 2 ≤ triMiddleAngle a' b' c' :=
      half_delta_le_triMiddleAngle_of_closedBall ha' hb' hc'_ball hab' (by positivity) hge
    simp only [Set.mem_ofPred_eq] at hc'_lt
    linarith
  have hS₀_vol : volume S₀ ≤ ENNReal.ofReal (8 * ε) := by
    have h1 := (measure_mono hS₀_strip).trans
      (volume_closedBall_inter_strip_le a' b' (2 * ε) hab')
    simpa [show (4 : ℝ) * (2 * ε) = 8 * ε by ring] using h1
  rw [hpre, hvol_eq, Complex.volume_closedBall]
  have hden : ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞) =
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_pow hr.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hden]
  have hr2_ne_zero : ENNReal.ofReal (r ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr 2)).ne'
  have hr2_ne_top : ENNReal.ofReal (r ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_mul_left _ _ hr2_ne_zero hr2_ne_top]
  have hdiv : volume S₀ / ENNReal.ofReal Real.pi ≤
      ENNReal.ofReal (8 * ε) / ENNReal.ofReal Real.pi :=
    ENNReal.div_le_div_right hS₀_vol _
  refine hdiv.trans ?_
  rw [← ENNReal.ofReal_div_of_pos Real.pi_pos]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ Real.pi_pos]
  nlinarith [Real.pi_gt_three, hε]

/-! ### 2. Axis Null Sets and Conditioning Bounds -/

/-- The real axis `{z : ℂ | z.im = 0}` has planar Lebesgue measure zero. -/
theorem volume_im_eq_zero : (volume : Measure ℂ) {z : ℂ | z.im = 0} = 0 := by
  have hpre : {z : ℂ | z.im = 0} =
      Complex.measurableEquivRealProd ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    ext z
    simp
  have hmeas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_singleton 0)
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The imaginary axis `{z : ℂ | z.re = 0}` has planar Lebesgue measure zero. -/
theorem volume_re_eq_zero : (volume : Measure ℂ) {z : ℂ | z.re = 0} = 0 := by
  have hpre : {z : ℂ | z.re = 0} =
      Complex.measurableEquivRealProd ⁻¹' (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
    ext z
    simp
  have hmeas : MeasurableSet (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_singleton 0).prod MeasurableSet.univ
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- A uniformly distributed complex random variable avoids the real axis almost surely. -/
theorem ae_im_ne_zero_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set ℂ} {X : Ω → ℂ} (hX : pdf.IsUniform X s P) :
    ∀ᵐ ω ∂P, (X ω).im ≠ 0 := by
  rw [ae_iff]
  have hmeas : MeasurableSet {z : ℂ | z.im = 0} :=
    (isClosed_eq Complex.continuous_im continuous_const).measurableSet
  have hpre : {ω : Ω | ¬ (X ω).im ≠ 0} = X ⁻¹' {z : ℂ | z.im = 0} := by
    ext ω
    simp
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]
  exact hX.absolutelyContinuous volume_im_eq_zero

/-- A uniformly distributed complex random variable avoids the imaginary axis almost surely. -/
theorem ae_re_ne_zero_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set ℂ} {X : Ω → ℂ} (hX : pdf.IsUniform X s P) :
    ∀ᵐ ω ∂P, (X ω).re ≠ 0 := by
  rw [ae_iff]
  have hmeas : MeasurableSet {z : ℂ | z.re = 0} :=
    (isClosed_eq Complex.continuous_re continuous_const).measurableSet
  have hpre : {ω : Ω | ¬ (X ω).re ≠ 0} = X ⁻¹' {z : ℂ | z.re = 0} := by
    ext ω
    simp
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]
  exact hX.absolutelyContinuous volume_re_eq_zero

private lemma ae_mem_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set ℂ} (hs : MeasurableSet s) {X : Ω → ℂ} (hX : pdf.IsUniform X s P) :
    ∀ᵐ ω ∂P, X ω ∈ s := by
  rw [ae_iff]
  have hpre : {ω : Ω | ¬ X ω ∈ s} = X ⁻¹' sᶜ := rfl
  rw [hpre, hX.measure_preimage hs.compl, Set.inter_compl_self, measure_empty, ENNReal.zero_div]

private lemma ae_ne_of_indepFun_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Ω → ℂ} {s : Set ℂ}
    (hA : AEMeasurable A P) (hB : pdf.IsUniform B s P) (hAB : IndepFun A B P) :
    ∀ᵐ ω ∂P, A ω ≠ B ω := by
  rw [ae_iff]
  set diag : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre : {ω : Ω | ¬ A ω ≠ B ω} = (fun ω ↦ (A ω, B ω)) ⁻¹' diag := by
    ext ω
    simp [diag]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hA.prodMk hB.aemeasurable) hdiag_meas,
    hAB.map_prod_eq_prod_map_map hA hB.aemeasurable, Measure.prod_apply hdiag_meas]
  have hzero : ∀ a : ℂ, (P.map B) (Prod.mk a ⁻¹' diag) = 0 := fun a ↦ by
    have heq : Prod.mk a ⁻¹' diag = ({a} : Set ℂ) := by
      ext b
      simp [diag, eq_comm]
    rw [heq]
    exact hB.absolutelyContinuous (measure_singleton a)
  simp [hzero]

/-- Fubini conditioning bound for `triMiddleAngle`: if `C` is uniformly distributed on
`Metric.closedBall z₀ r` (`0 < r`), independent of `(A, B)`, and `A, B ∈ closedBall z₀ r` with
`A ≠ B` almost surely, then
`P {ω | triMiddleAngle (A ω) (B ω) (C ω) < ε} ≤ ENNReal.ofReal (4 * ε)`
for all `ε > 0`. This covers both three independent uniform variables and two-variable /
conjugation-symmetric perturbations. -/
theorem prob_triMiddleAngle_lt_of_indep_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {A B C : Ω → ℂ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : pdf.IsUniform C (Metric.closedBall z₀ r) P)
    (hIndep : IndepFun C (fun ω ↦ (A ω, B ω)) P)
    (hmem : ∀ᵐ ω ∂P,
      A ω ∈ Metric.closedBall z₀ r ∧ B ω ∈ Metric.closedBall z₀ r ∧ A ω ≠ B ω) :
    ∀ ε > 0, P {ω | triMiddleAngle (A ω) (B ω) (C ω) < ε} ≤ ENNReal.ofReal (4 * ε) := by
  intro ε hε
  set AB : Ω → ℂ × ℂ := fun ω ↦ (A ω, B ω)
  have hAB_meas : AEMeasurable AB P := hA.prodMk hB
  set S : Set ((ℂ × ℂ) × ℂ) := {p | triMiddleAngle p.1.1 p.1.2 p.2 < ε}
  have hS_meas : MeasurableSet S := by
    have hm : Measurable (fun p : (ℂ × ℂ) × ℂ ↦ triMiddleAngle p.1.1 p.1.2 p.2) :=
      measurable_triMiddleAngle.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact measurableSet_lt hm measurable_const
  have hpre : {ω | triMiddleAngle (A ω) (B ω) (C ω) < ε} = (fun ω ↦ (AB ω, C ω)) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hAB_meas.prodMk hC.aemeasurable) hS_meas,
    hIndep.symm.map_prod_eq_prod_map_map hAB_meas hC.aemeasurable, Measure.prod_apply hS_meas]
  set G : Set (ℂ × ℂ) :=
    {p : ℂ × ℂ | p.1 ∈ Metric.closedBall z₀ r ∧ p.2 ∈ Metric.closedBall z₀ r ∧ p.1 ≠ p.2}
  have hG_meas : MeasurableSet G :=
    (isClosed_closedBall.measurableSet.preimage measurable_fst).inter
      ((isClosed_closedBall.measurableSet.preimage measurable_snd).inter
        (isClosed_eq continuous_fst continuous_snd).measurableSet.compl)
  have hG_ae : ∀ᵐ p ∂(P.map AB), p ∈ G := by
    simp only [G, Set.mem_ofPred_eq]
    rw [ae_map_iff hAB_meas hG_meas]
    exact hmem
  have hle : ∀ᵐ p ∂(P.map AB),
      (P.map C) (Prod.mk p ⁻¹' S) ≤ ENNReal.ofReal (4 * ε) := by
    filter_upwards [hG_ae] with p ⟨hp1, hp2, hpne⟩
    have hslice_meas : MeasurableSet (Prod.mk p ⁻¹' S) := hS_meas.preimage measurable_prodMk_left
    rw [Measure.map_apply_of_aemeasurable hC.aemeasurable hslice_meas]
    exact prob_triMiddleAngle_lt_fixed hr hC hp1 hp2 hpne hε
  calc ∫⁻ p, (P.map C) (Prod.mk p ⁻¹' S) ∂(P.map AB)
      ≤ ∫⁻ _, ENNReal.ofReal (4 * ε) ∂(P.map AB) := lintegral_mono_ae hle
    _ = ENNReal.ofReal (4 * ε) * (P.map AB) Set.univ := lintegral_const _
    _ = ENNReal.ofReal (4 * ε) := by
        rw [Measure.map_apply_of_aemeasurable hAB_meas MeasurableSet.univ, Set.preimage_univ,
          measure_univ, mul_one]

/-- Three-point random angle bound: for independent complex random variables `A, B, C` uniformly
distributed on any disk `Metric.closedBall z₀ r` (`0 < r`),
`P {ω | triMiddleAngle (A ω) (B ω) (C ω) < ε} ≤ ENNReal.ofReal (4 * ε)` for all `ε > 0`. -/
theorem prob_triMiddleAngle_lt_three_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {A B C : Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun ![A, B, C] P)
    (hA : pdf.IsUniform A (Metric.closedBall z₀ r) P)
    (hB : pdf.IsUniform B (Metric.closedBall z₀ r) P)
    (hC : pdf.IsUniform C (Metric.closedBall z₀ r) P) :
    ∀ ε > 0, P {ω | triMiddleAngle (A ω) (B ω) (C ω) < ε} ≤ ENNReal.ofReal (4 * ε) := by
  have hmeas : ∀ i : Fin 3, AEMeasurable (![A, B, C] i) P := fun i ↦ by
    fin_cases i
    · exact hA.aemeasurable
    · exact hB.aemeasurable
    · exact hC.aemeasurable
  have hIndep_C : IndepFun C (fun ω ↦ (A ω, B ω)) P :=
    (hIndep.indepFun_prodMk₀ hmeas 0 1 2 (by decide) (by decide)).symm
  have hIndep_AB : IndepFun A B P := hIndep.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have hmemA : ∀ᵐ ω ∂P, A ω ∈ Metric.closedBall z₀ r :=
    ae_mem_of_isUniform isClosed_closedBall.measurableSet hA
  have hmemB : ∀ᵐ ω ∂P, B ω ∈ Metric.closedBall z₀ r :=
    ae_mem_of_isUniform isClosed_closedBall.measurableSet hB
  have hne : ∀ᵐ ω ∂P, A ω ≠ B ω :=
    ae_ne_of_indepFun_isUniform hA.aemeasurable hB hIndep_AB
  have hmem : ∀ᵐ ω ∂P,
      A ω ∈ Metric.closedBall z₀ r ∧ B ω ∈ Metric.closedBall z₀ r ∧ A ω ≠ B ω := by
    filter_upwards [hmemA, hmemB, hne] with ω ha hb hab
    exact ⟨ha, hb, hab⟩
  exact prob_triMiddleAngle_lt_of_indep_uniform hr hA.aemeasurable hB.aemeasurable hC
    hIndep_C hmem

/-- Two-point conjugate random angle bound: for independent complex random variables `A, B`
uniformly distributed on a disk `Metric.closedBall z₀ r` centered on the real axis (`z₀.im = 0`,
`0 < r`), `P {ω | triMiddleAngle (A ω) (B ω) (starRingEnd ℂ (A ω)) < ε} ≤ ENNReal.ofReal (4 * ε)`
for all `ε > 0`. -/
theorem prob_triMiddleAngle_conj_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : ℂ} (hz₀ : z₀.im = 0) {r : ℝ} (hr : 0 < r) {A B : Ω → ℂ}
    (hAB : ProbabilityTheory.IndepFun A B P)
    (hA : pdf.IsUniform A (Metric.closedBall z₀ r) P)
    (hB : pdf.IsUniform B (Metric.closedBall z₀ r) P) :
    ∀ ε > 0, P {ω | triMiddleAngle (A ω) (B ω) (starRingEnd ℂ (A ω)) < ε} ≤
      ENNReal.ofReal (4 * ε) := by
  intro ε hε
  have hconjA_meas : AEMeasurable (fun ω ↦ starRingEnd ℂ (A ω)) P :=
    Complex.continuous_conj.measurable.comp_aemeasurable hA.aemeasurable
  have hIndep : IndepFun B (fun ω ↦ (A ω, starRingEnd ℂ (A ω))) P := by
    have hφ : Measurable (fun z : ℂ ↦ (z, starRingEnd ℂ z)) :=
      measurable_id.prodMk Complex.continuous_conj.measurable
    simpa [Function.comp_def] using hAB.symm.comp₀ hB.aemeasurable hA.aemeasurable
      measurable_id.aemeasurable hφ.aemeasurable
  have hmemA : ∀ᵐ ω ∂P, A ω ∈ Metric.closedBall z₀ r :=
    ae_mem_of_isUniform isClosed_closedBall.measurableSet hA
  have him : ∀ᵐ ω ∂P, (A ω).im ≠ 0 := ae_im_ne_zero_of_isUniform hA
  have hmem : ∀ᵐ ω ∂P, A ω ∈ Metric.closedBall z₀ r ∧
      starRingEnd ℂ (A ω) ∈ Metric.closedBall z₀ r ∧ A ω ≠ starRingEnd ℂ (A ω) := by
    filter_upwards [hmemA, him] with ω ha himω
    refine ⟨ha, ?_, ?_⟩
    · have hz_conj : starRingEnd ℂ z₀ = z₀ := Complex.ext rfl (by simp [hz₀])
      rw [mem_closedBall, dist_eq_norm, ← hz_conj, ← map_sub, Complex.norm_conj]
      simpa [mem_closedBall, dist_eq_norm] using ha
    · intro heq
      apply himω
      have := congrArg Complex.im heq
      simp only [Complex.conj_im] at this
      linarith
  have hcomm : {ω | triMiddleAngle (A ω) (B ω) (starRingEnd ℂ (A ω)) < ε} =
      {ω | triMiddleAngle (A ω) (starRingEnd ℂ (A ω)) (B ω) < ε} := by
    ext ω
    simp only [Set.mem_ofPred_eq, triMiddleAngle_comm_23]
  rw [hcomm]
  exact prob_triMiddleAngle_lt_of_indep_uniform hr hA.aemeasurable hconjA_meas hB hIndep hmem ε hε

/-- Because the circle boundary has planar Lebesgue measure zero, uniform distribution on the open
disk `Metric.ball z₀ r` coincides with uniform distribution on `Metric.closedBall z₀ r`. -/
theorem isUniform_ball_iff_closedBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z₀ : ℂ} {r : ℝ} {X : Ω → ℂ} :
    pdf.IsUniform X (Metric.ball z₀ r) P ↔ pdf.IsUniform X (Metric.closedBall z₀ r) P := by
  have hae : (Metric.ball z₀ r : Set ℂ) =ᵐ[volume] Metric.closedBall z₀ r := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
    · rw [measure_sdiff Metric.ball_subset_closedBall isOpen_ball.measurableSet.nullMeasurableSet
        measure_ball_lt_top.ne, Complex.volume_closedBall, Complex.volume_ball, tsub_self]
  unfold pdf.IsUniform ProbabilityTheory.cond
  rw [measure_congr hae, Measure.restrict_congr_set hae]

/-- Open-disk form of `prob_triMiddleAngle_lt_three_uniform` for independent random variables
uniformly distributed on `Metric.ball z₀ r` (`0 < r`). -/
theorem prob_triMiddleAngle_lt_three_uniform_ball
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {A B C : Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun ![A, B, C] P)
    (hA : pdf.IsUniform A (Metric.ball z₀ r) P)
    (hB : pdf.IsUniform B (Metric.ball z₀ r) P)
    (hC : pdf.IsUniform C (Metric.ball z₀ r) P) :
    ∀ ε > 0, P {ω | triMiddleAngle (A ω) (B ω) (C ω) < ε} ≤ ENNReal.ofReal (4 * ε) :=
  prob_triMiddleAngle_lt_three_uniform hr hIndep (isUniform_ball_iff_closedBall.mp hA)
    (isUniform_ball_iff_closedBall.mp hB) (isUniform_ball_iff_closedBall.mp hC)

/-- Open-disk form of `prob_triMiddleAngle_conj_lt` for independent random variables uniformly
distributed on `Metric.ball z₀ r` (`z₀.im = 0`, `0 < r`). -/
theorem prob_triMiddleAngle_conj_lt_ball
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : ℂ} (hz₀ : z₀.im = 0) {r : ℝ} (hr : 0 < r) {A B : Ω → ℂ}
    (hAB : ProbabilityTheory.IndepFun A B P)
    (hA : pdf.IsUniform A (Metric.ball z₀ r) P)
    (hB : pdf.IsUniform B (Metric.ball z₀ r) P) :
    ∀ ε > 0, P {ω | triMiddleAngle (A ω) (B ω) (starRingEnd ℂ (A ω)) < ε} ≤
      ENNReal.ofReal (4 * ε) :=
  prob_triMiddleAngle_conj_lt hz₀ hr hAB (isUniform_ball_iff_closedBall.mp hA)
    (isUniform_ball_iff_closedBall.mp hB)

/-! ### 3. Countable Union Bound and Bounded-Disk-Count Summability -/

/-- Borel--Cantelli / countable union angle-condition lemma: if `Λ` is countable,
`∑_{z ∈ Λ} ‖z‖ exp(-β ‖z‖²) < ∞`, and each `triMiddleAngle (A z) (B z) (C z)` satisfies the `4ε`
tail bound, then almost surely there exists `L > 0` such that
`‖z‖ * exp (-β * ‖z‖²) ≤ L * triMiddleAngle (A z ω) (B z ω) (C z ω)` for all `z ∈ Λ`. -/
theorem ae_isAngleCondition_of_countable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Set ℂ} (hΛ : Λ.Countable) {β : ℝ}
    (hsum : Summable fun z : Λ ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2))
    {A B C : Λ → Ω → ℂ}
    (hprob : ∀ (z : Λ) (ε : ℝ), 0 < ε →
      P {ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < ε} ≤ ENNReal.ofReal (4 * ε)) :
    ∀ᵐ ω ∂P, ∃ L > 0, ∀ z : Λ,
      ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤ L * triMiddleAngle (A z ω) (B z ω) (C z ω) := by
  have : Countable Λ := hΛ.to_subtype
  set w : Λ → ℝ := fun z ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2)
  have hw_nonneg : ∀ z : Λ, 0 ≤ w z := fun z ↦ by positivity
  set S : ℝ := ∑' z : Λ, w z
  let bad : ℕ → Set Ω := fun n ↦
    ⋃ z : Λ, {ω : Ω | ((n + 1 : ℝ)) * triMiddleAngle (A z ω) (B z ω) (C z ω) < w z}
  have hbad_le : ∀ n : ℕ, P (bad n) ≤ ENNReal.ofReal (4 * S / (n + 1 : ℝ)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    refine (measure_iUnion_le _).trans ?_
    have hterm : ∀ z : Λ,
        P {ω : Ω | ((n + 1 : ℝ)) * triMiddleAngle (A z ω) (B z ω) (C z ω) < w z} ≤
          ENNReal.ofReal (4 * (w z / (n + 1 : ℝ))) := fun z ↦ by
      rcases eq_or_lt_of_le (hw_nonneg z) with h0 | hz_pos
      · have hemp : {ω : Ω | ((n + 1 : ℝ)) * triMiddleAngle (A z ω) (B z ω) (C z ω) < w z} =
            ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← h0]
          exact mul_nonneg hn_pos.le (triMiddleAngle_nonneg _ _ _)
        rw [hemp, measure_empty]
        exact zero_le
      · have hset : {ω : Ω | ((n + 1 : ℝ)) * triMiddleAngle (A z ω) (B z ω) (C z ω) < w z} =
            {ω : Ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < w z / (n + 1 : ℝ)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, lt_div_iff₀' hn_pos]
        rw [hset]
        exact hprob z (w z / (n + 1 : ℝ)) (div_pos hz_pos hn_pos)
    refine (tsum_le_tsum hterm).trans ?_
    have hsum_div : Summable fun z : Λ ↦ 4 * (w z / (n + 1 : ℝ)) :=
      (hsum.div_const (n + 1 : ℝ)).mul_left 4
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ by positivity) hsum_div]
    have hval : (∑' z : Λ, 4 * (w z / (n + 1 : ℝ))) = 4 * S / (n + 1 : ℝ) := by
      rw [tsum_mul_left]
      simp_rw [div_eq_mul_inv]
      rw [tsum_mul_right]
      dsimp only [S]
      ring
    rw [hval]
  have hfail : {ω : Ω | ¬ ∃ L > 0, ∀ z : Λ,
      w z ≤ L * triMiddleAngle (A z ω) (B z ω) (C z ω)} ⊆ ⋂ n : ℕ, bad n := by
    intro ω hω
    rw [Set.mem_iInter]
    intro n
    rw [Set.mem_iUnion]
    by_contra! hnot
    simp only [Set.mem_ofPred_eq, not_lt] at hnot
    exact hω ⟨(n + 1 : ℝ), by positivity, hnot⟩
  have hmeas_zero : P {ω : Ω | ¬ ∃ L > 0, ∀ z : Λ,
      w z ≤ L * triMiddleAngle (A z ω) (B z ω) (C z ω)} = 0 := by
    have hle_n : ∀ n : ℕ, P {ω : Ω | ¬ ∃ L > 0, ∀ z : Λ,
        w z ≤ L * triMiddleAngle (A z ω) (B z ω) (C z ω)} ≤
        ENNReal.ofReal (4 * S / (n + 1 : ℝ)) := fun n ↦
      (measure_mono (hfail.trans (Set.iInter_subset bad n))).trans (hbad_le n)
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (4 * S / (n + 1 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (4 * S) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_n) zero_le
  exact ae_iff.mpr hmeas_zero

/-- Corollary yielding `IsAngleCondition α γ Λ (fun z ↦ A z ω) (fun z ↦ B z ω) (fun z ↦ C z ω)`
almost surely once `β ∈ (0, γ - 2α)` is fixed. -/
theorem ae_isAngleCondition_of_countable_mem
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α γ : ℝ} {Λ : Set ℂ} (hΛ : Λ.Countable)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 (γ - 2 * α))
    (hsum : Summable fun z : Λ ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2))
    {A B C : Λ → Ω → ℂ}
    (hprob : ∀ (z : Λ) (ε : ℝ), 0 < ε →
      P {ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < ε} ≤ ENNReal.ofReal (4 * ε)) :
    ∀ᵐ ω ∂P, IsAngleCondition α γ Λ (fun z ↦ A z ω) (fun z ↦ B z ω) (fun z ↦ C z ω) := by
  filter_upwards [ae_isAngleCondition_of_countable hΛ hsum hprob] with ω ⟨L, hL, hbound⟩
  exact isAngleCondition_iff.mpr ⟨β, hβ, L, hL, hbound⟩

private lemma summable_inv_one_add_sq_nat :
    Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
  have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr hp)
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  push_cast
  linarith [sq_nonneg ((n : ℝ) + 1)]

private lemma summable_inv_one_add_sq_int :
    Summable fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹ := by
  refine summable_of_sum_le (c := 2 * ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹)
    (fun _ ↦ by positivity) (fun u ↦ ?_)
  set s : Finset ℕ := u.image Int.natAbs
  set sPos : Finset ℤ := s.image Int.ofNat
  set sNeg : Finset ℤ := s.image (fun n : ℕ ↦ -(n : ℤ))
  have hsub : u ⊆ sPos ∪ sNeg := by
    intro m hm
    rcases Int.natAbs_eq m with h | h <;> simp only [Finset.mem_union, Finset.mem_image, sPos,
      sNeg, s]
    · exact Or.inl ⟨m.natAbs, ⟨m, hm, rfl⟩, h.symm⟩
    · exact Or.inr ⟨m.natAbs, ⟨m, hm, rfl⟩, h.symm⟩
  have h1 : ∑ m ∈ u, (1 + (m : ℝ) ^ 2)⁻¹ ≤ ∑ m ∈ sPos ∪ sNeg, (1 + (m : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  have h2 : ∑ m ∈ sPos ∪ sNeg, (1 + (m : ℝ) ^ 2)⁻¹ ≤
      (∑ m ∈ sPos, (1 + (m : ℝ) ^ 2)⁻¹) + (∑ m ∈ sNeg, (1 + (m : ℝ) ^ 2)⁻¹) := by
    have hinter : 0 ≤ ∑ m ∈ sPos ∩ sNeg, (1 + (m : ℝ) ^ 2)⁻¹ :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    linarith [Finset.sum_union_inter (f := fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹) (s₁ := sPos)
      (s₂ := sNeg)]
  have h3 : (∑ m ∈ sPos, (1 + (m : ℝ) ^ 2)⁻¹) ≤ ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Int.ofNat.inj h)]
    exact summable_inv_one_add_sq_nat.sum_le_tsum s (fun _ _ ↦ by positivity)
  have h4 : (∑ m ∈ sNeg, (1 + (m : ℝ) ^ 2)⁻¹) ≤ ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
    dsimp only [sNeg]
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    have heq : (∑ n ∈ s, (1 + ((-(n : ℤ) : ℤ) : ℝ) ^ 2)⁻¹) = ∑ n ∈ s, (1 + (n : ℝ) ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun n _ ↦ by simp
    rw [heq]
    exact summable_inv_one_add_sq_nat.sum_le_tsum s (fun _ _ ↦ by positivity)
  rw [two_mul]
  exact h1.trans (h2.trans (add_le_add h3 h4))

/-- If `Λ ⊆ ℂ` has bounded closed-disk counts and `β > 0`, then `Λ` is countable and
`∑_{z ∈ Λ} ‖z‖ * exp (-β * ‖z‖²) < ∞`. -/
theorem summable_norm_mul_exp_neg_sq_of_hasBoundedDiskCounts
    {Λ : Set ℂ} (hΛ : Complex.HasBoundedDiskCounts Λ) {β : ℝ} (hβ : 0 < β) :
    Λ.Countable ∧
      Summable fun z : Λ ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) := by
  obtain ⟨K, hK⟩ := hΛ.forall_radius zero_lt_one
  let cellCenter : ℤ × ℤ → ℂ := fun mn ↦ (mn.1 : ℂ) + (mn.2 : ℂ) * Complex.I
  let toCell : ℂ → ℤ × ℤ := fun z ↦ (round z.re, round z.im)
  have hmem_cell : ∀ z : ℂ, z ∈ Metric.closedBall (cellCenter (toCell z)) 1 := fun z ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hre : |z.re - (round z.re : ℝ)| ≤ 1 / 2 := abs_sub_round z.re
    have him : |z.im - (round z.im : ℝ)| ≤ 1 / 2 := abs_sub_round z.im
    have hsq : ‖z - cellCenter (toCell z)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cellCenter, toCell,
        Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add]
      simp only [← sq]
      have hre2 : (z.re - (round z.re : ℝ)) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have him2 : (z.im - (round z.im : ℝ)) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) him 2
      linarith
    nlinarith [norm_nonneg (z - cellCenter (toCell z))]
  have hcnt : Λ.Countable := by
    have hsub : Λ ⊆ ⋃ mn : ℤ × ℤ, (Λ ∩ Metric.closedBall (cellCenter mn) 1) := fun z hz ↦
      Set.mem_iUnion.mpr ⟨toCell z, hz, hmem_cell z⟩
    exact (Set.countable_iUnion fun mn ↦ (hK (cellCenter mn)).1.countable).mono hsub
  refine ⟨hcnt, ?_⟩
  have hprod_sum : Summable fun mn : ℤ × ℤ ↦
      (1 + (mn.1 : ℝ) ^ 2)⁻¹ * (1 + (mn.2 : ℝ) ^ 2)⁻¹ :=
    summable_inv_one_add_sq_int.mul_of_nonneg summable_inv_one_add_sq_int
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  set S : ℝ := ∑' mn : ℤ × ℤ, (1 + (mn.1 : ℝ) ^ 2)⁻¹ * (1 + (mn.2 : ℝ) ^ 2)⁻¹
  set c : ℝ := min 1 (β ^ 3 / 27)
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hpoint : ∀ z : ℂ, ‖z‖ * Real.exp (-β * ‖z‖ ^ 2) ≤
      (36 / c) * ((1 + ((toCell z).1 : ℝ) ^ 2)⁻¹ * (1 + ((toCell z).2 : ℝ) ^ 2)⁻¹) := fun z ↦ by
    set r : ℝ := ‖z‖
    have hr_nonneg : 0 ≤ r := norm_nonneg z
    have hr6 : r * (1 + r ^ 4) ≤ 2 * (1 + r ^ 6) := by
      rcases le_total r 1 with hr1 | hr1
      · have hr4 : r ^ 4 ≤ 1 := pow_le_one₀ hr_nonneg hr1
        nlinarith [pow_nonneg hr_nonneg 6]
      · have hr_le : r ≤ r ^ 6 := by
          calc r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ 6 := pow_le_pow_right₀ hr1 (by norm_num)
        have hr5_le : r ^ 5 ≤ r ^ 6 := pow_le_pow_right₀ hr1 (by norm_num)
        nlinarith
    have hexp_ge : c * (1 + r ^ 6) ≤ Real.exp (β * r ^ 2) := by
      have h1 : 1 + β * r ^ 2 / 3 ≤ Real.exp (β * r ^ 2 / 3) := by
        linarith [Real.add_one_le_exp (β * r ^ 2 / 3)]
      have h3 : (1 + β * r ^ 2 / 3) ^ 3 ≤ (Real.exp (β * r ^ 2 / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have hexp3 : (Real.exp (β * r ^ 2 / 3)) ^ 3 = Real.exp (β * r ^ 2) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have hpoly : 1 + (β ^ 3 / 27) * r ^ 6 ≤ (1 + β * r ^ 2 / 3) ^ 3 := by
        have hcube : (1 + β * r ^ 2 / 3) ^ 3 =
            1 + β * r ^ 2 + 3 * (β * r ^ 2 / 3) ^ 2 + (β ^ 3 / 27) * r ^ 6 := by ring
        rw [hcube]
        nlinarith [sq_nonneg (β * r ^ 2 / 3)]
      have hc1 : c ≤ 1 := min_le_left _ _
      have hc2 : c ≤ β ^ 3 / 27 := min_le_right _ _
      have hcr : c * (1 + r ^ 6) ≤ 1 + (β ^ 3 / 27) * r ^ 6 := by
        nlinarith [pow_nonneg hr_nonneg 6]
      exact hcr.trans (hpoly.trans (h3.trans_eq hexp3))
    have hdecay : r * Real.exp (-β * r ^ 2) ≤ (2 / c) * (1 + r ^ 4)⁻¹ := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h1 : r ≤ (2 / c) * (1 + r ^ 4)⁻¹ * (c * (1 + r ^ 6)) := by
        have hcne : c ≠ 0 := hc_pos.ne'
        have h14 : 1 + r ^ 4 ≠ 0 := by positivity
        rw [show (2 / c) * (1 + r ^ 4)⁻¹ * (c * (1 + r ^ 6)) =
          2 * (1 + r ^ 6) / (1 + r ^ 4) by field_simp [hcne, h14]]
        exact (le_div_iff₀ (by positivity)).mpr hr6
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
    have hround_sq : ∀ x : ℝ, |x| ≤ r → ((round x : ℤ) : ℝ) ^ 2 ≤ 2 * r ^ 2 + 2 :=
      fun x hx ↦ by
        have h1 : |((round x : ℤ) : ℝ) - x| ≤ 1 / 2 := by
          simpa [abs_sub_comm] using abs_sub_round x
        have h2 : |((round x : ℤ) : ℝ)| ≤ r + 1 / 2 := by
          have htri : |((round x : ℤ) : ℝ)| ≤ |((round x : ℤ) : ℝ) - x| + |x| := by
            simpa using abs_sub_le ((round x : ℤ) : ℝ) x 0
          linarith
        have h3 : ((round x : ℤ) : ℝ) ^ 2 ≤ (r + 1 / 2) ^ 2 := by
          rw [← sq_abs ((round x : ℤ) : ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith [sq_nonneg r]
    have hcell_bound : (1 + ((toCell z).1 : ℝ) ^ 2) * (1 + ((toCell z).2 : ℝ) ^ 2) ≤
        18 * (1 + r ^ 4) := by
      have hre1 : 1 + ((toCell z).1 : ℝ) ^ 2 ≤ 3 * (1 + r ^ 2) := by
        dsimp only [toCell]
        linarith [hround_sq z.re (Complex.abs_re_le_norm z), sq_nonneg r]
      have him1 : 1 + ((toCell z).2 : ℝ) ^ 2 ≤ 3 * (1 + r ^ 2) := by
        dsimp only [toCell]
        linarith [hround_sq z.im (Complex.abs_im_le_norm z), sq_nonneg r]
      have hmul : (1 + ((toCell z).1 : ℝ) ^ 2) * (1 + ((toCell z).2 : ℝ) ^ 2) ≤
          (3 * (1 + r ^ 2)) * (3 * (1 + r ^ 2)) :=
        mul_le_mul hre1 him1 (by positivity) (by positivity)
      have hsq4 : (1 + r ^ 2) ^ 2 ≤ 2 * (1 + r ^ 4) := by nlinarith [sq_nonneg (r ^ 2 - 1)]
      nlinarith
    have hinv : (1 + r ^ 4)⁻¹ ≤ 18 * ((1 + ((toCell z).1 : ℝ) ^ 2)⁻¹ *
        (1 + ((toCell z).2 : ℝ) ^ 2)⁻¹) := by
      rw [← mul_inv, ← inv_inv (18 : ℝ), ← mul_inv]
      refine inv_anti₀ (by positivity) (by linarith)
    exact hdecay.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring))
  refine summable_of_sum_le (c := (K : ℝ) * (36 / c) * S) (fun z ↦ by positivity) (fun u ↦ ?_)
  set g : Λ → ℤ × ℤ := fun z ↦ toCell (z : ℂ)
  set T : Finset (ℤ × ℤ) := u.image g
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz ↦ Finset.mem_image_of_mem g hz)
    (fun z : Λ ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2))]
  have hfiber : ∀ mn ∈ T,
      (∑ z ∈ u with g z = mn, ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2)) ≤
        (K : ℝ) * (36 / c) * ((1 + (mn.1 : ℝ) ^ 2)⁻¹ * (1 + (mn.2 : ℝ) ^ 2)⁻¹) := by
    intro mn _
    have hcard : ({z ∈ u | g z = mn} : Finset Λ).card ≤ K := by
      set fib := u.filter (fun z ↦ g z = mn)
      have hmap : ((fib.image Subtype.val : Finset ℂ) : Set ℂ) ⊆
          Λ ∩ Metric.closedBall (cellCenter mn) 1 := by
        intro w hw
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          fib] at hw
        rcases hw with ⟨z, ⟨_, hgz⟩, rfl⟩
        exact ⟨z.2, hgz ▸ hmem_cell (z : ℂ)⟩
      have hcard_eq : fib.card = (fib.image Subtype.val).card :=
        (Finset.card_image_of_injective fib Subtype.val_injective).symm
      rw [hcard_eq, ← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hmap (hK (cellCenter mn)).1).trans (hK (cellCenter mn)).2
    have hsum_le : ∑ z ∈ u with g z = mn, ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤
        ∑ _z ∈ u.filter (fun z ↦ g z = mn),
          (36 / c) * ((1 + (mn.1 : ℝ) ^ 2)⁻¹ * (1 + (mn.2 : ℝ) ^ 2)⁻¹) := by
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hgz : toCell (z : ℂ) = mn := (Finset.mem_filter.mp hz).2
      simpa [hgz] using hpoint (z : ℂ)
    refine hsum_le.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)) (by positivity)
  calc ∑ mn ∈ T, ∑ z ∈ u with g z = mn, ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2)
      ≤ ∑ mn ∈ T, (K : ℝ) * (36 / c) * ((1 + (mn.1 : ℝ) ^ 2)⁻¹ * (1 + (mn.2 : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum hfiber
    _ = (K : ℝ) * (36 / c) * ∑ mn ∈ T, (1 + (mn.1 : ℝ) ^ 2)⁻¹ * (1 + (mn.2 : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ (K : ℝ) * (36 / c) * S :=
        mul_le_mul_of_nonneg_left (hprod_sum.sum_le_tsum T (fun _ _ ↦ by positivity))
          (by positivity)

end Papers.arxiv_2308_00385

