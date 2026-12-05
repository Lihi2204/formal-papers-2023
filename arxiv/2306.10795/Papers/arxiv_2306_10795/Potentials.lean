module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Probability.Distributions.CircularLaw
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.Circle.Reciprocal
import TauCeti.Probability.Distributions.Beta.Quantile

/-!
# Logarithmic Potentials, Small-Ball Bounds, and Cauchy Transforms

Formalizes the uniform circle measure, logarithmic potentials, small-ball bounds, and Cauchy /
Herglotz–Riesz moments for `TauCeti.Probability.circularLaw` and
`Papers.arxiv_2306_10795.uniformCircleMeasure`. Layer-cake logarithmic and inverse-distance
moment bounds are developed in `Papers.arxiv_2306_10795.Moments`.

## Main declarations

* Circle measure: `Papers.arxiv_2306_10795.uniformCircleMeasure`,
  `Papers.arxiv_2306_10795.uniformCircleMeasure_neg`,
  `Papers.arxiv_2306_10795.map_rotation_uniformCircleMeasure`,
  `Papers.arxiv_2306_10795.uniformCircleMeasure_eq_map_haarAddCircle`,
  `Papers.arxiv_2306_10795.integrable_uniformCircleMeasure_iff_circleIntegrable`,
  `Papers.arxiv_2306_10795.integral_uniformCircleMeasure_eq_circleAverage`,
  `Papers.arxiv_2306_10795.uniformCircleMeasure_one_apply`,
  `Papers.arxiv_2306_10795.integral_radial_sub_uniformCircleMeasure_one`.
* Potentials & Cauchy/Herglotz–Riesz:
  `Papers.arxiv_2306_10795.integral_log_norm_sub_uniformCircleMeasure`,
  `Papers.arxiv_2306_10795.integral_log_norm_sub_uniformCircleMeasure_one`,
  `Papers.arxiv_2306_10795.integral_log_norm_sub_circularLaw`,
  `Papers.arxiv_2306_10795.integral_log_norm_sub_circularLaw_of_mem_closedBall`,
  `Papers.arxiv_2306_10795.integral_sub_inv_circularLaw`,
  `Papers.arxiv_2306_10795.integral_sub_inv_uniformCircleMeasure_one`,
  `Papers.arxiv_2306_10795.integral_norm_sub_sq_inv_uniformCircleMeasure_one`.
* Small-ball bounds: `Papers.arxiv_2306_10795.circularLaw_real_closedBall_le`,
  `Papers.arxiv_2306_10795.circularLaw_real_ball_le`,
  `Papers.arxiv_2306_10795.le_circularLaw_real_ball`,
  `Papers.arxiv_2306_10795.uniformCircleMeasure_one_real_ball_le`,
  `Papers.arxiv_2306_10795.uniformCircleMeasure_one_real_ball_le_two_mul`.

## Source correspondence

* `\eqref{potential}` (`main.tex:262-268`), disk potential (`main.tex:305, 616`), disk Cauchy
  (`main.tex:668`), circle Cauchy `\eqref{mean 1}` (`main.tex:889`), Herglotz–Riesz `\eqref{mean 2}`
  (`main.tex:890`).

## Formalization Notes

* None in these identities.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2306_10795

open TauCeti.Probability

/-! ### Section 1: Uniform Measure on a Circle -/

/-- Uniform probability measure on `sphere 0 |r|` in `ℂ`. -/
def uniformCircleMeasure (r : ℝ) : Measure ℂ :=
  (uniformSphereMeasure ℂ).map (fun u : sphere (0 : ℂ) 1 ↦ (r : ℂ) * (u : ℂ))

/-- Definitional unfolding lemma for `uniformCircleMeasure`. -/
theorem uniformCircleMeasure_def (r : ℝ) : uniformCircleMeasure r =
    (uniformSphereMeasure ℂ).map (fun u : sphere (0 : ℂ) 1 ↦ (r : ℂ) * (u : ℂ)) := rfl

/-- For every `r : ℝ`, `uniformCircleMeasure r` is a probability measure. -/
scoped instance isProbabilityMeasure_uniformCircleMeasure (r : ℝ) :
    IsProbabilityMeasure (uniformCircleMeasure r) := by
  rw [uniformCircleMeasure_def]; infer_instance

/-- At radius zero, `uniformCircleMeasure 0` is the Dirac mass at `0`. -/
@[simp]
theorem uniformCircleMeasure_zero : uniformCircleMeasure 0 = Measure.dirac 0 := by
  rw [uniformCircleMeasure_def, show (fun u : sphere (0 : ℂ) 1 ↦ ((0 : ℝ) : ℂ) * (u : ℂ)) =
    fun _ ↦ (0 : ℂ) by ext; simp, Measure.map_const, measure_univ, one_smul]

/-- Negating the radius leaves `uniformCircleMeasure` invariant. -/
theorem uniformCircleMeasure_neg (r : ℝ) : uniformCircleMeasure (-r) = uniformCircleMeasure r := by
  rw [uniformCircleMeasure_def, uniformCircleMeasure_def]
  let negMap : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ (E := ℂ)) fun x hx ↦ by simpa using hx
  have hinv := (LinearIsometryEquiv.neg ℝ (E := ℂ)).map_uniformSphereMeasure
  calc (uniformSphereMeasure ℂ).map (fun u : sphere (0 : ℂ) 1 ↦ ((-r : ℝ) : ℂ) * (u : ℂ))
      = ((uniformSphereMeasure ℂ).map negMap).map
          (fun u : sphere (0 : ℂ) 1 ↦ ((-r : ℝ) : ℂ) * (u : ℂ)) := by rw [hinv]
    _ = (uniformSphereMeasure ℂ).map (fun u : sphere (0 : ℂ) 1 ↦ (r : ℂ) * (u : ℂ)) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext u
        change ((-r : ℝ) : ℂ) * (-(u : ℂ)) = (r : ℂ) * (u : ℂ); push_cast; ring

/-- `uniformCircleMeasure r` is invariant under complex rotations by elements of `Circle`. -/
theorem map_rotation_uniformCircleMeasure (r : ℝ) (u : Circle) :
    (uniformCircleMeasure r).map (fun z : ℂ ↦ (u : ℂ) * z) = uniformCircleMeasure r := by
  let rotMap : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 :=
    Subtype.map (rotation u) fun x hx ↦ by simpa using hx
  have hinv : (uniformSphereMeasure ℂ).map rotMap = uniformSphereMeasure ℂ :=
    (rotation u).map_uniformSphereMeasure
  rw [uniformCircleMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  calc (uniformSphereMeasure ℂ).map
          ((fun z : ℂ ↦ (u : ℂ) * z) ∘ fun v : sphere (0 : ℂ) 1 ↦ (r : ℂ) * (v : ℂ))
      = ((uniformSphereMeasure ℂ).map rotMap).map
          (fun v : sphere (0 : ℂ) 1 ↦ (r : ℂ) * (v : ℂ)) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext v
        simp only [Function.comp_apply, rotMap, Subtype.map_coe, rotation_apply]; ring
    _ = _ := by rw [hinv]

/-- `uniformCircleMeasure r` is almost everywhere supported on `Metric.sphere 0 |r|`. -/
theorem ae_mem_sphere_abs_uniformCircleMeasure (r : ℝ) :
    ∀ᵐ x ∂uniformCircleMeasure r, x ∈ sphere (0 : ℂ) |r| := by
  rw [uniformCircleMeasure_def, ae_map_iff (p := (· ∈ sphere (0 : ℂ) |r|))
    (by fun_prop) isClosed_sphere.measurableSet]
  exact Filter.Eventually.of_forall fun u ↦ by simp [mem_sphere_zero_iff_norm.1 u.2]

/-- For `0 ≤ r`, `uniformCircleMeasure r` is almost everywhere supported on `Metric.sphere 0 r`. -/
theorem ae_mem_sphere_uniformCircleMeasure {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ x ∂uniformCircleMeasure r, x ∈ sphere (0 : ℂ) r := by
  simpa [abs_of_nonneg hr] using ae_mem_sphere_abs_uniformCircleMeasure r

/-- For `|r| ≤ 1`, `uniformCircleMeasure r` is almost everywhere supported on `closedBall 0 1`. -/
theorem ae_mem_closedBall_uniformCircleMeasure {r : ℝ} (hr : |r| ≤ 1) :
    ∀ᵐ x ∂uniformCircleMeasure r, x ∈ closedBall (0 : ℂ) 1 :=
  (ae_mem_sphere_abs_uniformCircleMeasure r).mono fun _ hx ↦
    sphere_subset_closedBall.trans (closedBall_subset_closedBall hr) hx

section HaarEquiv

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

/-- Pushforward description of `uniformCircleMeasure r` from `AddCircle.haarAddCircle`. -/
theorem uniformCircleMeasure_eq_map_haarAddCircle (r : ℝ) :
    uniformCircleMeasure r =
      AddCircle.haarAddCircle.map
        (fun θ : AddCircle (2 * Real.pi) ↦ (r : ℂ) * (AddCircle.homeomorphCircle' θ : ℂ)) := by
  let h : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hh : AddCircle.haarAddCircle.map h = uniformSphereMeasure ℂ :=
    map_homeomorphCircle'_haarAddCircle
  rw [uniformCircleMeasure_def, ← hh, Measure.map_map (by fun_prop) h.measurable]; rfl

/-- At `r = 1`, `uniformCircleMeasure 1` is the pushforward of `AddCircle.haarAddCircle`. -/
theorem uniformCircleMeasure_one_eq_map_haarAddCircle :
    uniformCircleMeasure 1 =
      AddCircle.haarAddCircle.map
        (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.homeomorphCircle' θ : ℂ)) := by
  simpa using uniformCircleMeasure_eq_map_haarAddCircle 1

private lemma integrable_haarAddCircle_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    (g : AddCircle (2 * Real.pi) → E) :
    Integrable g AddCircle.haarAddCircle ↔
      IntervalIntegrable (fun θ : ℝ ↦ g θ) volume 0 (2 * Real.pi) := by
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [hhaar, integrable_smul_measure (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.mpr two_pi_pos).ne')]
  let e := (AddCircle.measurableEquivIoc (2 * Real.pi) 0).symm
  have he : Integrable g volume ↔ Integrable (fun x : Ioc 0 (0 + 2 * Real.pi) ↦ g (e x))
      (Measure.comap Subtype.val volume) := by
    have heq : (volume.comap Subtype.val : Measure (Ioc 0 (0 + 2 * Real.pi))).map e = volume := by
      have hmp' : (volume : Measure (AddCircle (2 * Real.pi))).map e.symm =
          Measure.comap Subtype.val volume := (AddCircle.measurePreserving_equivIoc _).map_eq
      rw [← hmp', Measure.map_map e.measurable e.symm.measurable]; simp [e]
    rw [← heq]; exact integrable_map_equiv e g
  have hsub : Integrable (fun x : Ioc 0 (0 + 2 * Real.pi) ↦ g (e x))
      (Measure.comap Subtype.val volume) ↔
      IntegrableOn (fun θ : ℝ ↦ g θ) (Ioc 0 (0 + 2 * Real.pi)) volume := by
    have hemb : MeasurableEmbedding ((↑) : Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioc
    rw [IntegrableOn, ← map_comap_subtype_coe measurableSet_Ioc, hemb.integrable_map_iff]; rfl
  rw [he, hsub, zero_add, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]

end HaarEquiv

private lemma isClosedEmbedding_mul_coe {r : ℝ} (hr : r ≠ 0) :
    Topology.IsClosedEmbedding (fun u : sphere (0 : ℂ) 1 ↦ (r : ℂ) * (u : ℂ)) :=
  (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)).isClosedEmbedding.comp
    isClosed_sphere.isClosedEmbedding_subtypeVal

/-- Equivalence between `Integrable` against `uniformCircleMeasure r` and Mathlib's
`CircleIntegrable` on the circle of center `0` and radius `r`, for all `r : ℝ`. -/
theorem integrable_uniformCircleMeasure_iff_circleIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {r : ℝ} :
    Integrable f (uniformCircleMeasure r) ↔ CircleIntegrable f 0 r := by
  by_cases hr : r = 0
  · subst hr; simp only [uniformCircleMeasure_zero, CircleIntegrable, circleMap_zero_radius]
    exact ⟨fun _ ↦ by simpa only [Function.const_apply] using intervalIntegrable_const,
      fun _ ↦ integrable_dirac (by simp)⟩
  · rw [uniformCircleMeasure_def,
      (isClosedEmbedding_mul_coe hr).measurableEmbedding.integrable_map_iff]
    have hpi : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
    let h : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
    have hh : AddCircle.haarAddCircle.map h.toMeasurableEquiv = uniformSphereMeasure ℂ :=
      map_homeomorphCircle'_haarAddCircle
    rw [← hh, integrable_map_equiv h.toMeasurableEquiv,
      integrable_haarAddCircle_iff_intervalIntegrable]
    have heq : (fun θ : ℝ ↦
        f ((r : ℂ) * (h.toMeasurableEquiv (θ : AddCircle (2 * Real.pi)) : ℂ))) =
        fun θ ↦ f (circleMap 0 r θ) := by
      ext θ; change f ((r : ℂ) * (Circle.exp θ : ℂ)) = f (circleMap 0 r θ)
      simp [Circle.coe_exp, circleMap]
    change IntervalIntegrable
        (fun θ : ℝ ↦ f ((r : ℂ) * (h.toMeasurableEquiv (θ : AddCircle (2 * Real.pi)) : ℂ)))
        volume 0 (2 * Real.pi) ↔ CircleIntegrable f 0 r
    rw [heq, circleIntegrable_def]

/-- Integration against `uniformCircleMeasure r` coincides with `Real.circleAverage f 0 r` for all
`r : ℝ` and arbitrary `f : ℂ → E`, without measurability assumptions. -/
theorem integral_uniformCircleMeasure_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℂ → E) (r : ℝ) :
    ∫ x, f x ∂uniformCircleMeasure r = circleAverage f 0 r := by
  by_cases hr : r = 0
  · subst hr; simp [integral_dirac]
  · rw [uniformCircleMeasure_def, (isClosedEmbedding_mul_coe hr).integral_map]
    have hpi : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
    let h : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
    have hh : AddCircle.haarAddCircle.map h.toMeasurableEquiv = uniformSphereMeasure ℂ :=
      map_homeomorphCircle'_haarAddCircle
    rw [← hh, integral_map_equiv h.toMeasurableEquiv]
    have hto : ∀ θ : AddCircle (2 * Real.pi),
        (h θ : ℂ) = (AddCircle.toCircle (T := 2 * Real.pi) θ : ℂ) := by
      intro θ; induction θ using QuotientAddGroup.induction_on with | H x =>
      change (Circle.exp x : ℂ) =
        (AddCircle.toCircle (T := 2 * Real.pi) (x : AddCircle (2 * Real.pi)) : ℂ)
      rw [AddCircle.toCircle_apply_mk, div_self two_pi_pos.ne', one_mul]
    simp_rw [Homeomorph.toMeasurableEquiv_coe, hto]
    simpa only [add_zero] using AddCircle.integral_haarAddCircle_comp_toCircle f 0 r

/-- Angle-interval representation of `uniformCircleMeasure 1` on measurable sets. -/
theorem uniformCircleMeasure_one_apply (a : ℝ) {S : Set ℂ} (hS : MeasurableSet S) :
    (uniformCircleMeasure 1) S = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      volume {θ ∈ Ioc a (a + 2 * Real.pi) | (Circle.exp θ : ℂ) ∈ S} := by
  have hpi : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
  let h : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hh : AddCircle.haarAddCircle.map h = uniformSphereMeasure ℂ :=
    map_homeomorphCircle'_haarAddCircle
  have heq_map : uniformCircleMeasure 1 =
      AddCircle.haarAddCircle.map (fun θ : AddCircle (2 * Real.pi) ↦ (h θ : ℂ)) := by
    rw [uniformCircleMeasure_def, ← hh, Measure.map_map (by fun_prop) h.measurable]
    congr 1; ext θ; simp only [Function.comp_apply, Complex.ofReal_one, one_mul]
  have hφ_meas : Measurable (fun θ : AddCircle (2 * Real.pi) ↦ (h θ : ℂ)) :=
    (continuous_subtype_val.comp h.continuous).measurable
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  have hmp := (AddCircle.measurePreserving_mk (2 * Real.pi) a).measure_preimage
    (hS.preimage hφ_meas).nullMeasurableSet
  rw [heq_map, Measure.map_apply hφ_meas hS, hhaar, smul_apply, smul_eq_mul, ← hmp,
    Measure.restrict_apply' measurableSet_Ioc]
  congr 2; ext θ
  simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_ofPred_eq]; exact and_comm

/-- Rotational invariance of radial integrals `x ↦ f ‖z - x‖` wrt `uniformCircleMeasure 1`. -/
theorem integral_radial_sub_uniformCircleMeasure_one (f : ℝ → ℝ) {z : ℂ} (hz : z ≠ 0)
    (hf : AEStronglyMeasurable (fun x : ℂ ↦ f ‖z - x‖) (uniformCircleMeasure 1)) :
    ∫ x : ℂ, f ‖z - x‖ ∂uniformCircleMeasure 1 =
      ∫ x : ℂ, f ‖(‖z‖ : ℂ) - x‖ ∂uniformCircleMeasure 1 := by
  let u : Circle := ⟨z / (‖z‖ : ℂ), by simp [Submonoid.unitSphere, hz]⟩
  have hur : (u : ℂ) * (‖z‖ : ℂ) = z := by
    simp [u, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hz).ne')]
  conv_lhs => rw [← map_rotation_uniformCircleMeasure 1 u]
  have hf' : AEStronglyMeasurable (fun x : ℂ ↦ f ‖z - x‖)
      ((uniformCircleMeasure 1).map fun x : ℂ ↦ (u : ℂ) * x) := by
    simpa [map_rotation_uniformCircleMeasure] using hf
  rw [integral_map (measurable_const_mul _).aemeasurable hf']
  congr 1; ext x; conv_lhs => rw [← hur]
  rw [← mul_sub, norm_mul, show ‖(u : ℂ)‖ = 1 from mem_sphere_zero_iff_norm.1 u.2, one_mul]

/-! ### Section 2: Logarithmic Potential of `uniformCircleMeasure` -/

/-- For every `z : ℂ` and `r : ℝ`, `x ↦ Real.log ‖z - x‖` is integrable against
`uniformCircleMeasure r`. -/
theorem integrable_log_norm_sub_uniformCircleMeasure (z : ℂ) (r : ℝ) :
    Integrable (fun x ↦ Real.log ‖z - x‖) (uniformCircleMeasure r) := by
  rw [integrable_uniformCircleMeasure_iff_circleIntegrable,
    show (fun x : ℂ ↦ Real.log ‖z - x‖) = fun x ↦ Real.log ‖x - z‖ by ext x; rw [norm_sub_rev]]
  exact circleIntegrable_log_norm_sub_const r

/-- The logarithmic potential of `uniformCircleMeasure r` for `r > 0`:
`∫ x, Real.log ‖z - x‖ ∂uniformCircleMeasure r = if r ≤ ‖z‖ then Real.log ‖z‖ else Real.log r`. -/
theorem integral_log_norm_sub_uniformCircleMeasure {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ∫ x, Real.log ‖z - x‖ ∂uniformCircleMeasure r =
      if r ≤ ‖z‖ then Real.log ‖z‖ else Real.log r := by
  rw [integral_uniformCircleMeasure_eq_circleAverage,
    show (fun x : ℂ ↦ Real.log ‖z - x‖) = fun x ↦ Real.log ‖x - z‖ by ext x; rw [norm_sub_rev],
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne', zero_sub, norm_neg]
  split_ifs with hz
  · have hzpos : 0 < ‖z‖ := hr.trans_le hz
    have hge : 1 ≤ |r⁻¹ * ‖z‖| := by
      rw [abs_of_nonneg (by positivity), inv_mul_eq_div, one_le_div hr]; exact hz
    rw [posLog_eq_log hge, Real.log_mul (inv_ne_zero hr.ne') hzpos.ne', Real.log_inv]; ring
  · have hle : |r⁻¹ * ‖z‖| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), inv_mul_eq_div, div_le_one hr]; exact (not_le.1 hz).le
    rw [(posLog_eq_zero_iff _).2 hle, add_zero]

/-- At radius `1`, the logarithmic potential of `uniformCircleMeasure 1` equals
`max 0 (Real.log ‖z‖)`. -/
theorem integral_log_norm_sub_uniformCircleMeasure_one (z : ℂ) :
    ∫ x, Real.log ‖z - x‖ ∂uniformCircleMeasure 1 = max 0 (Real.log ‖z‖) := by
  rw [integral_log_norm_sub_uniformCircleMeasure zero_lt_one, Real.log_one]
  split_ifs with hz
  · exact (max_eq_right (Real.log_nonneg hz)).symm
  · rcases eq_or_ne z 0 with rfl | _
    · simp
    · exact (max_eq_left (Real.log_nonpos (norm_nonneg z) (not_le.1 hz).le)).symm

/-! ### Section 3: Disk Logarithmic Potential (`circularLaw`) -/

private lemma integrableOn_norm_sub_neg_one_ball (z : ℂ) :
    IntegrableOn (fun x : ℂ ↦ ‖z - x‖ ^ (-1 : ℝ)) (ball (0 : ℂ) 1) volume := by
  have hsub : ball (0 : ℂ) 1 ⊆ ball z (‖z‖ + 1) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
      _ < 1 + ‖z‖ := by linarith [show ‖x‖ < 1 by simpa using hx]
      _ = ‖z‖ + 1 := by ring
  have hdim : -(Module.finrank ℝ ℂ : ℝ) < (-1 : ℝ) := by rw [Complex.finrank_real_complex]; norm_num
  exact (TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) hdim z
    (R := ‖z‖ + 1)).mono_set hsub

/-- For every `z : ℂ`, `x ↦ Real.log ‖z - x‖` is integrable against `circularLaw`. -/
theorem integrable_log_norm_sub_circularLaw (z : ℂ) :
    Integrable (fun x ↦ Real.log ‖z - x‖) circularLaw := by
  rw [circularLaw_eq_smul_restrict]; refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  refine ((integrableOn_const (C := max (Real.log (‖z‖ + 1)) 0) (hs := measure_ball_lt_top.ne)).add
    (integrableOn_norm_sub_neg_one_ball z)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [Real.norm_eq_abs, Pi.add_apply]; rcases eq_or_ne (z - x) 0 with hzx | hzx
  · simp [hzx]
  have hpos : 0 < ‖z - x‖ := norm_pos_iff.mpr hzx
  rcases le_total 1 ‖z - x‖ with hge | hlt
  · have hzx_le : ‖z - x‖ ≤ ‖z‖ + 1 :=
      (norm_sub_le z x).trans (by linarith [show ‖x‖ < 1 by simpa using hx])
    rw [abs_of_nonneg (Real.log_nonneg hge)]
    exact (Real.log_le_log hpos hzx_le).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  · rw [abs_of_nonpos (Real.log_nonpos hpos.le hlt), ← Real.log_inv, Real.rpow_neg_one]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hpos), le_max_right (Real.log (‖z‖ + 1)) 0]

private lemma circularLaw_eq_map_prod :
    circularLaw = ((uniformSphereMeasure ℂ).prod (betaMeasure 2 1)).map
      (fun p : sphere (0 : ℂ) 1 × ℝ ↦ (p.2 : ℂ) * (p.1 : ℂ)) := by
  let e : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let Φ : ℂ → sphere (0 : ℂ) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e (x - 0), ‖x - 0‖ / 1)
  let Ψ : sphere (0 : ℂ) 1 × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * (p.1 : ℂ)
  have hprod := map_sphereDirection_prod_uniformBallMeasure (E := ℂ) e 0 zero_lt_one
  rw [← circularLaw_def, Complex.finrank_real_complex] at hprod
  change circularLaw.map Φ = (uniformSphereMeasure ℂ).prod (betaMeasure 2 1) at hprod
  have hΦ : Measurable Φ := ((TauCeti.measurable_sphereDirection e).comp
    (measurable_id.sub_const 0)).prodMk (Continuous.measurable (by fun_prop))
  have hΨ : Measurable Ψ := ((Complex.continuous_ofReal.comp continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst)).measurable
  have hcomp : Ψ ∘ Φ = id := by
    ext x; simp only [Function.comp_apply, Ψ, Φ, sub_zero, div_one, id_eq]
    exact TauCeti.norm_smul_sphereDirection (e := e) x
  calc circularLaw = circularLaw.map (Ψ ∘ Φ) := by rw [hcomp, Measure.map_id]
    _ = ((uniformSphereMeasure ℂ).prod (betaMeasure 2 1)).map Ψ := by
        rw [← Measure.map_map hΨ hΦ, hprod]

/-- The `Beta(1, 1)` density equals `1` on `(0, 1)`. -/
theorem betaPDFReal_one_one_eq_one {u : ℝ} (hu : u ∈ Ioo 0 1) : betaPDFReal 1 1 u = 1 := by
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul, one_add_one_eq_two,
      Real.Gamma_two, div_one]
  rw [betaPDFReal, ite_eq_left (mem_Ioo.mp hu), hbeta]; norm_num

/-- The logarithmic potential of `circularLaw` on all of `ℂ`:
`∫ x, Real.log ‖z - x‖ ∂circularLaw = if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖`. -/
theorem integral_log_norm_sub_circularLaw (z : ℂ) :
    ∫ x, Real.log ‖z - x‖ ∂circularLaw =
      if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖ := by
  have : IsProbabilityMeasure (betaMeasure 2 1) := isProbabilityMeasureBeta two_pos one_pos
  have : IsProbabilityMeasure (betaMeasure 1 1) := isProbabilityMeasureBeta one_pos one_pos
  let Ψ : sphere (0 : ℂ) 1 × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * (p.1 : ℂ)
  have hΨ : Measurable Ψ := ((Complex.continuous_ofReal.comp continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst)).measurable
  have hlog_aesm : AEStronglyMeasurable (fun x : ℂ ↦ Real.log ‖z - x‖)
      (((uniformSphereMeasure ℂ).prod (betaMeasure 2 1)).map Ψ) :=
    (Real.measurable_log.comp (continuous_norm.comp
      (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
  have hI : Integrable (fun p : sphere (0 : ℂ) 1 × ℝ ↦ Real.log ‖z - Ψ p‖)
      ((uniformSphereMeasure ℂ).prod (betaMeasure 2 1)) := by
    refine (integrable_map_measure hlog_aesm hΨ.aemeasurable).1 ?_
    rw [← circularLaw_eq_map_prod]; exact integrable_log_norm_sub_circularLaw z
  have hprod_int : ∫ x, Real.log ‖z - x‖ ∂circularLaw =
      ∫ t : ℝ, (∫ u : sphere (0 : ℂ) 1,
          Real.log ‖z - (t : ℂ) * (u : ℂ)‖ ∂uniformSphereMeasure ℂ) ∂betaMeasure 2 1 := by
    conv_lhs => rw [circularLaw_eq_map_prod]
    rw [integral_map hΨ.aemeasurable hlog_aesm]; exact integral_prod_symm _ hI
  have hinner : ∀ᵐ (t : ℝ) ∂betaMeasure 2 1,
      (∫ u : sphere (0 : ℂ) 1, Real.log ‖z - (t : ℂ) * (u : ℂ)‖ ∂uniformSphereMeasure ℂ) =
        if t ≤ ‖z‖ then Real.log ‖z‖ else Real.log t := by
    filter_upwards [ae_mem_Ioo_betaMeasure 2 1] with (t : ℝ) ht
    have hclosed := (isClosedEmbedding_mul_coe ht.1.ne').integral_map (μ := uniformSphereMeasure ℂ)
      (fun x : ℂ ↦ Real.log ‖z - x‖)
    change ∫ x : ℂ, Real.log ‖z - x‖ ∂uniformCircleMeasure t = _ at hclosed
    rw [← hclosed, integral_log_norm_sub_uniformCircleMeasure ht.1 z]
  rw [hprod_int, integral_congr_ae hinner]
  split_ifs with hz
  · let a : ℝ := ‖z‖
    have ha0 : 0 ≤ a := norm_nonneg z; have ha1 : a ^ 2 ≤ 1 := by nlinarith [hz, ha0]
    have hsq_law : (betaMeasure 2 1).map (fun t : ℝ ↦ t ^ 2) = betaMeasure 1 1 := by
      have h := betaMeasure_map_sq_one_right (a := 2) two_pos
      rw [show (2 : ℝ) / 2 = 1 by norm_num] at h; exact h
    let g : ℝ → ℝ := fun u ↦ if u ≤ a ^ 2 then Real.log a else (1 / 2 : ℝ) * Real.log u
    have hcongr_sq : (fun t : ℝ ↦ if t ≤ a then Real.log a else Real.log t) =ᵐ[betaMeasure 2 1]
        fun t ↦ g (t ^ 2) := by
      filter_upwards [ae_mem_Ioo_betaMeasure 2 1] with t ht
      have hle_iff : t ≤ a ↔ t ^ 2 ≤ a ^ 2 :=
        ⟨fun h ↦ pow_le_pow_left₀ ht.1.le h 2, fun h ↦ by nlinarith [ht.1, ha0]⟩
      simp only [g, hle_iff]; split_ifs
      · rfl
      · rw [Real.log_pow]; ring
    have hsplit1 : IntervalIntegrable g volume 0 (a ^ 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg a)).2 <|
        (integrableOn_const (C := Real.log a) (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun u hu ↦ by simp [g, hu.2]) measurableSet_Ioc
    have hsplit2 : IntervalIntegrable g volume (a ^ 2) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).2 <| IntegrableOn.congr_fun
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).1
          intervalIntegral.intervalIntegrable_log').const_mul (1 / 2 : ℝ))
        (fun u hu ↦ by simp [g, not_le.mpr hu.1]) measurableSet_Ioc
    have heq_on : (fun u : ℝ ↦ betaPDFReal 1 1 u • g u) = (Ioo (0 : ℝ) 1).indicator g := by
      ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hu, smul_eq_mul, betaPDFReal_one_one_eq_one hu, one_mul]
      · rw [indicator_of_notMem hu, betaPDFReal,
          ite_eq_right (fun h ↦ absurd (mem_Ioo.mpr h) hu), zero_smul]
    have hg_int : Integrable g ((betaMeasure 2 1).map (fun t : ℝ ↦ t ^ 2)) := by
      rw [hsq_law, integrable_betaMeasure_iff one_pos one_pos, heq_on,
        integrable_indicator_iff measurableSet_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact hsplit1.trans hsplit2
    rw [integral_congr_ae hcongr_sq, ← integral_map (by fun_prop) hg_int.aestronglyMeasurable,
      hsq_law, integral_betaMeasure_eq one_pos one_pos, heq_on,
      integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2]
    have int1 : ∫ u in (0 : ℝ)..a ^ 2, g u = a ^ 2 * Real.log a := by
      have hc : ∫ u in (0 : ℝ)..a ^ 2, g u = ∫ _ in (0 : ℝ)..a ^ 2, Real.log a :=
        intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le (sq_nonneg a)] at hu; simp [g, hu.2]
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have int2 : ∫ u in a ^ 2..1, g u = (1 / 2 : ℝ) * (-(a ^ 2 * Real.log (a ^ 2)) - 1 + a ^ 2) := by
      have hl : ∫ u in a ^ 2..1, g u = ∫ u in a ^ 2..1, (1 / 2 : ℝ) * Real.log u :=
        intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le ha1] at hu; simp [g, not_le.mpr hu.1]
      rw [hl, intervalIntegral.integral_const_mul, integral_log]; simp [Real.log_one]
    rw [int1, int2, Real.log_pow]; push_cast; ring
  · have hconst : (fun t : ℝ ↦ if t ≤ ‖z‖ then Real.log ‖z‖ else Real.log t) =ᵐ[betaMeasure 2 1]
        fun _ ↦ Real.log ‖z‖ := (ae_mem_Ioo_betaMeasure 2 1).mono fun t ht ↦
      ite_eq_left (ht.2.le.trans (not_le.1 hz).le)
    rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]

/-- Inside the closed unit disk, the logarithmic potential of `circularLaw` equals
`-(1 - ‖z‖ ^ 2) / 2`. -/
theorem integral_log_norm_sub_circularLaw_of_mem_closedBall
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∫ x, Real.log ‖z - x‖ ∂circularLaw = -(1 - ‖z‖ ^ 2) / 2 := by
  rw [integral_log_norm_sub_circularLaw z, ite_eq_left (by simpa using hz)]; ring

/-! ### Section 4: Small-Ball Bounds -/

/-- Upper small-ball bound for `circularLaw` on closed balls:
`circularLaw.real (closedBall z t) ≤ t ^ 2` for all `z : ℂ` and `0 ≤ t`. -/
theorem circularLaw_real_closedBall_le (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    circularLaw.real (closedBall z t) ≤ t ^ 2 := by
  rw [circularLaw_eq_smul_restrict, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.restrict_apply isClosed_closedBall.measurableSet]
  have hle : volume (closedBall z t ∩ ball (0 : ℂ) 1) ≤ volume (closedBall z t) :=
    measure_mono inter_subset_left
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul (sq_nonneg t)] at hle
  calc Real.pi⁻¹ * (volume (closedBall z t ∩ ball (0 : ℂ) 1)).toReal
      ≤ Real.pi⁻¹ * (t ^ 2 * Real.pi) := mul_le_mul_of_nonneg_left
        (ENNReal.toReal_le_of_le_ofReal (by positivity) hle) (by positivity)
    _ = t ^ 2 := by field_simp [Real.pi_pos.ne']

/-- Upper small-ball bound for `circularLaw` on open balls:
`circularLaw.real (ball z t) ≤ t ^ 2` for all `z : ℂ` and `0 ≤ t`. -/
theorem circularLaw_real_ball_le (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    circularLaw.real (ball z t) ≤ t ^ 2 :=
  (measureReal_mono ball_subset_closedBall).trans (circularLaw_real_closedBall_le z ht)

/-- Lower small-ball bound for `circularLaw`: for all `z ∈ closedBall 0 1` and `0 ≤ t ≤ 2`,
`(1 / 4 : ℝ) * t ^ 2 ≤ circularLaw.real (ball z t)`. -/
theorem le_circularLaw_real_ball {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    (1 / 4 : ℝ) * t ^ 2 ≤ circularLaw.real (ball z t) := by
  rcases ht0.eq_or_lt with rfl | ht
  · simp
  have hz_norm : ‖z‖ ≤ 1 := by simpa using hz
  have hex : ∃ c : ℂ, ball c (t / 2) ⊆ ball z t ∩ ball (0 : ℂ) 1 := by
    by_cases hzn : ‖z‖ ≤ t / 2
    · exact ⟨0, fun w hw ↦ ⟨by
        rw [mem_ball, dist_eq_norm] at hw ⊢
        calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
          _ < t / 2 + t / 2 := add_lt_add_of_lt_of_le (by simpa using hw) hzn
          _ = t := by ring,
        by rw [mem_ball, dist_zero_right] at hw ⊢; linarith⟩⟩
    · push Not at hzn; let c : ℂ := ((‖z‖ - t / 2) / ‖z‖ : ℝ) • z
      have hzc_pos : 0 < ‖z‖ := (by linarith : (0 : ℝ) < t / 2).trans hzn
      have hc_norm : ‖c‖ = ‖z‖ - t / 2 := by
        rw [show c = ((‖z‖ - t / 2) / ‖z‖ : ℝ) • z from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by linarith) hzc_pos.le), div_mul_cancel₀ _ hzc_pos.ne']
      have hcz : dist c z = t / 2 := by
        have hsub : c - z = (-(t / 2) / ‖z‖ : ℝ) • z := by
          simp only [c, real_smul]; push_cast; field_simp [hzc_pos.ne']; ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_pos (by linarith : 0 < t / 2), abs_of_pos hzc_pos, div_mul_cancel₀ _ hzc_pos.ne']
      refine ⟨c, fun w hw ↦ ⟨by rw [mem_ball] at hw ⊢; linarith [dist_triangle w c z], ?_⟩⟩
      rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - c) + c‖ := by ring_nf
        _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
        _ < t / 2 + (‖z‖ - t / 2) := by linarith [hc_norm]
        _ ≤ 1 := by linarith
  rcases hex with ⟨c, hc⟩
  rw [circularLaw_eq_smul_restrict, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.restrict_apply measurableSet_ball]
  have hvol : ENNReal.ofReal ((t / 2) ^ 2 * Real.pi) ≤ volume (ball z t ∩ ball (0 : ℂ) 1) := by
    rw [← show volume (ball c (t / 2)) = ENNReal.ofReal ((t / 2) ^ 2 * Real.pi) by
      rw [Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]]
    exact measure_mono hc
  have hvol_real : (t / 2) ^ 2 * Real.pi ≤ (volume (ball z t ∩ ball (0 : ℂ) 1)).toReal :=
    (ENNReal.toReal_ofReal (by positivity)).symm.trans_le <|
      ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne hvol
  calc (1 / 4 : ℝ) * t ^ 2 = Real.pi⁻¹ * ((t / 2) ^ 2 * Real.pi) := by
        field_simp [Real.pi_pos.ne']; ring
    _ ≤ Real.pi⁻¹ * (volume (ball z t ∩ ball (0 : ℂ) 1)).toReal :=
        mul_le_mul_of_nonneg_left hvol_real (by positivity)

/-- Upper small-ball bound for `uniformCircleMeasure 1`:
`(uniformCircleMeasure 1).real (ball z t) ≤ t` for all `z : ℂ` and `0 ≤ t`. -/
theorem uniformCircleMeasure_one_real_ball_le (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (uniformCircleMeasure 1).real (ball z t) ≤ t := by
  by_cases ht1 : 1 ≤ t
  · exact (measureReal_mono (subset_univ _)).trans (probReal_univ.trans_le ht1)
  have ht_lt : t < 1 := not_le.1 ht1
  by_cases hz : z = 0
  · subst hz
    have hdisj : Disjoint (ball (0 : ℂ) t) (sphere (0 : ℂ) 1) :=
      Set.disjoint_left.2 fun x hx hxs ↦ by
        rw [mem_ball_zero_iff] at hx; rw [mem_sphere_zero_iff_norm] at hxs; linarith
    have hnull : (uniformCircleMeasure 1) (ball (0 : ℂ) t) = 0 :=
      measure_mono_null hdisj.subset_compl_right
        (ae_iff.1 (ae_mem_sphere_uniformCircleMeasure zero_le_one))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact ht
  let u : Circle := ⟨z / (‖z‖ : ℂ), by simp [Submonoid.unitSphere, hz]⟩
  let r : ℝ := ‖z‖
  have hr : 0 < r := norm_pos_iff.2 hz
  have huz : (u : ℂ) * (r : ℂ) = z := by
    simp [u, r, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hpre_rot : (fun x : ℂ ↦ (u : ℂ) * x) ⁻¹' ball z t = ball (r : ℂ) t := by
    ext x; simp only [mem_preimage, mem_ball, dist_eq_norm]
    rw [← huz, ← mul_sub, norm_mul, show ‖(u : ℂ)‖ = 1 from mem_sphere_zero_iff_norm.1 u.2, one_mul]
  have hmeas_rot : (uniformCircleMeasure 1) (ball z t) =
      (uniformCircleMeasure 1) (ball (r : ℂ) t) := by
    conv_lhs => rw [← map_rotation_uniformCircleMeasure 1 u]
    rw [Measure.map_apply (measurable_const_mul _) measurableSet_ball, hpre_rot]
  rw [measureReal_def, hmeas_rot, uniformCircleMeasure_one_apply (-Real.pi) measurableSet_ball,
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hsub : {θ ∈ Ioc (-Real.pi) Real.pi | (Circle.exp θ : ℂ) ∈ ball (r : ℂ) t} ⊆
      Ioo (-(Real.pi / 2 * t)) (Real.pi / 2 * t) := by
    intro θ ⟨hθI, hθA⟩
    have hnorm : ‖(Circle.exp θ : ℂ) - (r : ℂ)‖ < t := mem_ball_iff_norm.1 hθA
    have hsq : (Real.cos θ - r) ^ 2 + Real.sin θ ^ 2 < t ^ 2 := by
      have hre : ((Circle.exp θ : ℂ) - (r : ℂ)).re = Real.cos θ - r := by
        simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have him : ((Circle.exp θ : ℂ) - (r : ℂ)).im = Real.sin θ := by
        simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      have hnsq : Complex.normSq ((Circle.exp θ : ℂ) - (r : ℂ)) =
          ‖(Circle.exp θ : ℂ) - (r : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [Complex.normSq_apply, hre, him, ← sq, ← sq] at hnsq
      rw [hnsq]; exact pow_lt_pow_left₀ hnorm (norm_nonneg _) two_ne_zero
    have hcos_sq := Real.cos_sq_add_sin_sq θ
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h2 : r ^ 2 + (1 - t ^ 2) ≥ 2 * r * Real.sqrt (1 - t ^ 2) := by
      nlinarith [sq_nonneg (r - Real.sqrt (1 - t ^ 2)), Real.sq_sqrt h1t]
    have hcos_gt : Real.sqrt (1 - t ^ 2) < Real.cos θ := by nlinarith
    have hcos_pos : 0 < Real.cos θ := lt_of_le_of_lt (Real.sqrt_nonneg _) hcos_gt
    have htheta_abs : |θ| < Real.pi / 2 := by
      rw [abs_lt]; refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
      · push Not at hle; rw [← Real.cos_neg θ] at hcos_pos
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : Real.pi / 2 ≤ -θ)
          (by linarith [hθI.1, Real.pi_pos])]
      · push Not at hle
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hθI.2, Real.pi_pos])]
    have hsin_lt : |Real.sin θ| < t := by
      have hsq_cos : 1 - t ^ 2 < Real.cos θ ^ 2 :=
        (Real.sq_sqrt h1t).symm ▸ pow_lt_pow_left₀ hcos_gt (Real.sqrt_nonneg _) two_ne_zero
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ht]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hjordan : 2 / Real.pi * |θ| ≤ |Real.sin θ| := by
      have hmul := Real.mul_le_sin (abs_nonneg θ) htheta_abs.le; have hbd := abs_le.1 htheta_abs.le
      rcases le_or_gt 0 θ with hθ0 | hθ0
      · rw [abs_of_nonneg hθ0] at hmul ⊢
        rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0
          (by linarith [hbd.2, Real.pi_pos]))]
      · rw [abs_of_neg hθ0] at hmul ⊢
        rw [← abs_neg (Real.sin θ), ← Real.sin_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 hθ0.le)
            (by linarith [hbd.1, Real.pi_pos]))]
        exact hmul
    exact abs_lt.1 <| by
      have hpi_pos := Real.pi_pos
      calc |θ| = (Real.pi / 2) * (2 / Real.pi * |θ|) := by field_simp [hpi_pos.ne']
        _ ≤ (Real.pi / 2) * |Real.sin θ| := mul_le_mul_of_nonneg_left hjordan (by positivity)
        _ < (Real.pi / 2) * t := mul_lt_mul_of_pos_left hsin_lt (by positivity)
  have hfin : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      volume {θ ∈ Ioc (-Real.pi) Real.pi | (Circle.exp θ : ℂ) ∈ ball (r : ℂ) t} ≤
      ENNReal.ofReal (t / 2) := by
    calc (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          volume {θ ∈ Ioc (-Real.pi) Real.pi | (Circle.exp θ : ℂ) ∈ ball (r : ℂ) t}
        ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            volume (Ioo (-(Real.pi / 2 * t)) (Real.pi / 2 * t)) := by gcongr
      _ = ENNReal.ofReal (t / 2) := by
          rw [Real.volume_Ioo, show Real.pi / 2 * t - -(Real.pi / 2 * t) = Real.pi * t by ring,
            ← ENNReal.ofReal_inv_of_pos two_pi_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_pos.ne']
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hfin).trans (by linarith)

/-- Factor-2 upper small-ball bound for `uniformCircleMeasure 1`:
`(uniformCircleMeasure 1).real (ball z t) ≤ 2 * t` for all `z : ℂ` and `0 ≤ t`. -/
theorem uniformCircleMeasure_one_real_ball_le_two_mul (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (uniformCircleMeasure 1).real (ball z t) ≤ 2 * t :=
  (uniformCircleMeasure_one_real_ball_le z ht).trans (by linarith)

/-! ### Section 5: Cauchy Transforms and Herglotz–Riesz Second Moment -/

/-- For every `z : ℂ`, `x ↦ (z - x)⁻¹` is integrable against `circularLaw`. -/
theorem integrable_sub_inv_circularLaw (z : ℂ) :
    Integrable (fun x : ℂ ↦ (z - x)⁻¹) circularLaw := by
  rw [circularLaw_eq_smul_restrict]
  refine (integrableOn_norm_sub_neg_one_ball z |>.mono' (by fun_prop) ?_).smul_measure
    ENNReal.ofReal_ne_top
  filter_upwards with x; simp [Real.rpow_neg_one]

/-- The Cauchy transform of `circularLaw` inside the open unit disk:
`∫ x, (z - x)⁻¹ ∂circularLaw = starRingEnd ℂ z` for all `z ∈ Metric.ball 0 1`. -/
theorem integral_sub_inv_circularLaw {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ x : ℂ, (z - x)⁻¹ ∂circularLaw = starRingEnd ℂ z := by
  have : IsProbabilityMeasure (betaMeasure 2 1) := isProbabilityMeasureBeta two_pos one_pos
  have hz1 : ‖z‖ < 1 := by simpa using hz
  let Ψ : sphere (0 : ℂ) 1 × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * (p.1 : ℂ)
  have hΨ : Measurable Ψ := ((Complex.continuous_ofReal.comp continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst)).measurable
  have hinv_aesm : AEStronglyMeasurable (fun x : ℂ ↦ (z - x)⁻¹)
      (((uniformSphereMeasure ℂ).prod (betaMeasure 2 1)).map Ψ) :=
    (measurable_id.const_sub z).inv.aestronglyMeasurable
  have hI : Integrable (fun p : sphere (0 : ℂ) 1 × ℝ ↦ (z - Ψ p)⁻¹)
      ((uniformSphereMeasure ℂ).prod (betaMeasure 2 1)) := by
    refine (integrable_map_measure hinv_aesm hΨ.aemeasurable).1 ?_
    rw [← circularLaw_eq_map_prod]; exact integrable_sub_inv_circularLaw z
  have hprod_int : ∫ x : ℂ, (z - x)⁻¹ ∂circularLaw =
      ∫ t : ℝ, (∫ u : sphere (0 : ℂ) 1, (z - (t : ℂ) * (u : ℂ))⁻¹ ∂uniformSphereMeasure ℂ)
        ∂betaMeasure 2 1 := by
    conv_lhs => rw [circularLaw_eq_map_prod]
    rw [integral_map hΨ.aemeasurable hinv_aesm]; exact integral_prod_symm _ hI
  have hac : betaMeasure 2 1 ≪ volume := by
    rw [betaMeasure_eq_withDensity_ofReal]; exact withDensity_absolutelyContinuous _ _
  have hbeta_ne : ∀ᵐ (t : ℝ) ∂betaMeasure 2 1, t ≠ ‖z‖ :=
    ae_iff.2 (by simpa using hac (measure_singleton ‖z‖))
  have hinner : ∀ᵐ (t : ℝ) ∂betaMeasure 2 1,
      (∫ u : sphere (0 : ℂ) 1, (z - (t : ℂ) * (u : ℂ))⁻¹ ∂uniformSphereMeasure ℂ) =
        if t < ‖z‖ then z⁻¹ else 0 := by
    filter_upwards [ae_mem_Ioo_betaMeasure 2 1, hbeta_ne] with (t : ℝ) ht hne
    have hclosed := (isClosedEmbedding_mul_coe ht.1.ne').integral_map (μ := uniformSphereMeasure ℂ)
      (fun x : ℂ ↦ (z - x)⁻¹)
    change ∫ x : ℂ, (z - x)⁻¹ ∂uniformCircleMeasure t = _ at hclosed
    rw [← hclosed, integral_uniformCircleMeasure_eq_circleAverage, circleAverage_def,
      TauCeti.integral_circleMap_sub_inv ht.1 hne.symm]
    split_ifs
    · have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hpi]
    · simp
  rw [hprod_int, integral_congr_ae hinner,
    show (fun t : ℝ ↦ if t < ‖z‖ then z⁻¹ else 0) = (Iio ‖z‖).indicator (fun _ ↦ z⁻¹) by
      ext t; simp [indicator], integral_indicator measurableSet_Iio, setIntegral_const]
  have hreal_Iio : (betaMeasure 2 1).real (Iio ‖z‖) = ‖z‖ ^ 2 := by
    have hIic : (betaMeasure 2 1) (Iio ‖z‖) = (betaMeasure 2 1) (Iic ‖z‖) := by
      rw [← Iio_union_right, measure_union (disjoint_singleton_right.2 (lt_irrefl _))
        (measurableSet_singleton _), hac (measure_singleton ‖z‖), add_zero]
    rw [measureReal_def, hIic, ← measureReal_def, ← cdf_eq_real,
      cdf_betaMeasure_one_right two_pos ⟨norm_nonneg z, hz1.le⟩]; norm_cast
  rw [hreal_Iio, Complex.real_smul]; by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [Complex.ofReal_pow, ← Complex.mul_conj' z]; field_simp [hz0]

/-- For `z ∈ Metric.ball 0 1`, `x ↦ (z - x)⁻¹` is integrable against `uniformCircleMeasure 1`. -/
theorem integrable_sub_inv_uniformCircleMeasure_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun x : ℂ ↦ (z - x)⁻¹) (uniformCircleMeasure 1) := by
  rw [integrable_uniformCircleMeasure_iff_circleIntegrable]
  refine (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_).circleIntegrable'
  rw [abs_one, mem_sphere_zero_iff_norm] at hx
  exact sub_ne_zero.mpr fun h ↦ by subst h; linarith [show ‖z‖ < 1 from by simpa using hz]

/-- The Cauchy transform of `uniformCircleMeasure 1` vanishes inside the open unit disk. -/
theorem integral_sub_inv_uniformCircleMeasure_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ x : ℂ, (z - x)⁻¹ ∂uniformCircleMeasure 1 = 0 := by
  rw [integral_uniformCircleMeasure_eq_circleAverage, circleAverage_def]
  have hz1 : ‖z‖ < 1 := by simpa using hz
  rw [TauCeti.integral_circleMap_sub_inv zero_lt_one hz1.ne, ite_eq_right (not_lt.2 hz1.le),
    smul_zero]

/-- For `z ∈ Metric.ball 0 1`, `x ↦ (‖z - x‖ ^ 2)⁻¹` is integrable against
`uniformCircleMeasure 1`. -/
theorem integrable_norm_sub_sq_inv_uniformCircleMeasure_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun x : ℂ ↦ (‖z - x‖ ^ 2)⁻¹) (uniformCircleMeasure 1) := by
  rw [integrable_uniformCircleMeasure_iff_circleIntegrable]
  refine (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_).circleIntegrable'
  rw [abs_one, mem_sphere_zero_iff_norm] at hx
  exact pow_ne_zero 2 <| norm_ne_zero_iff.mpr <| sub_ne_zero.mpr fun h ↦ by
    subst h; linarith [show ‖z‖ < 1 from by simpa using hz]

/-- The Herglotz–Riesz second moment of `uniformCircleMeasure 1` inside the open unit disk:
`∫ x, (‖z - x‖ ^ 2)⁻¹ ∂uniformCircleMeasure 1 = (1 - ‖z‖ ^ 2)⁻¹`. -/
theorem integral_norm_sub_sq_inv_uniformCircleMeasure_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ x : ℂ, (‖z - x‖ ^ 2)⁻¹ ∂uniformCircleMeasure 1 = (1 - ‖z‖ ^ 2)⁻¹ := by
  rw [integral_uniformCircleMeasure_eq_circleAverage]
  have hc : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (closedBall (0 : ℂ) 1) :=
    fun _ _ ↦ InnerProductSpace.harmonicAt_const 1
  have hpoisson := hc.circleAverage_poissonKernel_smul hz
  have hsphere : EqOn (poissonKernel 0 z • fun _ : ℂ ↦ (1 : ℝ))
      (fun x : ℂ ↦ (1 - ‖z‖ ^ 2) * (‖z - x‖ ^ 2)⁻¹) (sphere (0 : ℂ) |1|) := by
    intro x hx; rw [abs_one, mem_sphere_zero_iff_norm] at hx
    change poissonKernel 0 z x * 1 = (1 - ‖z‖ ^ 2) * (‖z - x‖ ^ 2)⁻¹
    simp only [mul_one, poissonKernel_def, sub_zero, hx, one_pow]; rw [norm_sub_rev x z]; ring
  rw [circleAverage_congr_sphere hsphere] at hpoisson
  simp_rw [← smul_eq_mul (a := 1 - ‖z‖ ^ 2), circleAverage_fun_smul, smul_eq_mul] at hpoisson
  exact eq_inv_of_mul_eq_one_right hpoisson

/-- Real specialization of the Herglotz–Riesz second moment for `r ∈ [0, 1)`. -/
theorem integral_real_sub_norm_sq_inv_uniformCircleMeasure_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ x : ℂ, (‖(r : ℂ) - x‖ ^ 2)⁻¹ ∂uniformCircleMeasure 1 = (1 - r ^ 2)⁻¹ := by
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by simpa [abs_of_nonneg hr0] using hr1
  simpa [abs_of_nonneg hr0] using integral_norm_sub_sq_inv_uniformCircleMeasure_one hz


end Papers.arxiv_2306_10795
