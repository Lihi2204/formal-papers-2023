module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.TimeZeroTraces
public import Papers.arxiv_2305_15356.SlitGreenTheorem

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Density

/-!
# Distributional Divergence and Curl of the Time-Zero Kaden Velocity Field

Formalization under standard Lean axioms of the distributional divergence-free and curl identities
for $v_\alpha$ from Section 3 (`\label{trzy}`, Proposition 3.1 `\label{wlasnosci}`) of
Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* `timeZeroVelocity_weak_div_zero`: $\mathrm{div}\,v_\alpha = 0$ in $\mathcal{D}'(\mathbb{R}^2)$
  for $0 < \alpha < 1$.
* `timeZeroVelocity_weak_curl_eq`: $\mathrm{curl}\,v_\alpha = \omega_0$ in
  $\mathcal{D}'(\mathbb{R}^2)$ for $0 < \alpha < 1$.

## Source correspondence

* Section 3, Proposition 3.1: `timeZeroVelocity_weak_div_zero`,
  `timeZeroVelocity_weak_curl_eq`.

## Formalization Notes

None in these statements.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval Real ENNReal

/-! ### Circular L^1 decay and distributional Green integration -/

private lemma tendsto_circle_l1_timeZeroVelocity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖)
      (𝓝[>] 0) (𝓝 0) := by
  let C_α : ℝ := Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2)
  have hupper : Tendsto (fun r : ℝ ↦ (Real.pi + (1 / 2) * C_α) * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using
        ((Real.continuous_rpow_const hα0.le).continuousAt (x := (0 : ℝ))).tendsto
    simpa using (ht0.mono_left nhdsWithin_le_nhds).const_mul (Real.pi + (1 / 2) * C_α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact intervalIntegral.integral_nonneg (by positivity)
      fun _ _ ↦ mul_nonneg hr.le (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨_, _, _, _, hint2, hint1⟩ :=
      integrableOn_circle_v_and_norm_sq (timeZeroVelocity_slitVortexSheet hα0 hα1) hr
    have hrhs_int : IntervalIntegrable (fun θ : ℝ ↦
        (1 / 2) * r ^ α + ((1 / 2) * r ^ (1 - α)) *
          (r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖ ^ 2))
        volume 0 (2 * Real.pi) :=
      intervalIntegrable_const.add (hint2.const_mul _)
    refine (intervalIntegral.integral_mono_on (by positivity)
      hint1 hrhs_int fun θ _ ↦ ?_).trans_eq ?_
    · set a : ℝ := ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖
      have hsq : 0 ≤ (r ^ (α / 2) - r ^ (1 - α / 2) * a) ^ 2 := sq_nonneg _
      have hr1 : r ^ (α / 2) * r ^ (1 - α / 2) = r := by
        rw [← Real.rpow_add hr, show α / 2 + (1 - α / 2) = 1 by ring, Real.rpow_one]
      have hr2 : (r ^ (α / 2)) ^ 2 = r ^ α := by
        rw [sq, ← Real.rpow_add hr, show α / 2 + α / 2 = α by ring]
      have hr3 : (r ^ (1 - α / 2)) ^ 2 * a ^ 2 = r ^ (1 - α) * (r * a ^ 2) := by
        rw [sq, ← Real.rpow_add hr, show 1 - α / 2 + (1 - α / 2) = 2 - α by ring,
          ← mul_assoc, ← Real.rpow_add_one hr.ne', show 1 - α + 1 = 2 - α by ring]
      have hprod : r ^ (α / 2) * (r ^ (1 - α / 2) * a) = r * a := by rw [← mul_assoc, hr1]
      nlinarith [sq_nonneg (r ^ (1 - α / 2))]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint2.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, timeZeroVelocity_circle_l2_eq hα0 hα1 hr]
    have hrpow_mul : r ^ (1 - α) * r ^ (2 * α - 1) = r ^ α := by
      rw [← Real.rpow_add hr, show 1 - α + (2 * α - 1) = α by ring]
    dsimp [C_α]
    calc 2 * Real.pi * ((1 / 2) * r ^ α) +
          (1 / 2) * r ^ (1 - α) *
            (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2) * r ^ (2 * α - 1))
        = Real.pi * r ^ α +
            ((1 / 2) * (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2))) *
              (r ^ (1 - α) * r ^ (2 * α - 1)) := by ring
      _ = (Real.pi + (1 / 2) * (Real.pi * α ^ 2 / (2 * Real.sin (Real.pi * α) ^ 2))) *
            r ^ α := by rw [hrpow_mul]; ring

private lemma pointwiseDiv_neg_smul_perp
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : DifferentiableAt ℝ v x)
    (hcurl : planarCurl2D v x = 0) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ -(ψ y • perp (v y))) x =
      ⟪v x, EuclideanSpace.rotQuarterFinTwoₗᵢ
        (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x)⟫_ℝ := by
  have hψ : DifferentiableAt ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
    (ψ.contDiff.differentiable (by simp)).differentiableAt
  have hv0 : DifferentiableAt ℝ (fun y ↦ v y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp x hv
  have hv1 : DifferentiableAt ℝ (fun y ↦ v y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp x hv
  have hperp_diff : DifferentiableAt ℝ perp (v x) := by
    have heq : perp = ⇑EuclideanSpace.rotQuarterFinTwoₗᵢ := funext perp_eq_rotQuarterFinTwoₗᵢ
    rw [heq]; exact EuclideanSpace.rotQuarterFinTwoₗᵢ.differentiableAt
  have hF_diff : DifferentiableAt ℝ (fun y ↦ -(ψ y • perp (v y))) x :=
    (hψ.smul (hperp_diff.comp x hv)).neg
  have hfd_coord : ∀ i : Fin 2,
      ((fderiv ℝ (fun y ↦ -(ψ y • perp (v y))) x) (EuclideanSpace.single i 1)) i =
        fderiv ℝ (fun y ↦ -(ψ y • perp (v y)) i) x (EuclideanSpace.single i 1) := fun i ↦
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF_diff.hasFDerivAt).fderiv.symm
  have hfd_v : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ v y i) x = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ v x) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  have hc0 : (fun y ↦ -(ψ y • perp (v y)) 0) = fun y ↦ ψ y * v y 1 := by
    ext y; simp [perp_apply_zero]
  have hc1 : (fun y ↦ -(ψ y • perp (v y)) 1) = fun y ↦ -(ψ y * v y 0) := by
    ext y; simp [perp_apply_one]
  have hm0 : HasFDerivAt (fun y ↦ ψ y * v y 1) _ x := hψ.hasFDerivAt.mul hv1.hasFDerivAt
  have hm1 : HasFDerivAt (fun y ↦ -(ψ y * v y 0)) _ x :=
    (hψ.hasFDerivAt.mul hv0.hasFDerivAt).neg
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, hfd_coord 0, hfd_coord 1,
    hc0, hc1, hm0.fderiv, hm1.fderiv]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, hfd_v, ContinuousLinearMap.comp_apply]
  have hcurl' : ((fderiv ℝ v x) (EuclideanSpace.single 0 1)) 1 -
      ((fderiv ℝ v x) (EuclideanSpace.single 1 1)) 0 = 0 := by
    change TauCeti.PDE.scalarCurl2D v x = 0 at hcurl
    rwa [TauCeti.PDE.scalarCurl2D_def] at hcurl
  rw [← perp_eq_rotQuarterFinTwoₗᵢ, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [perp_apply_zero, perp_apply_one, gradient_apply_zero, gradient_apply_one,
    RCLike.inner_apply, conj_trivial, PiLp.proj_apply]
  linear_combination ψ x * hcurl'

private lemma tendsto_setIntegral_closedBall_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    Tendsto (fun r : ℝ ↦ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, f x)
      (𝓝[>] 0) (𝓝 0) := by
  have hev_eq :
      (fun r : ℝ ↦ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, f x) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).indicator f x := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hR)] with r (hrR : r < R)
    rw [setIntegral_indicator measurableSet_closedBall,
      inter_eq_self_of_subset_right (Metric.closedBall_subset_ball hrR)]
  rw [tendsto_congr' hev_eq]
  have hzero : (0 : ℝ) = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, (0 : ℝ) := by simp
  conv_rhs => rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_closedBall)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hf.norm ?_
  have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R), x ≠ 0 := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))
    simp only [mem_ofPred_eq, not_imp, not_ne_iff] at hx; exact hx.2
  filter_upwards [hae0] with x hx0
  have hio : {r : ℝ | r < ‖x‖} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Iio (a := ‖x‖)).mem_nhds (norm_pos_iff.mpr hx0)
  have hio' : {r : ℝ | r < ‖x‖} ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds hio
  refine (tendsto_const_nhds (f := 𝓝[>] (0 : ℝ)) (x := (0 : ℝ))).congr' ?_
  filter_upwards [hio'] with r (hrx : r < ‖x‖)
  refine (indicator_of_notMem ?_ f).symm
  simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hrx]

private lemma tendsto_setIntegral_Ioi_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun r : ℝ ↦ ∫ s in Ioi r, f s) (𝓝[>] 0) (𝓝 (∫ s in Ioi 0, f s)) := by
  have hev_eq :
      (fun r : ℝ ↦ ∫ s in Ioi r, f s) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ ∫ s in Ioi (0 : ℝ), (Ioi r).indicator f s := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hr.le)]
  rw [tendsto_congr' hev_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hf.norm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun s (hs : 0 < s) ↦ (tendsto_const_nhds (x := f s)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs)] with r hrs
  exact (indicator_of_mem (mem_Ioi.mpr hrs) f).symm

private lemma integral_timeZeroVorticityMeasure {α : ℝ} (hα0 : 0 < α)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    (∫ x, (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂(timeZeroVorticityMeasure α)) =
      ∫ s in Ioi (0 : ℝ), α * s ^ (α - 1) * ψ !₂[s, 0] := by
  rw [timeZeroVorticityMeasure_def]
  have hw_meas : AEMeasurable (fun s : ℝ ↦ α * s ^ (α - 1)) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_const.mul (measurable_id.pow_const (α - 1))).aemeasurable
  have hw_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s : ℝ ↦ α * s ^ (α - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ hs
    exact mul_nonneg hα0.le (Real.rpow_nonneg hs.out.le _)
  rw [integral_map measurable_slitEmbed.aemeasurable ψ.continuous.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal hw_meas hw_nonneg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ smul_eq_mul _ _

private lemma tendsto_circle_flux_zero {α M_ψ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hH_cont : ContinuousOn H halfLineSlitᶜ)
    (hH_bound : ∀ x, ‖H x‖ ≤ M_ψ * ‖timeZeroVelocity α x‖) :
    Tendsto
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ⟪H (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) := by
  have hsheet := timeZeroVelocity_slitVortexSheet hα0 hα1
  have hcirc_upper : Tendsto
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        M_ψ * (r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul := (tendsto_circle_l1_timeZeroVelocity hα0 hα1).const_mul M_ψ
    rw [mul_zero] at hmul
    exact hmul.congr fun r ↦ (intervalIntegral.integral_const_mul _ _).symm
  have habs_le : ∀ {r : ℝ} (hr : 0 < r),
      |∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ⟪H (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        M_ψ * (r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖) := by
    intro r hr
    obtain ⟨_, _, _, _, _, hint1⟩ := integrableOn_circle_v_and_norm_sq hsheet hr
    have hpt_le : ∀ θ : ℝ,
        |r * ⟪H (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ| ≤
          M_ψ * (r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖) := by
      intro θ
      rw [abs_mul, abs_of_pos hr]
      have he_norm : ‖-ofComplex (circleMap 0 1 θ)‖ = 1 := by
        rw [norm_neg, norm_ofComplex, norm_circleMap_zero, abs_one]
      have hinner : |⟪H (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ| ≤
          M_ψ * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖ := by
        simpa [he_norm] using (abs_real_inner_le_norm (H (ofComplex (circleMap 0 r θ)))
          (-ofComplex (circleMap 0 1 θ))).trans
          (mul_le_mul_of_nonneg_right (hH_bound _) (by simp [he_norm]))
      calc r * |⟪H (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ|
          ≤ r * (M_ψ * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖) :=
            mul_le_mul_of_nonneg_left hinner hr.le
        _ = M_ψ * (r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖) := by ring
    have hint_lhs : IntervalIntegrable (fun θ : ℝ ↦
        r * ⟪H (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ)
        volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      have hx_cont : Continuous (fun θ : ℝ ↦ ofComplex (circleMap 0 r θ)) := by
        have h : (fun θ : ℝ ↦ ofComplex (circleMap 0 r θ)) = fun θ ↦ polarPoint (r, θ) :=
          funext fun θ ↦ (polarPoint_def (r, θ)).symm
        rw [h]; exact contDiff_polarPoint.continuous.comp (continuous_const.prodMk continuous_id)
      have he_cont : Continuous (fun θ : ℝ ↦ -ofComplex (circleMap 0 1 θ)) := by
        have h : (fun θ : ℝ ↦ -ofComplex (circleMap 0 1 θ)) = fun θ ↦ -polarPoint (1, θ) :=
          funext fun θ ↦ by rw [polarPoint_def]
        rw [h]
        exact (contDiff_polarPoint.continuous.comp (continuous_const.prodMk continuous_id)).neg
      have hae_sub :
          Ioc 0 (2 * Real.pi) =ᵐ[volume] Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · refine measure_mono_null (t := ({Real.pi, 2 * Real.pi} : Set ℝ)) ?_
            ((Set.toFinite ({Real.pi, 2 * Real.pi} : Set ℝ)).measure_zero volume)
          rintro θ ⟨hIoc, hnot⟩
          by_contra hne
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
          apply hnot
          rcases lt_or_gt_of_ne hne.1 with hlt | hgt
          · exact Or.inl ⟨hIoc.1, hlt⟩
          · exact Or.inr ⟨hgt, lt_of_le_of_ne hIoc.2 hne.2⟩
        · have hsub : Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) ⊆ Ioc 0 (2 * Real.pi) := by
            rintro θ (h1 | h2)
            · exact ⟨h1.1, h1.2.le.trans (by linarith [Real.pi_pos])⟩
            · exact ⟨lt_trans Real.pi_pos h2.1, h2.2.le⟩
          rw [Set.sdiff_eq_empty.mpr hsub]; simp
      have hcont_H : ContinuousOn (fun θ : ℝ ↦ H (ofComplex (circleMap 0 r θ)))
          (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) := by
        refine hH_cont.comp hx_cont.continuousOn fun θ hθ hmem ↦ ?_
        rw [← polarPoint_def (r, θ)] at hmem
        obtain ⟨_, hx1⟩ := mem_halfLineSlit_iff.mp hmem
        rw [polarPoint_apply_one] at hx1
        have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp hx1).resolve_left hr.ne'
        rcases hθ with h1 | h2
        · exact (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2).ne' hsin0
        · have hneg : Real.sin (θ - 2 * Real.pi) < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h2.2]) (by linarith [h2.1])
          rwa [Real.sin_sub_two_pi, hsin0, lt_self_iff_false] at hneg
      have haesm_H : AEStronglyMeasurable (fun θ : ℝ ↦ H (ofComplex (circleMap 0 r θ)))
          (volume.restrict (Ioc 0 (2 * Real.pi))) := by
        rw [Measure.restrict_congr_set hae_sub]
        exact hcont_H.aestronglyMeasurable (isOpen_Ioo.union isOpen_Ioo).measurableSet
      have hint1_ioc : IntegrableOn
          (fun θ : ℝ ↦ r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖)
          (Ioc 0 (2 * Real.pi)) := by
        rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      exact (hint1_ioc.const_mul M_ψ).mono'
        (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (haesm_H.prodMk he_cont.aestronglyMeasurable)).const_mul r)
        (Eventually.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hpt_le θ)
    exact (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans
      (intervalIntegral.integral_mono_on (by positivity)
        hint_lhs.abs (hint1.const_mul M_ψ) fun θ _ ↦ hpt_le θ)
  have hcirc_lower : Tendsto
      (fun r : ℝ ↦ -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        M_ψ * (r * ‖timeZeroVelocity α (ofComplex (circleMap 0 r θ))‖)))
      (𝓝[>] 0) (𝓝 0) := by
    have hn := hcirc_upper.neg; rwa [neg_zero] at hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcirc_lower hcirc_upper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact neg_le_of_abs_le (habs_le hr)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact le_of_abs_le (habs_le hr)

private lemma continuous_grad_testFunction
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Continuous (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  have heq : ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x) := rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
    (ψ.contDiff.continuous_fderiv (by simp))

private lemma exists_testFunction_ball_bound
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∃ R M_ψ M_g : ℝ, 0 < R ∧ 0 ≤ M_ψ ∧ 0 ≤ M_g ∧
      tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball 0 R ∧
      (∀ x, |ψ x| ≤ M_ψ) ∧
      (∀ x, ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ≤ M_g) := by
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mp
      ψ.hasCompactSupport.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp_R : tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨M_ψ0, hM_ψ0⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
  obtain ⟨M_g0, hM_g0⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).exists_bound_of_continuousOn
      (continuous_grad_testFunction ψ).continuousOn
  refine ⟨R, max M_ψ0 0, max M_g0 0, hR_pos, le_max_right _ _, le_max_right _ _, htsupp_R, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
    · exact (hM_ψ0 x hx).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (Metric.ball_subset_closedBall (htsupp_R h)))]
  · intro x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
    · exact (hM_g0 x hx).trans (le_max_left _ _)
    · simp [gradient, fderiv_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (Metric.ball_subset_closedBall (htsupp_R h)))]

private lemma integrableOn_ball_inner_timeZeroVelocity {α R M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M)
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW_cont : Continuous W) (hW_bound : ∀ x, ‖W x‖ ≤ M) :
    IntegrableOn (fun x ↦ ⟪timeZeroVelocity α x, W x⟫_ℝ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  have hv_aesm : AEStronglyMeasurable (timeZeroVelocity α)
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
    (aestronglyMeasurable_of_continuousOn_halfLineSlit_compl
      (timeZeroVelocity_contDiffOn hα0 hα1).continuousOn).mono_measure Measure.restrict_le_self
  have haesm : AEStronglyMeasurable (fun x ↦ ⟪timeZeroVelocity α x, W x⟫_ℝ)
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
    continuous_inner.comp_aestronglyMeasurable (hv_aesm.prodMk hW_cont.aestronglyMeasurable)
  have hdom : IntegrableOn (fun x ↦ M * (‖timeZeroVelocity α x‖ ^ 2 + 1))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    (((timeZeroVelocity_locallyIntegrable_sq hα0 hα1).integrableOn_isCompact
      (isCompact_closedBall 0 R)).add
      (integrableOn_const (hs := (isCompact_closedBall 0 R).measure_lt_top.ne))).const_mul M
  refine IntegrableOn.mono_set (hdom.mono' haesm (Eventually.of_forall fun x ↦ ?_))
    Metric.ball_subset_closedBall
  rw [Real.norm_eq_abs]
  have h1 : |⟪timeZeroVelocity α x, W x⟫_ℝ| ≤ ‖timeZeroVelocity α x‖ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hW_bound x) (norm_nonneg _))
  have h2 : ‖timeZeroVelocity α x‖ ≤ ‖timeZeroVelocity α x‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖timeZeroVelocity α x‖ - 1)]
  calc |⟪timeZeroVelocity α x, W x⟫_ℝ| ≤ ‖timeZeroVelocity α x‖ * M := h1
    _ ≤ (‖timeZeroVelocity α x‖ ^ 2 + 1) * M := mul_le_mul_of_nonneg_right h2 hM
    _ = M * (‖timeZeroVelocity α x‖ ^ 2 + 1) := by ring

private lemma slit_annulus_green_to_whole_plane {α R M_ψ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hR_pos : 0 < R)
    {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hint_ball : IntegrableOn J (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
    (houtside : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ, J x = 0)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (FPlus FMinus : ℝ → EuclideanSpace ℝ (Fin 2))
    (hF_smooth : ContDiffOn ℝ 1 F halfLineSlitᶜ)
    (hF_upper : ContinuousOn (upperSlitExt F FPlus) {x | 0 < x 0 ∧ 0 ≤ x 1})
    (hF_lower : ContinuousOn (lowerSlitExt F FMinus) {x | 0 < x 0 ∧ x 1 ≤ 0})
    (hF_supp : ∀ x, R ≤ ‖x‖ → F x = 0)
    (hF_slit_supp : ∀ s ≥ R, FPlus s = 0 ∧ FMinus s = 0)
    (hF_bound : ∀ x, ‖F x‖ ≤ M_ψ * ‖timeZeroVelocity α x‖)
    (slitJump : ℝ → ℝ) (hslit_int : IntegrableOn slitJump (Ioi 0))
    (hjump_eq : ∀ s > 0, FPlus s 1 - FMinus s 1 = slitJump s)
    (hae_div : ∀ r, (TauCeti.PDE.pointwiseDiv F) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r)] J) :
    -(∫ x, J x) = ∫ s in Ioi (0 : ℝ), slitJump s := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtside]
  have hsum_tendsto :=
    ((tendsto_setIntegral_closedBall_zero hR_pos hint_ball).neg.sub
      (tendsto_circle_flux_zero hα0 hα1 hF_smooth.continuousOn hF_bound)).add
      (tendsto_setIntegral_Ioi_zero hslit_int)
  rw [show -(0 : ℝ) - 0 + ∫ s in Ioi (0 : ℝ), slitJump s = ∫ s in Ioi (0 : ℝ), slitJump s by ring]
    at hsum_tendsto
  have hev_const :
      (fun r : ℝ ↦
        (-(∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, J x) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            r * ⟪F (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ) +
        ∫ s in Ioi r, slitJump s) =ᶠ[𝓝[>] 0]
      fun _ : ℝ ↦ -∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, J x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hR_pos)] with
      r (hr : 0 < r) (hrR : r < R)
    have hgreen := integral_annulus_pointwiseDiv_eq hr hrR
      hF_smooth hF_upper hF_lower hF_supp hF_slit_supp
      ((hint_ball.mono_set Set.sdiff_subset).congr (hae_div r).symm)
    rw [MeasureTheory.integral_congr_ae (hae_div r),
      setIntegral_congr_fun measurableSet_Ioi
        (fun s hs ↦ hjump_eq s (hr.trans (mem_Ioi.mp hs)))] at hgreen
    have hsplit_ball : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, J x) =
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, J x) +
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, J x) := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
        (hint_ball.mono_set (Metric.closedBall_subset_ball hrR))
        (hint_ball.mono_set Set.sdiff_subset),
        union_sdiff_cancel (Metric.closedBall_subset_ball hrR)]
    linarith
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) hsum_tendsto

private lemma testFunction_notMem_tsupport_of_norm_ge
    {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)} {R : ℝ}
    (htsupp_R : tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball 0 R)
    {x : EuclideanSpace ℝ (Fin 2)} (hxR : R ≤ ‖x‖) :
    x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hx ↦ by
  have hb := htsupp_R hx; rw [Metric.mem_ball, dist_zero_right] at hb; linarith

private lemma testFunction_notMem_tsupport_fst_of_ge
    {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)} {R s : ℝ}
    (hR_pos : 0 < R) (htsupp_R : tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball 0 R)
    (hsR : R ≤ s) :
    (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) ∉
      tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hx ↦ by
  have hb := htsupp_R hx
  rw [Metric.mem_ball, dist_zero_right, norm_finTwo_fst, abs_of_nonneg (hR_pos.le.trans hsR)] at hb
  linarith

private lemma upperSlitExt_smul_congr
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {fPlus : ℝ → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ x, g x = φ x • L (f x)) (x : EuclideanSpace ℝ (Fin 2)) :
    upperSlitExt g (fun s ↦ φ !₂[s, 0] • L (fPlus s)) x =
      φ x • L (upperSlitExt f fPlus x) := by
  by_cases hx1 : x 1 = 0
  · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
    rw [upperSlitExt_of_zero hx1, upperSlitExt_of_zero hx1, ← hxeq]
  · rw [upperSlitExt_of_ne hx1, upperSlitExt_of_ne hx1, hg x]

private lemma lowerSlitExt_smul_congr
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {fMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ x, g x = φ x • L (f x)) (x : EuclideanSpace ℝ (Fin 2)) :
    lowerSlitExt g (fun s ↦ φ !₂[s, 0] • L (fMinus s)) x =
      φ x • L (lowerSlitExt f fMinus x) := by
  by_cases hx1 : x 1 = 0
  · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
    rw [lowerSlitExt_of_zero hx1, lowerSlitExt_of_zero hx1, ← hxeq]
  · rw [lowerSlitExt_of_ne hx1, lowerSlitExt_of_ne hx1, hg x]

/-! ### Distributional divergence and curl theorems (Proposition 3.1) -/

/-- Distributional divergence-free property
$\int_{\mathbb{R}^2} \langle v_\alpha(x), \nabla \psi(x) \rangle\,dx = 0$ for all
$\psi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R})$ and $0 < \alpha < 1$. -/
theorem timeZeroVelocity_weak_div_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫ x, ⟪timeZeroVelocity α x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  obtain ⟨hv_smooth, hv_dc, hv_upper, hv_lower, hv_eq_norm, _, _⟩ :=
    (slitVortexSheet_iff _ _ _).mp (timeZeroVelocity_slitVortexSheet hα0 hα1)
  obtain ⟨R, M_ψ, M_g, hR_pos, _, hM_g_nn, htsupp_R, hM_ψ, hM_g⟩ :=
    exists_testFunction_ball_bound ψ
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ ψ x • timeZeroVelocity α x
  let GPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ψ !₂[s, 0] • timeZeroVPlus α s
  let GMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ψ !₂[s, 0] • timeZeroVMinus α s
  have h_eq := slit_annulus_green_to_whole_plane hα0 hα1 hR_pos
    (integrableOn_ball_inner_timeZeroVelocity hα0 hα1 hM_g_nn (continuous_grad_testFunction ψ) hM_g)
    (fun x hx ↦ by
      simp [gradient, fderiv_eq_zero_of_notMem_tsupport fun h ↦ hx (htsupp_R h)])
    G GPlus GMinus
    ((ψ.contDiff.of_le (by simp)).contDiffOn.smul (hv_smooth.of_le (by simp)))
    ((ψ.continuous.continuousOn.smul hv_upper).congr fun x _ ↦
      upperSlitExt_smul_congr (L := ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl) x)
    ((ψ.continuous.continuousOn.smul hv_lower).congr fun x _ ↦
      lowerSlitExt_smul_congr (L := ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl) x)
    (fun x hxR ↦ by
      simp [G, image_eq_zero_of_notMem_tsupport
        (testFunction_notMem_tsupport_of_norm_ge htsupp_R hxR)])
    (fun s hsR ↦ by
      simp [GPlus, GMinus, image_eq_zero_of_notMem_tsupport
        (testFunction_notMem_tsupport_fst_of_ge hR_pos htsupp_R hsR)])
    (fun x ↦ by
      dsimp only [G]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM_ψ x) (norm_nonneg _))
    (fun _ ↦ (0 : ℝ)) integrableOn_zero
    (fun s hs ↦ by simp [GPlus, GMinus, hv_eq_norm s hs])
    (fun r ↦ by
      rw [Filter.EventuallyEq, ae_restrict_iff'
        (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)]
      filter_upwards [ae_mem_halfLineSlit_compl] with x hx _
      exact pointwiseDiv_smul_testFunction ψ
        ((hv_smooth.differentiableOn (by simp)).differentiableAt
          (isOpen_halfLineSlit_compl.mem_nhds hx)) (hv_dc x hx).1)
  rw [integral_zero] at h_eq; linarith

/-- Distributional curl identity
$-\int_{\mathbb{R}^2} \langle v_\alpha(x), \nabla^\perp \psi(x) \rangle\,dx =
\int_{\mathbb{R}^2} \psi(x)\,d\omega_0(x)$ for all
$\psi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R})$ and $0 < \alpha < 1$. -/
theorem timeZeroVelocity_weak_curl_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    -∫ x, ⟪timeZeroVelocity α x,
        EuclideanSpace.rotQuarterFinTwoₗᵢ (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x)⟫_ℝ =
      ∫ x, (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂(timeZeroVorticityMeasure α) := by
  obtain ⟨hv_smooth, hv_dc, hv_upper, hv_lower, _, _, _⟩ :=
    (slitVortexSheet_iff _ _ _).mp (timeZeroVelocity_slitVortexSheet hα0 hα1)
  obtain ⟨R, M_ψ, M_g, hR_pos, _, hM_g_nn, htsupp_R, hM_ψ, hM_g⟩ :=
    exists_testFunction_ball_bound ψ
  let L_neg : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap
  have hL_eq : ∀ w, L_neg w = -perp w := fun w ↦ by
    change -EuclideanSpace.rotQuarterFinTwoₗᵢ w = -perp w
    rw [perp_eq_rotQuarterFinTwoₗᵢ]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ -(ψ x • perp (timeZeroVelocity α x))
  let FPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -(ψ !₂[s, 0] • perp (timeZeroVPlus α s))
  let FMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -(ψ !₂[s, 0] • perp (timeZeroVMinus α s))
  have hslit_int : IntegrableOn (fun s : ℝ ↦ α * s ^ (α - 1) * ψ !₂[s, 0]) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le]
    refine IntegrableOn.union ?_ ?_
    · have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := α - 1)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le] at hi
      refine (hi.const_mul (α * M_ψ)).mono' ?_ ?_
      · have hc : ContinuousOn (fun s : ℝ ↦ α * s ^ (α - 1) * ψ !₂[s, 0]) (Ioc 0 R) :=
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id
              fun _ (hs : _ ∈ Ioc 0 R) ↦ Or.inl hs.1.ne')).mul
            (ψ.continuous.comp (by
              have heq : (fun s : ℝ ↦ (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) =
                  fun s : ℝ ↦ s • EuclideanSpace.single 0 1 := funext finTwo_fst_eq_smul
              rw [heq]; fun_prop)).continuousOn
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα0,
          abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        have h1 : α * s ^ (α - 1) * |ψ !₂[s, 0]| ≤ α * s ^ (α - 1) * M_ψ :=
          mul_le_mul_of_nonneg_left (hM_ψ _) (mul_nonneg hα0.le (Real.rpow_nonneg hs.1.le _))
        linarith [show α * s ^ (α - 1) * M_ψ = α * M_ψ * s ^ (α - 1) by ring]
    · refine (integrableOn_zero (μ := volume) (s := Ioi R)).congr_fun
        (fun s (hs : R < s) ↦ ?_) measurableSet_Ioi
      simp [image_eq_zero_of_notMem_tsupport
        (testFunction_notMem_tsupport_fst_of_ge hR_pos htsupp_R hs.le)]
  rw [integral_timeZeroVorticityMeasure hα0 ψ]
  exact slit_annulus_green_to_whole_plane hα0 hα1 hR_pos
    (integrableOn_ball_inner_timeZeroVelocity hα0 hα1 hM_g_nn
      (EuclideanSpace.rotQuarterFinTwoₗᵢ.continuous.comp (continuous_grad_testFunction ψ))
      (fun x ↦ by
        dsimp only [Function.comp_apply]; rw [LinearIsometryEquiv.norm_map]; exact hM_g x))
    (fun x hx ↦ by
      simp [gradient, fderiv_eq_zero_of_notMem_tsupport fun h ↦ hx (htsupp_R h)])
    F FPlus FMinus
    (by
      have hperp : ContDiff ℝ ∞ perp := by
        have heq : perp = ⇑EuclideanSpace.rotQuarterFinTwoₗᵢ := funext perp_eq_rotQuarterFinTwoₗᵢ
        rw [heq]; exact EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.contDiff
      exact ((ψ.contDiff.of_le (by simp)).contDiffOn.smul
        ((hperp.of_le (by simp)).comp_contDiffOn (hv_smooth.of_le (by simp)))).neg)
    (((ψ.continuous.continuousOn.smul (continuous_perp.comp_continuousOn hv_upper)).neg).congr
      fun x _ ↦ by
        simpa [hL_eq, smul_neg] using
          upperSlitExt_smul_congr (L := L_neg) (fun y ↦ by simp [F, hL_eq]) x)
    (((ψ.continuous.continuousOn.smul (continuous_perp.comp_continuousOn hv_lower)).neg).congr
      fun x _ ↦ by
        simpa [hL_eq, smul_neg] using
          lowerSlitExt_smul_congr (L := L_neg) (fun y ↦ by simp [F, hL_eq]) x)
    (fun x hxR ↦ by
      simp [F, image_eq_zero_of_notMem_tsupport
        (testFunction_notMem_tsupport_of_norm_ge htsupp_R hxR)])
    (fun s hsR ↦ by
      simp [FPlus, FMinus, image_eq_zero_of_notMem_tsupport
        (testFunction_notMem_tsupport_fst_of_ge hR_pos htsupp_R hsR)])
    (fun x ↦ by
      dsimp only [F]; rw [norm_neg, norm_smul, Real.norm_eq_abs, norm_perp]
      exact mul_le_mul_of_nonneg_right (hM_ψ x) (norm_nonneg _))
    (fun s : ℝ ↦ α * s ^ (α - 1) * ψ !₂[s, 0])
    hslit_int
    (fun s _ ↦ by
      dsimp only [FPlus, FMinus]
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, perp_apply_one,
        timeZeroVPlus_apply_zero, timeZeroVMinus_apply_zero]; ring)
    (fun r ↦ by
      rw [Filter.EventuallyEq, ae_restrict_iff'
        (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)]
      filter_upwards [ae_mem_halfLineSlit_compl] with x hx _
      exact pointwiseDiv_neg_smul_perp ψ
        ((hv_smooth.differentiableOn (by simp)).differentiableAt
          (isOpen_halfLineSlit_compl.mem_nhds hx)) (hv_dc x hx).2)

end Papers.arxiv_2305_15356
