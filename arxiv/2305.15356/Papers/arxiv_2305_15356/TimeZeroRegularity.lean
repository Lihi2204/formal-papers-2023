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

public import Papers.arxiv_2305_15356.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Density

/-!
# Time-Zero Limit of Kaden's Spirals: Measure, Integral Formula, and Off-Slit Regularity

Formalization under standard Lean axioms of the measure-theoretic properties, explicit radial
integral representation, scaling homogeneity, and off-slit regularity of the time-zero limit
velocity field $v_\alpha$ from Section 1 and Section 3 (`\label{trzy}`, Proposition 3.1
`\label{wlasnosci}`) of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* Disk mass of the time-zero vorticity measure: `timeZeroVorticityMeasure_ball` and
  `timeZeroVorticityMeasure_real_ball` ($\omega_0(B(0, r)) = r^\alpha$).
* Lower distance estimates from the half-line slit $\Sigma = \{(x_1, 0) : x_1 \ge 0\}$ and
  integrability of the radial Biot–Savart kernel (`slit_dist_lower_bound`,
  `integrableOn_timeZero_kernel`).
* Explicit radial integral formula `timeZeroVelocity_eq_integral` and positive scaling
  homogeneity `timeZeroVelocity_smul_pos` ($v_\alpha(tx) = t^{\alpha - 1} v_\alpha(x)$,
  `\eqref{homo}`).
* Off-slit smoothness `timeZeroVelocity_contDiffOn`, pointwise incompressibility
  `timeZeroVelocity_pointwiseDiv_eq_zero`, and irrotationality
  `timeZeroVelocity_planarCurl2D_eq_zero` on $\mathbb{R}^2 \setminus \Sigma$ (Proposition 3.1).

## Source correspondence

* Section 1 (`\label{stanys}`–`\label{B-S}`): `timeZeroVorticityMeasure_ball`,
  `timeZeroVorticityMeasure_real_ball`.
* Section 3, `\eqref{homo}`: `timeZeroVelocity_eq_integral`, `timeZeroVelocity_smul_pos`.
* Section 3, Proposition 3.1: `timeZeroVelocity_contDiffOn`,
  `timeZeroVelocity_pointwiseDiv_eq_zero`, `timeZeroVelocity_planarCurl2D_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped InnerProductSpace Interval Real ENNReal

/-! ### Disk measure of $\omega_0$ and slit distance estimates -/

/-- Total $\omega_0$-measure $\omega_0(B(0, r)) = r^\alpha$ of the open disk $B(0, r)$ in
$\mathbb{R}^2$ for $0 < \alpha$ and $r > 0$. -/
theorem timeZeroVorticityMeasure_ball {α r : ℝ} (hα0 : 0 < α) (hr : 0 < r) :
    timeZeroVorticityMeasure α (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) =
      ENNReal.ofReal (r ^ α) := by
  rw [timeZeroVorticityMeasure_def, Measure.map_apply measurable_slitEmbed measurableSet_ball,
    withDensity_apply _ (measurableSet_ball.preimage measurable_slitEmbed)]
  have hpre : Ioi (0 : ℝ) ∩ ((fun s : ℝ ↦ (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = Ioo (0 : ℝ) r := by
    ext s
    have hnorm : ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ = |s| := by
      have heq : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) = ofComplex (s : ℂ) := by
        ext i
        fin_cases i <;> simp [ofComplex_apply_zero, ofComplex_apply_one]
      rw [heq, norm_ofComplex, Complex.norm_real, Real.norm_eq_abs]
    simp only [mem_inter_iff, mem_Ioi, mem_preimage, Metric.mem_ball, dist_zero_right, hnorm,
      mem_Ioo]
    exact ⟨fun ⟨hs0, hlt⟩ ↦ ⟨hs0, by rwa [abs_of_pos hs0] at hlt⟩,
      fun ⟨hs0, hlt⟩ ↦ ⟨hs0, by rwa [abs_of_pos hs0]⟩⟩
  rw [Measure.restrict_restrict (measurableSet_ball.preimage measurable_slitEmbed),
    Set.inter_comm, hpre, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun s : ℝ ↦ α * s ^ (α - 1)) (Ioc (0 : ℝ) r) := by
    have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hi
    exact hi.const_mul α
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hα0.le (Real.rpow_nonneg hs.1.le _)),
    ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
  have hexp : α - 1 + 1 = α := by ring
  rw [hexp, sub_zero, mul_div_cancel₀ _ hα0.ne']

/-- Real-valued $\omega_0$-measure $\omega_0(B(0, r)) = r^\alpha$ for $0 < \alpha$ and $r > 0$. -/
theorem timeZeroVorticityMeasure_real_ball {α r : ℝ} (hα0 : 0 < α) (hr : 0 < r) :
    (timeZeroVorticityMeasure α).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = r ^ α := by
  rw [Measure.real, timeZeroVorticityMeasure_ball hα0 hr,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-- Uniform positive lower bound on the distance from a point $x \notin \Sigma$ to the slit
$\Sigma = \{(s, 0) : s \ge 0\}$, together with the horizontal coordinate bound $|x_1 - s| \le
\|x - (s, 0)\|$. -/
theorem slit_dist_lower_bound {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    ∃ δ > 0, ∀ s : ℝ, 0 ≤ s → δ ≤ ‖x - !₂[s, 0]‖ ∧ |x 0 - s| ≤ ‖x - !₂[s, 0]‖ := by
  have hnorm_sq : ∀ s : ℝ, ‖x - !₂[s, 0]‖ ^ 2 = (x 0 - s) ^ 2 + (x 1) ^ 2 := by
    intro s
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hx1 : x 1 ≠ 0
  · refine ⟨|x 1|, abs_pos.mpr hx1, fun s _ ↦ ⟨?_, ?_⟩⟩
    · refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm_sq, sq_abs]
      linarith [sq_nonneg (x 0 - s)]
    · refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm_sq, sq_abs]
      linarith [sq_nonneg (x 1)]
  · push Not at hx1
    have hx0 : x 0 < 0 := by
      by_contra hge
      push Not at hge
      exact hx (mem_halfLineSlit_iff.mpr ⟨hge, hx1⟩)
    refine ⟨-x 0, neg_pos.mpr hx0, fun s hs ↦ ⟨?_, ?_⟩⟩
    · refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp ?_
      rw [hnorm_sq, hx1]
      nlinarith
    · refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm_sq, sq_abs]
      linarith [sq_nonneg (x 1)]

/-- Integrability of the radial Biot–Savart kernel
$s \mapsto \frac{s^{\alpha - 1}}{\|x - (s, 0)\|^2} (x - (s, 0))^\perp$ on $(0, \infty)$ for
$0 < \alpha < 1$ and $x \notin \Sigma$. -/
theorem integrableOn_timeZero_kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    IntegrableOn (fun s : ℝ ↦ (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))
      (Ioi (0 : ℝ)) := by
  obtain ⟨δ, hδ, hlow⟩ := slit_dist_lower_bound hx
  let R : ℝ := max 1 (2 * |x 0|)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))
        (volume.restrict (Ioc (0 : ℝ) R)) := by
      have hc : ContinuousOn
          (fun s : ℝ ↦ (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))
          (Ioc (0 : ℝ) R) := by
        refine ContinuousOn.fun_smul ?_ ?_
        · refine ContinuousOn.div ?_ ?_ ?_
          · exact ContinuousOn.rpow_const continuousOn_id (fun s hs ↦ Or.inl hs.1.ne')
          · exact ((continuous_const.sub continuous_slitEmbed).norm.pow 2).continuousOn
          · intro s hs
            have hpos : 0 < ‖x - !₂[s, 0]‖ := lt_of_lt_of_le hδ (hlow s hs.1.le).1
            exact pow_ne_zero 2 hpos.ne'
        · exact (continuous_perp.comp (continuous_const.sub continuous_slitEmbed)).continuousOn
      exact hc.aestronglyMeasurable measurableSet_Ioc
    have hdom : IntegrableOn (fun s : ℝ ↦ δ⁻¹ * s ^ (α - 1)) (Ioc (0 : ℝ) R) := by
      have hr : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 R :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hr
      exact hr.const_mul δ⁻¹
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
    have hnp : 0 < ‖x - !₂[s, 0]‖ := lt_of_lt_of_le hδ (hlow s hs.1.le).1
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp (sq_nonneg _)), norm_perp, sq,
      div_mul_eq_div_div, div_mul_cancel₀ _ hnp.ne', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlow s hs.1.le).1) hsp
  · have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))
        (volume.restrict (Ioi R)) := by
      have hc : ContinuousOn
          (fun s : ℝ ↦ (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))
          (Ioi R) := by
        refine ContinuousOn.fun_smul ?_ ?_
        · refine ContinuousOn.div ?_ ?_ ?_
          · exact ContinuousOn.rpow_const continuousOn_id
              (fun s hs ↦ Or.inl (lt_trans hR hs).ne')
          · exact ((continuous_const.sub continuous_slitEmbed).norm.pow 2).continuousOn
          · intro s hs
            have hpos : 0 < ‖x - !₂[s, 0]‖ := lt_of_lt_of_le hδ (hlow s (lt_trans hR hs).le).1
            exact pow_ne_zero 2 hpos.ne'
        · exact (continuous_perp.comp (continuous_const.sub continuous_slitEmbed)).continuousOn
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have hdom : IntegrableOn (fun s : ℝ ↦ 2 * s ^ (α - 2)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hR).const_mul 2
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans hR hs
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs0.le _
    have hnp : 0 < ‖x - !₂[s, 0]‖ := lt_of_lt_of_le hδ (hlow s hs0.le).1
    have hsx : s / 2 ≤ ‖x - !₂[s, 0]‖ := by
      have h2x : 2 * |x 0| ≤ s := le_trans (le_max_right _ _) hs.le
      have hx0_le : x 0 ≤ |x 0| := le_abs_self _
      have hsub : s / 2 ≤ |x 0 - s| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      exact le_trans hsub (hlow s hs0.le).2
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp (sq_nonneg _)), norm_perp, sq,
      div_mul_eq_div_div, div_mul_cancel₀ _ hnp.ne']
    calc s ^ (α - 1) / ‖x - !₂[s, 0]‖
        ≤ s ^ (α - 1) / (s / 2) := div_le_div_of_nonneg_left hsp (half_pos hs0) hsx
      _ = 2 * (s ^ (α - 1) * s⁻¹) := by ring
      _ = 2 * s ^ (α - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]
          ring_nf

/-! ### Explicit radial integral representation and scaling homogeneity -/

/-- Explicit radial integral formula
$v_\alpha(x) = \frac{\alpha}{2\pi} \int_0^\infty \frac{s^{\alpha - 1}}{\|x - (s, 0)\|^2}
(x - (s, 0))^\perp\, ds$ for $0 < \alpha < 1$ and $x \notin \Sigma$. -/
theorem timeZeroVelocity_eq_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    timeZeroVelocity α x =
      (α / (2 * Real.pi)) •
        ∫ s in Ioi (0 : ℝ), (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]) := by
  have hint_ker := integrableOn_timeZero_kernel hα0 hα1 hx
  rw [timeZeroVelocity_def, biotSavartVelocity_def, timeZeroVorticityMeasure_def]
  have hk_meas : Measurable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / ‖x - y‖ ^ 2) • perp (x - y)) :=
    (measurable_const.div ((continuous_const.sub continuous_id).norm.pow 2).measurable).smul
      ((continuous_perp.comp (continuous_const.sub continuous_id)).measurable)
  have hw_meas : AEMeasurable (fun s : ℝ ↦ α * s ^ (α - 1)) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_const.mul (measurable_id.pow_const (α - 1))).aemeasurable
  have hw_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s : ℝ ↦ α * s ^ (α - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg hα0.le (Real.rpow_nonneg hs.out.le _)
  rw [integral_map measurable_slitEmbed.aemeasurable hk_meas.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal hw_meas hw_nonneg]
  have hcongr :
      (∫ s in Ioi (0 : ℝ),
        (α * s ^ (α - 1)) • ((1 / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))) =
      α • ∫ s in Ioi (0 : ℝ),
        (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hcongr, smul_smul]
  congr 1
  ring

private lemma smul_not_mem_halfLineSlit {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    t • x ∉ halfLineSlit := by
  intro hmem
  rw [mem_halfLineSlit_iff, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at hmem
  exact hx (mem_halfLineSlit_iff.mpr
    ⟨nonneg_of_mul_nonneg_right hmem.1 ht, (mul_eq_zero.mp hmem.2).resolve_left ht.ne'⟩)

private lemma integral_Ioi_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (g : ℝ → E) :
    ∫ s in Ioi (0 : ℝ), g s = t • ∫ ξ in Ioi (0 : ℝ), g (t * ξ) := by
  have hemb : MeasurableEmbedding (fun ξ : ℝ ↦ t * ξ) :=
    (Homeomorph.mulLeft₀ t ht.ne').measurableEmbedding
  have hpre : (fun ξ : ℝ ↦ t * ξ) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext ξ
    simp [mul_pos_iff_of_pos_left ht]
  have hmap : Measure.map (fun ξ : ℝ ↦ t * ξ) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal t⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map hemb.measurable measurableSet_Ioi,
      Real.map_volume_mul_left ht.ne', abs_of_pos (inv_pos.mpr ht)]
    ext s hs
    simp [Measure.restrict_apply hs, hpre]
  by_cases hg : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ)))
  · have hg' : AEStronglyMeasurable g
        (Measure.map (fun ξ : ℝ ↦ t * ξ) (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [hmap]
      exact hg.smul_measure _
    have h1 := integral_map hemb.measurable.aemeasurable hg'
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)] at h1
    rw [← h1, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · have hg1 : ¬ Integrable g (volume.restrict (Ioi (0 : ℝ))) :=
      fun hi ↦ hg hi.aestronglyMeasurable
    have hg2 : ¬ Integrable (fun ξ ↦ g (t * ξ)) (volume.restrict (Ioi (0 : ℝ))) := by
      intro hi
      apply hg
      have hemb2 : MeasurableEmbedding (fun s : ℝ ↦ t⁻¹ * s) :=
        (Homeomorph.mulLeft₀ t⁻¹ (inv_ne_zero ht.ne')).measurableEmbedding
      have hpre2 : (fun s : ℝ ↦ t⁻¹ * s) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext s
        simp [mul_pos_iff_of_pos_left (inv_pos.mpr ht)]
      have hmap2 : Measure.map (fun s : ℝ ↦ t⁻¹ * s) (volume.restrict (Ioi (0 : ℝ))) =
          ENNReal.ofReal t • volume.restrict (Ioi (0 : ℝ)) := by
        rw [← hpre2, ← Measure.restrict_map hemb2.measurable measurableSet_Ioi,
          Real.map_volume_mul_left (inv_ne_zero ht.ne'), inv_inv, abs_of_pos ht]
        ext s hs
        simp [Measure.restrict_apply hs, hpre2]
      have hqmp : QuasiMeasurePreserving (fun s : ℝ ↦ t⁻¹ * s)
          (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) :=
        ⟨hemb2.measurable.aemeasurable, hmap2 ▸ Measure.AbsolutelyContinuous.mk fun s hs ↦ by
          simpa [hs] using fun h ↦ Or.inr h⟩
      have hcomp := hi.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
      refine hcomp.congr ?_
      filter_upwards with s
      simp [mul_inv_cancel_left₀ ht.ne']
    rw [integral_undef hg1, integral_undef hg2, smul_zero]

/-- Positive scaling homogeneity:
$v_\alpha(tx) = t^{\alpha - 1} v_\alpha(x)$ for $0 < \alpha < 1$, $t > 0$, and $x \notin \Sigma$. -/
theorem timeZeroVelocity_smul_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    timeZeroVelocity α (t • x) = (t ^ (α - 1)) • timeZeroVelocity α x := by
  rw [timeZeroVelocity_eq_integral hα0 hα1 (smul_not_mem_halfLineSlit ht hx),
    timeZeroVelocity_eq_integral hα0 hα1 hx,
    integral_Ioi_scale ht]
  have hcongr :
      (∫ ξ in Ioi (0 : ℝ),
        ((t * ξ) ^ (α - 1) / ‖t • x - !₂[t * ξ, 0]‖ ^ 2) • perp (t • x - !₂[t * ξ, 0])) =
      (t ^ (α - 2)) • ∫ ξ in Ioi (0 : ℝ),
        (ξ ^ (α - 1) / ‖x - !₂[ξ, 0]‖ ^ 2) • perp (x - !₂[ξ, 0]) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    have hξ0 : 0 < ξ := hξ
    have hdiff : t • x - !₂[t * ξ, 0] = t • (x - !₂[ξ, 0]) := by
      ext i
      fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub]
    have hnorm : ‖t • (x - !₂[ξ, 0])‖ ^ 2 = t ^ 2 * ‖x - !₂[ξ, 0]‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    rw [hdiff, perp_smul, hnorm, Real.mul_rpow ht.le hξ0.le, smul_smul, smul_smul]
    congr 1
    have hpow : t ^ (α - 1) / t ^ 2 * t = t ^ (α - 2) := by
      calc t ^ (α - 1) / t ^ 2 * t
          = t ^ (α - 1) * t⁻¹ := by field_simp [ht.ne']
        _ = t ^ (α - 1) * t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = t ^ (α - 1 + (-1 : ℝ)) := (Real.rpow_add ht _ _).symm
        _ = t ^ (α - 2) := by ring_nf
    calc t ^ (α - 1) * ξ ^ (α - 1) / (t ^ 2 * ‖x - !₂[ξ, 0]‖ ^ 2) * t
        = (t ^ (α - 1) / t ^ 2 * t) * (ξ ^ (α - 1) / ‖x - !₂[ξ, 0]‖ ^ 2) := by ring
      _ = t ^ (α - 2) * (ξ ^ (α - 1) / ‖x - !₂[ξ, 0]‖ ^ 2) := by rw [hpow]
  rw [hcongr, smul_smul, smul_smul, smul_smul]
  congr 1
  have hpow2 : t * t ^ (α - 2) = t ^ (α - 1) := by
    calc t * t ^ (α - 2)
        = t ^ (1 : ℝ) * t ^ (α - 2) := by rw [Real.rpow_one]
      _ = t ^ (1 + (α - 2)) := (Real.rpow_add ht _ _).symm
      _ = t ^ (α - 1) := by ring_nf
  calc α / (2 * Real.pi) * t * t ^ (α - 2)
      = (α / (2 * Real.pi)) * (t * t ^ (α - 2)) := by ring
    _ = (α / (2 * Real.pi)) * t ^ (α - 1) := by rw [hpow2]
    _ = t ^ (α - 1) * (α / (2 * Real.pi)) := by ring

/-! ### Off-slit smoothness, incompressibility, and irrotationality -/

private def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ where
  toFun := toComplex
  map_add' := toComplex_add
  map_smul' c u := by
    simp only [RingHom.id_apply, Complex.real_smul]
    exact toComplex_smul c u
  cont := continuous_toComplex

private lemma toComplexCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexCLM x = toComplex x := rfl

private def ofComplexCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := ofComplex
  map_add' := ofComplex_add
  map_smul' := ofComplex_smul
  cont := continuous_ofComplex

private def conjCLM : ℂ →L[ℝ] ℂ where
  toFun := star
  map_add' := star_add
  map_smul' c z := by
    simp only [RingHom.id_apply, Complex.real_smul, star_mul, Complex.star_def,
      Complex.conj_ofReal, mul_comm]
  cont := continuous_star

private lemma isClosed_halfLineSlitC : IsClosed halfLineSlitC := by
  have heq : halfLineSlitC =
      (Complex.reCLM ⁻¹' Ici (0 : ℝ)) ∩ (Complex.imCLM ⁻¹' {(0 : ℝ)}) := by
    ext z
    rw [halfLineSlitC_def]
    simp
  rw [heq]
  exact (isClosed_Ici.preimage Complex.reCLM.continuous).inter
    (isClosed_singleton.preimage Complex.imCLM.continuous)

private lemma isOpen_compl_halfLineSlitC : IsOpen halfLineSlitCᶜ :=
  isClosed_halfLineSlitC.isOpen_compl

/-- The complement $\mathbb{R}^2 \setminus \Sigma$ of the non-negative horizontal half-line is
open. -/
theorem isOpen_compl_halfLineSlit : IsOpen halfLineSlitᶜ := by
  have heq : (halfLineSlitᶜ : Set (EuclideanSpace ℝ (Fin 2))) = toComplex ⁻¹' halfLineSlitCᶜ := by
    ext x
    simp
  rw [heq]
  exact isOpen_compl_halfLineSlitC.preimage continuous_toComplex

private def cauchySlitTransform (α : ℝ) (w : ℂ) : ℂ :=
  (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ))) *
    ∫ s in Ioi (0 : ℝ), ((s ^ (α - 1) : ℝ) : ℂ) / (w - (s : ℂ))

private lemma toComplex_timeZeroVelocity_eq_cauchySlitTransform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    toComplex (timeZeroVelocity α x) = cauchySlitTransform α (star (toComplex x)) := by
  rw [timeZeroVelocity_eq_integral hα0 hα1 hx, cauchySlitTransform]
  have hint := integrableOn_timeZero_kernel hα0 hα1 hx
  rw [toComplex_smul, ← toComplexCLM_apply, ← toComplexCLM.integral_comp_comm hint]
  have hcongr :
      (∫ s in Ioi (0 : ℝ),
        toComplexCLM ((s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))) =
      Complex.I * ∫ s in Ioi (0 : ℝ),
        ((s ^ (α - 1) : ℝ) : ℂ) / (star (toComplex x) - (s : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [toComplexCLM_apply]
    have h1 := toComplex_biotSavart_kernel x !₂[s, 0]
    have h2 : toComplex ((1 / (2 * Real.pi)) •
        ((1 / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          toComplex ((1 / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0])) := toComplex_smul _ _
    have h3 : toComplex ((s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0])) =
        ((s ^ (α - 1) : ℝ) : ℂ) *
          toComplex ((1 / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0])) := by
      rw [← toComplex_smul, smul_smul]
      congr 1
      ring_nf
    have hstar_s : star (toComplex !₂[s, 0]) = (s : ℂ) := by
      apply Complex.ext
      · simp [toComplex_apply_re]
      · simp [toComplex_apply_im]
    have hker : toComplex ((1 / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0])) =
        Complex.I / (star (toComplex x) - (s : ℂ)) := by
      rw [h2, hstar_s] at h1
      have hpi : ((1 / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      apply mul_left_cancel₀ hpi
      rw [h1]
      push_cast
      ring_nf
    rw [h3, hker]
    ring_nf
  rw [hcongr]
  push_cast
  ring

private lemma slitC_dist_lower_bound {w₀ : ℂ} (hw₀ : w₀ ∈ halfLineSlitCᶜ) :
    ∃ δ > 0, ∀ w ∈ Metric.ball w₀ δ, ∀ s : ℝ, 0 ≤ s →
      δ ≤ ‖w - (s : ℂ)‖ ∧ ‖w₀ - (s : ℂ)‖ / 2 ≤ ‖w - (s : ℂ)‖ := by
  have hx : ofComplex w₀ ∉ halfLineSlit := by
    simpa [ofComplex_mem_halfLineSlit_iff] using hw₀
  obtain ⟨d, hd, hlow⟩ := slit_dist_lower_bound hx
  have hnorm_eq : ∀ s : ℝ, ‖w₀ - (s : ℂ)‖ = ‖ofComplex w₀ - !₂[s, 0]‖ := by
    intro s
    rw [← norm_toComplex (ofComplex w₀ - !₂[s, 0])]
    congr 1
    apply Complex.ext
    · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_re]
    · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_im]
  refine ⟨d / 2, half_pos hd, fun w hw s hs ↦ ?_⟩
  have hw_dist : ‖w - w₀‖ < d / 2 := by
    simpa [dist_eq_norm] using hw
  have hw₀_ge : d ≤ ‖w₀ - (s : ℂ)‖ := by
    rw [hnorm_eq]
    exact (hlow s hs).1
  have htri : ‖w₀ - (s : ℂ)‖ - ‖w - s‖ ≤ ‖w - w₀‖ := by
    have hsub : (w₀ - (s : ℂ)) - (w - (s : ℂ)) = w₀ - w := by ring
    have h1 := norm_sub_norm_le (w₀ - (s : ℂ)) (w - (s : ℂ))
    rwa [hsub, norm_sub_rev w₀ w] at h1
  refine ⟨by linarith, by linarith⟩

private lemma differentiableOn_cauchySlitTransform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    DifferentiableOn ℂ (cauchySlitTransform α) halfLineSlitCᶜ := by
  intro w₀ hw₀
  obtain ⟨δ, hδ, hlow⟩ := slitC_dist_lower_bound hw₀
  have hx : ofComplex w₀ ∉ halfLineSlit := by
    simpa [ofComplex_mem_halfLineSlit_iff] using hw₀
  obtain ⟨d₀, hd₀, hlow₀⟩ := slit_dist_lower_bound hx
  have hnorm_eq : ∀ s : ℝ, ‖w₀ - (s : ℂ)‖ = ‖ofComplex w₀ - !₂[s, 0]‖ := by
    intro s
    rw [← norm_toComplex (ofComplex w₀ - !₂[s, 0])]
    congr 1
    apply Complex.ext
    · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_re]
    · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_im]
  have hker := integrableOn_timeZero_kernel hα0 hα1 hx
  have hker_norm : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) / ‖w₀ - (s : ℂ)‖) (Ioi (0 : ℝ)) := by
    refine hker.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.out.le _
    have hnp : 0 < ‖ofComplex w₀ - !₂[s, 0]‖ := lt_of_lt_of_le hd₀ (hlow₀ s hs.out.le).1
    rw [hnorm_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hsp (sq_nonneg _)), norm_perp, sq,
      div_mul_eq_div_div, div_mul_cancel₀ _ hnp.ne']
  let F : ℂ → ℝ → ℂ := fun w s ↦ ((s ^ (α - 1) : ℝ) : ℂ) / (w - (s : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w s ↦ -((s ^ (α - 1) : ℝ) : ℂ) / (w - (s : ℂ)) ^ 2
  let bound : ℝ → ℝ := fun s ↦ (2 / δ) * (s ^ (α - 1) / ‖w₀ - (s : ℂ)‖)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    hker_norm.const_mul (2 / δ)
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w _
    exact (by fun_prop : Measurable (F w)).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (volume.restrict (Ioi (0 : ℝ))) := by
    refine hker_norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.out.le _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsp]
  have hF'_meas : AEStronglyMeasurable
      (fun s ↦ ContinuousLinearMap.toSpanSingleton ℂ (F' w₀ s))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have heq : (fun s : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℂ (F' w₀ s)) =
        fun s : ℝ ↦ F' w₀ s • ContinuousLinearMap.id ℂ ℂ := by
      ext s
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    have hc : ContinuousOn (F' w₀) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ne_of_gt hs))).neg
      · exact ((continuous_const.sub Complex.continuous_ofReal).pow 2).continuousOn
      · intro s hs
        apply pow_ne_zero 2
        rw [← norm_pos_iff, hnorm_eq]
        exact lt_of_lt_of_le hd₀ (hlow₀ s (le_of_lt hs)).1
    rw [heq]
    exact (hc.smul continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  have h_lip : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball w₀ δ, ‖F' w s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.out.le _
    obtain ⟨h1, h2⟩ := hlow w hw s hs.out.le
    have hw₀_pos : 0 < ‖w₀ - (s : ℂ)‖ := by
      rw [hnorm_eq]
      exact lt_of_lt_of_le hd₀ (hlow₀ s hs.out.le).1
    have hprod : δ * (‖w₀ - (s : ℂ)‖ / 2) ≤ ‖w - (s : ℂ)‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h2 (by positivity) (le_trans hδ.le h1)
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hsp, norm_pow]
    calc s ^ (α - 1) / ‖w - (s : ℂ)‖ ^ 2
        ≤ s ^ (α - 1) / (δ * (‖w₀ - (s : ℂ)‖ / 2)) :=
          div_le_div_of_nonneg_left hsp (by positivity) hprod
      _ = bound s := by
          dsimp [bound]
          field_simp [hδ.ne', hw₀_pos.ne']
  have h_diff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball w₀ δ,
        HasFDerivAt (fun z ↦ F z s) (ContinuousLinearMap.toSpanSingleton ℂ (F' w s)) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    obtain ⟨h1, _⟩ := hlow w hw s hs.out.le
    have hne : w - (s : ℂ) ≠ 0 := by
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le hδ h1
    have hd1 : HasDerivAt (fun z : ℂ ↦ z - (s : ℂ)) 1 w := (hasDerivAt_id w).sub_const _
    have hd2 : HasDerivAt (fun z : ℂ ↦ ((s ^ (α - 1) : ℝ) : ℂ) / (z - (s : ℂ))) (F' w s) w := by
      have hinv := hd1.inv hne
      simpa [F', div_eq_mul_inv] using hinv.const_mul ((s ^ (α - 1) : ℝ) : ℂ)
    exact hd2.hasFDerivAt
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds w₀ hδ) hF_meas hF_int hF'_meas
    (by
      filter_upwards [h_lip] with s hs w hw
      simpa [ContinuousLinearMap.norm_toSpanSingleton] using hs w hw)
    hbound_int h_diff
  have hfull : HasFDerivAt (cauchySlitTransform α)
      ((Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ))) •
        ∫ s in Ioi (0 : ℝ), ContinuousLinearMap.toSpanSingleton ℂ (F' w₀ s)) w₀ :=
    hderiv.const_mul (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ)))
  exact hfull.differentiableAt.differentiableWithinAt

private lemma contDiffOn_cauchySlitTransform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContDiffOn ℝ ⊤ (cauchySlitTransform α) halfLineSlitCᶜ :=
  ((differentiableOn_cauchySlitTransform hα0 hα1).contDiffOn
    isOpen_compl_halfLineSlitC).restrict_scalars ℝ

/-- Off-slit $C^\infty$ regularity: $v_\alpha \in C^\infty(\mathbb{R}^2 \setminus \Sigma)$ for
$0 < \alpha < 1$. -/
theorem timeZeroVelocity_contDiffOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContDiffOn ℝ ⊤ (timeZeroVelocity α) halfLineSlitᶜ := by
  have hcomp : ContDiffOn ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ofComplexCLM (cauchySlitTransform α (conjCLM (toComplexCLM x)))) halfLineSlitᶜ := by
    refine ofComplexCLM.contDiff.comp_contDiffOn ?_
    refine (contDiffOn_cauchySlitTransform hα0 hα1).comp
      (conjCLM.contDiff.comp toComplexCLM.contDiff).contDiffOn ?_
    intro x hx
    simp only [mem_compl_iff, mem_halfLineSlitC_iff, conjCLM, toComplexCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def,
      Complex.conj_re, Complex.conj_im, neg_eq_zero, toComplex_apply_re, toComplex_apply_im]
    exact fun h ↦ hx (mem_halfLineSlit_iff.mpr h)
  refine hcomp.congr fun x hx ↦ ?_
  change timeZeroVelocity α x = ofComplex (cauchySlitTransform α (star (toComplex x)))
  rw [← toComplex_timeZeroVelocity_eq_cauchySlitTransform hα0 hα1 hx, ofComplex_toComplex]

private lemma toComplex_single_zero :
    toComplex (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  apply Complex.ext
  · simp [toComplex_apply_re, EuclideanSpace.single]
  · simp [toComplex_apply_im, EuclideanSpace.single]

private lemma toComplex_single_one :
    toComplex (EuclideanSpace.single 1 (1 : ℝ)) = Complex.I := by
  apply Complex.ext
  · simp [toComplex_apply_re, EuclideanSpace.single]
  · simp [toComplex_apply_im, EuclideanSpace.single]

private lemma timeZeroVelocity_div_and_curl_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfLineSlitᶜ) :
    TauCeti.PDE.pointwiseDiv (timeZeroVelocity α) x = 0 ∧
      planarCurl2D (timeZeroVelocity α) x = 0 := by
  have hw₀ : star (toComplex x) ∈ halfLineSlitCᶜ := by
    simp only [mem_compl_iff, mem_halfLineSlitC_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_eq_zero, toComplex_apply_re, toComplex_apply_im]
    exact fun h ↦ hx (mem_halfLineSlit_iff.mpr h)
  have hd_F : DifferentiableAt ℂ (cauchySlitTransform α) (star (toComplex x)) :=
    (differentiableOn_cauchySlitTransform hα0 hα1).differentiableAt
      (isOpen_compl_halfLineSlitC.mem_nhds hw₀)
  let df := fderiv ℂ (cauchySlitTransform α) (star (toComplex x))
  have hF'_real : HasFDerivAt (cauchySlitTransform α)
      (df.restrictScalars ℝ) (star (toComplex x)) :=
    hd_F.hasFDerivAt.restrictScalars ℝ
  have hchain : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ofComplexCLM (cauchySlitTransform α (conjCLM (toComplexCLM y))))
      (ofComplexCLM.comp ((df.restrictScalars ℝ).comp (conjCLM.comp toComplexCLM))) x :=
    HasFDerivAt.comp (g := ⇑ofComplexCLM)
      (f := fun y ↦ cauchySlitTransform α (conjCLM (toComplexCLM y)))
      x ofComplexCLM.hasFDerivAt
      (HasFDerivAt.comp (g := cauchySlitTransform α) (f := ⇑(conjCLM.comp toComplexCLM))
        x hF'_real (conjCLM.comp toComplexCLM).hasFDerivAt)
  have hev : timeZeroVelocity α =ᶠ[𝓝 x]
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ofComplexCLM (cauchySlitTransform α (conjCLM (toComplexCLM y)))) := by
    filter_upwards [isOpen_compl_halfLineSlit.mem_nhds hx] with y hy
    change timeZeroVelocity α y = ofComplex (cauchySlitTransform α (star (toComplex y)))
    rw [← toComplex_timeZeroVelocity_eq_cauchySlitTransform hα0 hα1 hy, ofComplex_toComplex]
  have hfderiv : fderiv ℝ (timeZeroVelocity α) x =
      ofComplexCLM.comp ((df.restrictScalars ℝ).comp (conjCLM.comp toComplexCLM)) := by
    rw [hev.fderiv_eq, hchain.fderiv]
  have he0 : fderiv ℝ (timeZeroVelocity α) x (EuclideanSpace.single 0 1) =
      ofComplex (df 1) := by
    rw [hfderiv]
    simp [ofComplexCLM, conjCLM, toComplexCLM, toComplex_single_zero]
  have he1 : fderiv ℝ (timeZeroVelocity α) x (EuclideanSpace.single 1 1) =
      ofComplex (df (-Complex.I)) := by
    rw [hfderiv]
    simp [ofComplexCLM, conjCLM, toComplexCLM, toComplex_single_one]
  have hdf_I : df (-Complex.I) = df 1 * (-Complex.I) := by
    calc df (-Complex.I)
        = df ((-Complex.I) • (1 : ℂ)) := by simp
      _ = (-Complex.I) • df 1 := df.map_smul _ _
      _ = df 1 * (-Complex.I) := by rw [smul_eq_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, he0, he1, hdf_I]
    simp [ofComplex_apply_zero, ofComplex_apply_one]
  · change TauCeti.PDE.scalarCurl2D (timeZeroVelocity α) x = 0
    rw [TauCeti.PDE.scalarCurl2D_def, he0, he1, hdf_I]
    simp [ofComplex_apply_zero, ofComplex_apply_one]

/-- Pointwise incompressibility $\mathrm{div}\, v_\alpha(x) = 0$ on
$\mathbb{R}^2 \setminus \Sigma$. -/
theorem timeZeroVelocity_pointwiseDiv_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfLineSlitᶜ) :
    TauCeti.PDE.pointwiseDiv (timeZeroVelocity α) x = 0 :=
  (timeZeroVelocity_div_and_curl_zero hα0 hα1 hx).1

/-- Pointwise irrotationality $\mathrm{curl}\, v_\alpha(x) = 0$ on
$\mathbb{R}^2 \setminus \Sigma$. -/
theorem timeZeroVelocity_planarCurl2D_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfLineSlitᶜ) :
    planarCurl2D (timeZeroVelocity α) x = 0 :=
  (timeZeroVelocity_div_and_curl_zero hα0 hα1 hx).2

end Papers.arxiv_2305_15356
