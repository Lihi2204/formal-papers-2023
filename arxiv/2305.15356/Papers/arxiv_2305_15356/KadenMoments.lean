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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Kaden Spiral Parametrization, Off-Spiral Regularity, and Vorticity Moments

Formalization of the spiral reparametrization, ball vorticity mass, off-spiral smoothness,
incompressibility and irrotationality, self-similar velocity scaling, and complex inner and
outer vorticity moment estimates of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* Equivalence `kadenSpiralParam_eq_kadenSpiralRadiusParam` between the cumulative-circulation
  parametrization $Z(\Gamma, t)$ (`\eqref{definicje}`) and the radial-arc-length parametrization
  $s \mapsto s e^{\frac{it}{2\pi} s^{-1/\mu}}$ (`\eqref{gestosc}`), together with the ball
  vorticity mass `kadenVorticityMeasure_ball` (`\eqref{momenty}`).
* Closedness of Kaden's spiral `isClosed_kadenSpiralCurve`, off-spiral $C^\infty$ regularity
  `kadenVelocity_contDiffOn`, pointwise incompressibility `kadenVelocity_pointwiseDiv_eq_zero`,
  and irrotationality `kadenVelocity_planarCurl2D_eq_zero` on $\mathbb{R}^2 \setminus \Sigma_t$.
* Radial integral representation `kadenVelocity_eq_integral` and self-similar velocity scaling
  `kadenVelocity_scaling` (`\eqref{eq:scaling}`).
* Exact zeroth inner moment `kaden_innerMoment_zero` / `norm_kaden_innerMoment_zero` and upper
  bounds `kaden_innerMoment_bound` and `kaden_outerMoment_bound` (`\eqref{est1}`–`\eqref{est3}`).

## Source correspondence

* Section 1, equations `\eqref{definicje}`–`\eqref{gestosc}` and `\eqref{momenty}`:
  `kadenRadius_rpow_exponent`, `kadenRadius_rpow_self`, `kadenAngle_eq_radius_rpow`,
  `kadenSpiralParam_eq_kadenSpiralRadiusParam`, `kadenVorticityMeasure_ball`,
  `kadenVorticityMeasure_real_ball`.
* Section 4, off-spiral regularity and `\eqref{eq:scaling}`:
  `isClosed_kadenSpiralCurve`, `isOpen_compl_kadenSpiralCurve`, `kadenVelocity_contDiffOn`,
  `kadenVelocity_pointwiseDiv_eq_zero`, `kadenVelocity_planarCurl2D_eq_zero`,
  `integral_kadenVorticityMeasure`, `kadenVelocity_eq_integral`, `kadenVelocity_scaling`.
* Section 4, Lemma `\ref{lem:est}` (`\eqref{est1}`–`\eqref{est3}`):
  `innerMoment_kadenVorticityMeasure`, `outerMoment_kadenVorticityMeasure`,
  `kaden_innerMoment_zero`, `norm_kaden_innerMoment_zero`, `kaden_innerMoment_bound`,
  `kaden_outerMoment_bound`.

## Formalization Notes

None in these statements.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped InnerProductSpace Interval Real ENNReal

private def kadenIntegrand (μ t : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  ((s ^ (1 - 1 / μ) : ℝ) : ℂ) / (star z - star (kadenSpiralRadiusParam μ t s))

private lemma kadenExponent_pos {μ : ℝ} (hμ : 1 / 2 < μ) : 0 < 2 - 1 / μ := by
  have hμ0 : 0 < μ := by linarith
  rw [sub_pos, div_lt_iff₀ hμ0]
  linarith

private lemma kadenExponent_lt_one {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) : 2 - 1 / μ < 1 := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 1 < 1 / μ := by
    rw [lt_div_iff₀ hμ0]
    linarith
  linarith

private lemma kadenDensity_ae_nonneg {μ : ℝ} (hμ : 1 / 2 < μ) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ kadenDensity μ s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [kadenDensity_def]
  exact mul_nonneg (kadenExponent_pos hμ).le (Real.rpow_nonneg hs.out.le _)

/-! ### Spiral reparametrization and ball vorticity mass -/

/-- Power inversion $R(\Gamma, t)^{2 - 1/\mu} = \Gamma$ for $\mu > 1/2$ and $\Gamma > 0$. -/
theorem kadenRadius_rpow_exponent {μ Γ : ℝ} (hμ : 1 / 2 < μ) (hΓ : 0 < Γ) :
    (kadenRadius μ Γ) ^ (2 - 1 / μ) = Γ := by
  have hμ0 : 0 < μ := by linarith
  have h2μ : 2 * μ - 1 ≠ 0 := by linarith
  rw [kadenRadius_def, ← Real.rpow_mul hΓ.le]
  have hexp : (μ / (2 * μ - 1)) * (2 - 1 / μ) = 1 := by
    have h1 : 2 - 1 / μ = (2 * μ - 1) / μ := by
      field_simp [hμ0.ne']
    rw [h1]
    field_simp [hμ0.ne', h2μ]
    exact div_self (by linarith : μ * 2 - 1 ≠ 0)
  rw [hexp, Real.rpow_one]

/-- Inverse radial identity $R(s^{2 - 1/\mu}, t) = s$ for $\mu > 1/2$ and $s > 0$. -/
theorem kadenRadius_rpow_self {μ s : ℝ} (hμ : 1 / 2 < μ) (hs : 0 < s) :
    kadenRadius μ (s ^ (2 - 1 / μ)) = s := by
  have hμ0 : 0 < μ := by linarith
  have h2μ : 2 * μ - 1 ≠ 0 := by linarith
  rw [kadenRadius_def, ← Real.rpow_mul hs.le]
  have hexp : (2 - 1 / μ) * (μ / (2 * μ - 1)) = 1 := by
    have h1 : 2 - 1 / μ = (2 * μ - 1) / μ := by
      field_simp [hμ0.ne']
    rw [h1]
    field_simp [hμ0.ne', h2μ]
  rw [hexp, Real.rpow_one]

/-- Angular reparametrization $\Theta(\Gamma, t) = \frac{t}{2\pi} R(\Gamma, t)^{-1/\mu}$
for $\mu > 1/2$ and $\Gamma > 0$. -/
theorem kadenAngle_eq_radius_rpow {μ Γ : ℝ} (hμ : 1 / 2 < μ) (hΓ : 0 < Γ) (t : ℝ) :
    kadenAngle μ Γ t = (t / (2 * Real.pi)) * (kadenRadius μ Γ) ^ (-1 / μ) := by
  have hμ0 : 0 < μ := by linarith
  have h2μ : 2 * μ - 1 ≠ 0 := by linarith
  rw [kadenAngle_def, kadenRadius_def, ← Real.rpow_mul hΓ.le]
  congr 2
  have hneg : 1 - 2 * μ = -(2 * μ - 1) := by ring
  rw [hneg]
  field_simp [hμ0.ne', h2μ]

/-- Equivalence between the cumulative-circulation parametrization $Z(\Gamma, t)$ and the
radial-arc-length parametrization $s \mapsto s e^{\frac{it}{2\pi} s^{-1/\mu}}$ at
$s = R(\Gamma, t)$ for $\mu > 1/2$ and $\Gamma > 0$. -/
theorem kadenSpiralParam_eq_kadenSpiralRadiusParam {μ Γ : ℝ} (hμ : 1 / 2 < μ)
    (hΓ : 0 < Γ) (t : ℝ) :
    kadenSpiralParam μ Γ t = kadenSpiralRadiusParam μ t (kadenRadius μ Γ) := by
  rw [kadenSpiralParam_def, kadenSpiralRadiusParam_def, kadenAngle_eq_radius_rpow hμ hΓ t]

/-- Total vorticity in the open disk $B(0, r)$ for Kaden's spiral vorticity measure:
$\omega_t(B(0, r)) = r^{2 - 1/\mu}$ for $\mu > 1/2$ and $r > 0$. -/
theorem kadenVorticityMeasure_ball {μ : ℝ} (hμ : 1 / 2 < μ) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    kadenVorticityMeasure μ t (Metric.ball (0 : ℂ) r) = ENNReal.ofReal (r ^ (2 - 1 / μ)) := by
  have hα : 0 < 2 - 1 / μ := kadenExponent_pos hμ
  have hmeas_d : Measurable (fun s : ℝ ↦ ENNReal.ofReal (kadenDensity μ s)) := by
    have h : (fun s : ℝ ↦ ENNReal.ofReal (kadenDensity μ s)) =
        fun s : ℝ ↦ ENNReal.ofReal ((2 - 1 / μ) * s ^ (1 - 1 / μ)) := by
      ext s
      rw [kadenDensity_def]
    rw [h]
    fun_prop
  have hpre : kadenSpiralRadiusParam μ t ⁻¹' Metric.ball (0 : ℂ) r ∩ Ioi (0 : ℝ) = Ioo 0 r := by
    ext s
    simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by rwa [norm_kadenSpiralRadiusParam μ t h2.le] at h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [norm_kadenSpiralRadiusParam μ t h1.le], h1⟩⟩
  rw [kadenVorticityMeasure_def,
    Measure.map_apply (measurable_kadenSpiralRadiusParam μ t) measurableSet_ball,
    withDensity_apply _ ((measurable_kadenSpiralRadiusParam μ t) measurableSet_ball),
    Measure.restrict_restrict ((measurable_kadenSpiralRadiusParam μ t) measurableSet_ball),
    hpre]
  have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - 1 / μ)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hint_rpow
  have hint_den : IntegrableOn (kadenDensity μ) (Ioo (0 : ℝ) r) volume := by
    have h : kadenDensity μ = fun s : ℝ ↦ (2 - 1 / μ) * s ^ (1 - 1 / μ) :=
      funext (kadenDensity_def μ)
    rw [h]
    exact (hint_rpow.mono_set Ioo_subset_Ioc_self).const_mul (2 - 1 / μ)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] kadenDensity μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [kadenDensity_def]
    exact mul_nonneg hα.le (Real.rpow_nonneg hs.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_den hnonneg]
  congr 1
  have hcongr : ∫ s in Ioo (0 : ℝ) r, kadenDensity μ s =
      (2 - 1 / μ) * ∫ s in (0 : ℝ)..r, s ^ (1 - 1 / μ) := by
    have h : kadenDensity μ = fun s : ℝ ↦ (2 - 1 / μ) * s ^ (1 - 1 / μ) :=
      funext (kadenDensity_def μ)
    rw [h, integral_const_mul, intervalIntegral.integral_of_le hr.le,
      ← integral_Ioc_eq_integral_Ioo]
  have hexp : 1 - 1 / μ + 1 = 2 - 1 / μ := by ring
  rw [hcongr, integral_rpow (Or.inl (by linarith)), hexp, Real.zero_rpow hα.ne', sub_zero,
    mul_div_cancel₀ _ hα.ne']

/-- Real-valued vorticity mass $\omega_t(B(0, r)) = r^{2 - 1/\mu}$ on $B(0, r)$ for
$\mu > 1/2$ and $r > 0$. -/
theorem kadenVorticityMeasure_real_ball {μ : ℝ} (hμ : 1 / 2 < μ) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (kadenVorticityMeasure μ t).real (Metric.ball (0 : ℂ) r) = r ^ (2 - 1 / μ) := by
  rw [Measure.real, kadenVorticityMeasure_ball hμ t hr,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-! ### Off-spiral regularity, incompressibility, and irrotationality -/

/-- Continuity of the radial-arc-length parametrization of Kaden's spiral on $(0, \infty)$. -/
theorem continuousOn_kadenSpiralRadiusParam (μ t : ℝ) :
    ContinuousOn (kadenSpiralRadiusParam μ t) (Ioi (0 : ℝ)) := by
  have h : kadenSpiralRadiusParam μ t = fun s : ℝ ↦
      (s : ℂ) * Complex.exp (Complex.I *
        ((t / (2 * Real.pi) * s ^ (-1 / μ) : ℝ) : ℂ)) := by
    ext s
    exact kadenSpiralRadiusParam_def μ t s
  rw [h]
  fun_prop (disch := intro x hx; exact ne_of_gt hx)

/-- Kaden's spiral curve $\Sigma_t$ is closed in $\mathbb{C}$. -/
theorem isClosed_kadenSpiralCurve (μ t : ℝ) : IsClosed (kadenSpiralCurve μ t) := by
  refine isSeqClosed_iff_isClosed.mp fun u z hu hlim ↦ ?_
  by_cases hz : z = 0
  · rw [hz, mem_kadenSpiralCurve_iff]
    exact Or.inl rfl
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_lim : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖z‖) := hlim.norm
    have hev_lo : ∀ᶠ n in atTop, ‖z‖ / 2 < ‖u n‖ :=
      (tendsto_order.mp hnorm_lim).1 (‖z‖ / 2) (half_lt_self hz_pos)
    have hev_hi : ∀ᶠ n in atTop, ‖u n‖ < ‖z‖ + 1 :=
      (tendsto_order.mp hnorm_lim).2 (‖z‖ + 1) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
    have hex : ∀ k : ℕ, ∃ s > 0, kadenSpiralRadiusParam μ t s = u (k + N) := by
      intro k
      have hk := hN (k + N) (Nat.le_add_left N k)
      have hu_ne : u (k + N) ≠ 0 := by
        rw [← norm_pos_iff]
        linarith [hk.1, half_pos hz_pos]
      exact (mem_kadenSpiralCurve_iff.mp (hu (k + N))).resolve_left hu_ne
    choose s hs_pos hs_eq using hex
    have hs_mem : ∀ k : ℕ, s k ∈ Icc (‖z‖ / 2) (‖z‖ + 1) := by
      intro k
      have hk := hN (k + N) (Nat.le_add_left N k)
      have hnorm_s : ‖u (k + N)‖ = s k := by
        rw [← hs_eq k, norm_kadenSpiralRadiusParam μ t (hs_pos k).le]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    obtain ⟨s₀, hs₀_mem, φ, hφ_mono, hs_sub⟩ :=
      isCompact_Icc.tendsto_subseq hs_mem
    have hs₀_pos : s₀ ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (half_pos hz_pos) hs₀_mem.1
    have hcont_at : ContinuousAt (kadenSpiralRadiusParam μ t) s₀ :=
      (continuousOn_kadenSpiralRadiusParam μ t).continuousAt (isOpen_Ioi.mem_nhds hs₀_pos)
    have hlim1 : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 (kadenSpiralRadiusParam μ t s₀)) := by
      have h1 := hcont_at.tendsto.comp hs_sub
      exact h1.congr fun k ↦ hs_eq (φ k)
    have hlim2 : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 z) :=
      hlim.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N) hφ_mono.tendsto_atTop)
    rw [mem_kadenSpiralCurve_iff]
    exact Or.inr ⟨s₀, hs₀_pos, tendsto_nhds_unique hlim1 hlim2⟩

/-- The complement $\mathbb{C} \setminus \Sigma_t$ of Kaden's spiral curve is open. -/
theorem isOpen_compl_kadenSpiralCurve (μ t : ℝ) : IsOpen (kadenSpiralCurve μ t)ᶜ :=
  (isClosed_kadenSpiralCurve μ t).isOpen_compl

/-- Uniform positive distance lower bound from any point $z_0 \notin \Sigma_t$ and a small ball
around $z_0$ to Kaden's spiral $\Sigma_t$. -/
theorem kadenSpiralCurve_dist_lower_bound {μ t : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∉ kadenSpiralCurve μ t) :
    ∃ δ > 0, ∀ z ∈ Metric.ball z₀ δ, ∀ s > 0,
      δ ≤ ‖z - kadenSpiralRadiusParam μ t s‖ ∧
        ‖z₀ - kadenSpiralRadiusParam μ t s‖ / 2 ≤ ‖z - kadenSpiralRadiusParam μ t s‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_compl_kadenSpiralCurve μ t) z₀ hz₀
  refine ⟨r / 2, half_pos hr, fun z hz s hs ↦ ?_⟩
  have hnot_ball : kadenSpiralRadiusParam μ t s ∉ Metric.ball z₀ r := by
    intro hmem
    exact hball hmem (mem_kadenSpiralCurve_iff.mpr (Or.inr ⟨s, hs, rfl⟩))
  have hz₀_ge : r ≤ ‖z₀ - kadenSpiralRadiusParam μ t s‖ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot_ball
    exact hnot_ball
  have hz_lt : ‖z - z₀‖ < r / 2 := by
    simpa [dist_eq_norm] using hz
  have htri : ‖z₀ - kadenSpiralRadiusParam μ t s‖ - ‖z - z₀‖ ≤
      ‖z - kadenSpiralRadiusParam μ t s‖ := by
    have hsub : (z₀ - kadenSpiralRadiusParam μ t s) - (z - kadenSpiralRadiusParam μ t s) =
        z₀ - z := by ring
    have h1 := norm_sub_norm_le (z₀ - kadenSpiralRadiusParam μ t s)
      (z - kadenSpiralRadiusParam μ t s)
    rw [hsub, norm_sub_rev z₀ z] at h1
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma integrableOn_kadenVelocity_kernel_norm {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1)
    (t : ℝ) {z₀ : ℂ} (hz₀ : z₀ ∉ kadenSpiralCurve μ t) :
    IntegrableOn
      (fun s : ℝ ↦ s ^ (1 - 1 / μ) / ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖)
      (Ioi (0 : ℝ)) volume := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 1 / μ < 2 := by
    rw [div_lt_iff₀ hμ0]
    linarith
  have hexp_lt : -1 / μ < -1 := by
    rw [neg_div, neg_lt_neg_iff, one_lt_div hμ0]
    exact hμ₂
  obtain ⟨δ, hδ, hlow⟩ := kadenSpiralCurve_dist_lower_bound (μ := μ) (t := t) hz₀
  let R : ℝ := 2 * ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  have hmeas' : AEStronglyMeasurable
      (fun s : ℝ ↦ s ^ (1 - 1 / μ) / ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont_on : ContinuousOn
        (fun s : ℝ ↦ s ^ (1 - 1 / μ) / ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖)
        (Ioi (0 : ℝ)) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · fun_prop (disch := intro x hx; exact ne_of_gt hx)
      · exact continuous_norm.comp_continuousOn
          (continuousOn_const.sub (continuous_star.comp_continuousOn
            (continuousOn_kadenSpiralRadiusParam μ t)))
      · intro s hs
        rw [← star_sub, norm_star]
        linarith [hδ, (hlow z₀ (Metric.mem_ball_self hδ) s hs).1]
    exact hcont_on.aestronglyMeasurable measurableSet_Ioi
  have hint_lo : IntegrableOn
      (fun s : ℝ ↦ s ^ (1 - 1 / μ) / ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖)
      (Ioc (0 : ℝ) R) volume := by
    have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - 1 / μ)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hint_rpow
    refine (hint_rpow.const_mul δ⁻¹).mono' (hmeas'.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    have hden_ge : δ ≤ ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖ := by
      rw [← star_sub, norm_star]
      exact (hlow z₀ (Metric.mem_ball_self hδ) s hs_pos).1
    have hsp : 0 ≤ s ^ (1 - 1 / μ) := Real.rpow_nonneg hs_pos.le _
    rw [Real.norm_of_nonneg (div_nonneg hsp (norm_nonneg _)), div_eq_mul_inv, mul_comm δ⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ hden_ge) hsp
  have hint_hi : IntegrableOn
      (fun s : ℝ ↦ s ^ (1 - 1 / μ) / ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖)
      (Ioi R) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt hexp_lt hR).const_mul 2).mono'
      (hmeas'.mono_set (Ioi_subset_Ioi hR.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_gt : R < s := hs
    have hs_pos : 0 < s := lt_trans hR hs_gt
    have hden_ge : s / 2 ≤ ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖ := by
      rw [← star_sub, norm_star]
      have hrev := norm_sub_norm_le (kadenSpiralRadiusParam μ t s) z₀
      rw [norm_sub_rev, norm_kadenSpiralRadiusParam μ t hs_pos.le] at hrev
      dsimp only [R] at hs_gt
      linarith [norm_nonneg z₀]
    have hsp : 0 ≤ s ^ (1 - 1 / μ) := Real.rpow_nonneg hs_pos.le _
    rw [Real.norm_of_nonneg (div_nonneg hsp (norm_nonneg _))]
    calc s ^ (1 - 1 / μ) / ‖star z₀ - star (kadenSpiralRadiusParam μ t s)‖
        ≤ s ^ (1 - 1 / μ) / (s / 2) := div_le_div_of_nonneg_left hsp (half_pos hs_pos) hden_ge
      _ = 2 * (s ^ (1 - 1 / μ) * s⁻¹) := by ring
      _ = 2 * s ^ (-1 / μ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
          congr 2
          ring
  have hunion : Ioc (0 : ℝ) R ∪ Ioi R = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hR.le
  rw [← hunion]
  exact hint_lo.union hint_hi

private def kadenCauchyTransform (μ t : ℝ) (w : ℂ) : ℂ :=
  ((2 - 1 / μ : ℝ) : ℂ) * (Complex.I / (2 * (Real.pi : ℂ))) *
    ∫ s in Ioi (0 : ℝ), ((s ^ (1 - 1 / μ) : ℝ) : ℂ) / (w - star (kadenSpiralRadiusParam μ t s))

private lemma differentiableOn_kadenCauchyTransform {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1)
    (t : ℝ) :
    DifferentiableOn ℂ (kadenCauchyTransform μ t) (star ⁻¹' kadenSpiralCurve μ t)ᶜ := by
  intro w₀ hw₀
  have hz₀ : star w₀ ∉ kadenSpiralCurve μ t := hw₀
  obtain ⟨δ, hδ, hlow⟩ := kadenSpiralCurve_dist_lower_bound (μ := μ) (t := t) hz₀
  have hker_norm := integrableOn_kadenVelocity_kernel_norm hμ₁ hμ₂ t hz₀
  rw [star_star] at hker_norm
  let F : ℂ → ℝ → ℂ := fun w s ↦
    ((s ^ (1 - 1 / μ) : ℝ) : ℂ) / (w - star (kadenSpiralRadiusParam μ t s))
  let F' : ℂ → ℝ → ℂ := fun w s ↦
    -((s ^ (1 - 1 / μ) : ℝ) : ℂ) / (w - star (kadenSpiralRadiusParam μ t s)) ^ 2
  let bound : ℝ → ℝ := fun s ↦
    (2 / δ) * (s ^ (1 - 1 / μ) / ‖w₀ - star (kadenSpiralRadiusParam μ t s)‖)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    hker_norm.const_mul (2 / δ)
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w _
    exact (by fun_prop : Measurable (F w)).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (volume.restrict (Ioi (0 : ℝ))) := by
    refine hker_norm.mono' (by fun_prop : Measurable (F w₀)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsp : 0 ≤ s ^ (1 - 1 / μ) := Real.rpow_nonneg hs.out.le _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsp]
  have hF'_cont : ContinuousOn (F' w₀) (Ioi (0 : ℝ)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.neg ?_
      fun_prop (disch := intro x hx; exact ne_of_gt hx)
    · refine ContinuousOn.pow ?_ 2
      exact continuousOn_const.sub (continuous_star.comp_continuousOn
        (continuousOn_kadenSpiralRadiusParam μ t))
    · intro s hs
      obtain ⟨h1, _⟩ := hlow (star w₀) (Metric.mem_ball_self hδ) s hs
      have hstar : star (star w₀ - kadenSpiralRadiusParam μ t s) =
          w₀ - star (kadenSpiralRadiusParam μ t s) := by simp
      have h1' : δ ≤ ‖w₀ - star (kadenSpiralRadiusParam μ t s)‖ := by
        rw [← hstar, norm_star]
        exact h1
      exact pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le hδ h1'))
  have htoSpan_cont : Continuous (ContinuousLinearMap.toSpanSingleton ℂ : ℂ → ℂ →L[ℂ] ℂ) := by
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
    have hsub : ContinuousLinearMap.toSpanSingleton ℂ z -
        ContinuousLinearMap.toSpanSingleton ℂ z₀ =
        ContinuousLinearMap.toSpanSingleton ℂ (z - z₀) := by
      ext
      simp
    rw [dist_eq_norm, hsub, ContinuousLinearMap.norm_toSpanSingleton]
    simpa [dist_eq_norm] using hz
  have hF'_meas : AEStronglyMeasurable
      (fun s ↦ ContinuousLinearMap.toSpanSingleton ℂ (F' w₀ s))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (htoSpan_cont.comp_continuousOn hF'_cont).aestronglyMeasurable measurableSet_Ioi
  have h_lip : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball w₀ δ, ‖F' w s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have hsp : 0 ≤ s ^ (1 - 1 / μ) := Real.rpow_nonneg hs.out.le _
    have hstar_mem : star w ∈ Metric.ball (star w₀) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← star_sub, norm_star]
      simpa [dist_eq_norm] using hw
    obtain ⟨h1, h2⟩ := hlow (star w) hstar_mem s hs.out
    have hstar_w : star (star w - kadenSpiralRadiusParam μ t s) =
        w - star (kadenSpiralRadiusParam μ t s) := by simp
    have hstar_w₀ : star (star w₀ - kadenSpiralRadiusParam μ t s) =
        w₀ - star (kadenSpiralRadiusParam μ t s) := by simp
    have h1' : δ ≤ ‖w - star (kadenSpiralRadiusParam μ t s)‖ := by
      rw [← hstar_w, norm_star]
      exact h1
    have h2' : ‖w₀ - star (kadenSpiralRadiusParam μ t s)‖ / 2 ≤
        ‖w - star (kadenSpiralRadiusParam μ t s)‖ := by
      rw [← hstar_w₀, norm_star, ← hstar_w, norm_star]
      exact h2
    have h0' : δ ≤ ‖w₀ - star (kadenSpiralRadiusParam μ t s)‖ := by
      rw [← hstar_w₀, norm_star]
      exact (hlow (star w₀) (Metric.mem_ball_self hδ) s hs.out).1
    have hw₀_pos : 0 < ‖w₀ - star (kadenSpiralRadiusParam μ t s)‖ := lt_of_lt_of_le hδ h0'
    have hprod : δ * (‖w₀ - star (kadenSpiralRadiusParam μ t s)‖ / 2) ≤
        ‖w - star (kadenSpiralRadiusParam μ t s)‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul h1' h2' (by positivity) (le_trans hδ.le h1')
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hsp, norm_pow]
    calc s ^ (1 - 1 / μ) / ‖w - star (kadenSpiralRadiusParam μ t s)‖ ^ 2
        ≤ s ^ (1 - 1 / μ) / (δ * (‖w₀ - star (kadenSpiralRadiusParam μ t s)‖ / 2)) :=
          div_le_div_of_nonneg_left hsp (by positivity) hprod
      _ = bound s := by
          dsimp [bound]
          field_simp [hδ.ne', hw₀_pos.ne']
  have h_diff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball w₀ δ,
        HasFDerivAt (fun z ↦ F z s) (ContinuousLinearMap.toSpanSingleton ℂ (F' w s)) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have hstar_mem : star w ∈ Metric.ball (star w₀) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← star_sub, norm_star]
      simpa [dist_eq_norm] using hw
    obtain ⟨h1, _⟩ := hlow (star w) hstar_mem s hs.out
    have hstar_w : star (star w - kadenSpiralRadiusParam μ t s) =
        w - star (kadenSpiralRadiusParam μ t s) := by simp
    have h1' : δ ≤ ‖w - star (kadenSpiralRadiusParam μ t s)‖ := by
      rw [← hstar_w, norm_star]
      exact h1
    have hne : w - star (kadenSpiralRadiusParam μ t s) ≠ 0 := by
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le hδ h1'
    have hd1 : HasDerivAt (fun z : ℂ ↦ z - star (kadenSpiralRadiusParam μ t s)) 1 w :=
      (hasDerivAt_id w).sub_const _
    have hd2 : HasDerivAt
        (fun z : ℂ ↦ ((s ^ (1 - 1 / μ) : ℝ) : ℂ) / (z - star (kadenSpiralRadiusParam μ t s)))
        (F' w s) w := by
      have hinv := hd1.inv hne
      simpa [F', div_eq_mul_inv] using hinv.const_mul ((s ^ (1 - 1 / μ) : ℝ) : ℂ)
    exact hd2.hasFDerivAt
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds w₀ hδ) hF_meas hF_int hF'_meas
    (by
      filter_upwards [h_lip] with s hs w hw
      simpa [ContinuousLinearMap.norm_toSpanSingleton] using hs w hw)
    hbound_int h_diff
  exact (hderiv.const_smul
    (((2 - 1 / μ : ℝ) : ℂ) *
      (Complex.I / (2 * (Real.pi : ℂ))))).differentiableAt.differentiableWithinAt

private lemma contDiffOn_kadenCauchyTransform {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ) :
    ContDiffOn ℝ ⊤ (kadenCauchyTransform μ t) (star ⁻¹' kadenSpiralCurve μ t)ᶜ :=
  ((differentiableOn_kadenCauchyTransform hμ₁ hμ₂ t).contDiffOn
    ((isClosed_kadenSpiralCurve μ t).preimage continuous_star).isOpen_compl).restrict_scalars ℝ

/-! ### Explicit radial integral and self-similar scaling -/

/-- Radial integration identity for Kaden's spiral vorticity measure $\omega_t$ for
$\mu > 1/2$ and any measurable $f : \mathbb{C} \to \mathbb{C}$. -/
theorem integral_kadenVorticityMeasure {μ : ℝ} (hμ : 1 / 2 < μ) (t : ℝ)
    {f : ℂ → ℂ} (hf : Measurable f) :
    ∫ u, f u ∂(kadenVorticityMeasure μ t) =
      ((2 - 1 / μ : ℝ) : ℂ) *
        ∫ s in Ioi (0 : ℝ), ((s ^ (1 - 1 / μ) : ℝ) : ℂ) * f (kadenSpiralRadiusParam μ t s) := by
  have hmeas_d : AEMeasurable (kadenDensity μ) (volume.restrict (Ioi (0 : ℝ))) := by
    have h : kadenDensity μ = fun s : ℝ ↦ (2 - 1 / μ) * s ^ (1 - 1 / μ) :=
      funext (kadenDensity_def μ)
    rw [h]
    fun_prop
  have hmeas_f : Measurable (fun s ↦ f (kadenSpiralRadiusParam μ t s)) :=
    hf.comp (measurable_kadenSpiralRadiusParam μ t)
  rw [kadenVorticityMeasure_def,
    MeasureTheory.integral_map (measurable_kadenSpiralRadiusParam μ t).aemeasurable
      hf.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal hmeas_d (kadenDensity_ae_nonneg hμ)]
  have hpoint : ∀ s : ℝ, kadenDensity μ s • f (kadenSpiralRadiusParam μ t s) =
      ((2 - 1 / μ : ℝ) : ℂ) *
        (((s ^ (1 - 1 / μ) : ℝ) : ℂ) * f (kadenSpiralRadiusParam μ t s)) := fun s ↦ by
    simp only [kadenDensity_def, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [hpoint, MeasureTheory.integral_const_mul]

/-- Explicit radial Biot–Savart integral formula for Kaden's spiral velocity field
$v(z, t) = \bigl(2 - \frac{1}{\mu}\bigr)\frac{i}{2\pi}\int_0^\infty
\frac{s^{1 - 1/\mu}}{\overline{z} - s e^{-\frac{it}{2\pi} s^{-1/\mu}}}\,ds$. -/
theorem kadenVelocity_eq_integral {μ : ℝ} (hμ₁ : 1 / 2 < μ) (t : ℝ) (z : ℂ) :
    kadenVelocity μ t z =
      ((2 - 1 / μ : ℝ) : ℂ) * (Complex.I / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ),
          ((s ^ (1 - 1 / μ) : ℝ) : ℂ) / (star z - star (kadenSpiralRadiusParam μ t s)) := by
  have hmeas : Measurable (fun u : ℂ ↦ (star z - star u)⁻¹) := by fun_prop
  rw [kadenVelocity_def, biotSavartVelocityC_def, integral_kadenVorticityMeasure hμ₁ t hmeas]
  simp_rw [div_eq_mul_inv]
  ring

/-- Off-spiral $C^\infty$ regularity of Kaden's spiral velocity field $v(\cdot, t)$ on
$\mathbb{R}^2 \setminus \Sigma_t$ for $\mu \in (1/2, 1)$ and $t \in \mathbb{R}$. -/
theorem kadenVelocity_contDiffOn {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ) :
    ContDiffOn ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex x)))
      (toComplex ⁻¹' (kadenSpiralCurve μ t)ᶜ) := by
  let toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    { toFun := toComplex
      map_add' := toComplex_add
      map_smul' := fun c u ↦ by simp [toComplex_smul, Complex.real_smul]
      cont := continuous_toComplex }
  let ofComplexCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := ofComplex
      map_add' := ofComplex_add
      map_smul' := ofComplex_smul
      cont := continuous_ofComplex }
  let conjCLM : ℂ →L[ℝ] ℂ :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c z ↦ by simp [Complex.real_smul, mul_comm]
      cont := continuous_star }
  have hcomp : ContDiffOn ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ofComplexCLM (kadenCauchyTransform μ t (conjCLM (toComplexCLM x))))
      (toComplex ⁻¹' (kadenSpiralCurve μ t)ᶜ) := by
    refine ofComplexCLM.contDiff.comp_contDiffOn ?_
    refine (contDiffOn_kadenCauchyTransform hμ₁ hμ₂ t).comp
      (conjCLM.contDiff.comp toComplexCLM.contDiff).contDiffOn ?_
    intro x hx
    simpa [conjCLM, toComplexCLM] using hx
  refine hcomp.congr fun x _ ↦ ?_
  change ofComplex (kadenVelocity μ t (toComplex x)) =
    ofComplex (kadenCauchyTransform μ t (star (toComplex x)))
  rw [kadenVelocity_eq_integral hμ₁ t (toComplex x)]
  rfl

private lemma kadenVelocity_div_and_curl_zero {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ toComplex ⁻¹' (kadenSpiralCurve μ t)ᶜ) :
    TauCeti.PDE.pointwiseDiv
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x = 0 ∧
    planarCurl2D
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x = 0 := by
  have hw₀ : star (toComplex x) ∈ (star ⁻¹' kadenSpiralCurve μ t)ᶜ := by simpa using hx
  have hopen : IsOpen (star ⁻¹' kadenSpiralCurve μ t)ᶜ :=
    ((isClosed_kadenSpiralCurve μ t).preimage continuous_star).isOpen_compl
  have hd_F : DifferentiableAt ℂ (kadenCauchyTransform μ t) (star (toComplex x)) :=
    (differentiableOn_kadenCauchyTransform hμ₁ hμ₂ t).differentiableAt (hopen.mem_nhds hw₀)
  set F' : ℂ := deriv (kadenCauchyTransform μ t) (star (toComplex x))
  have hF'_deriv : HasDerivAt (kadenCauchyTransform μ t) F' (star (toComplex x)) :=
    hd_F.hasDerivAt
  let toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    { toFun := toComplex
      map_add' := toComplex_add
      map_smul' := fun c u ↦ by simp [toComplex_smul, Complex.real_smul]
      cont := continuous_toComplex }
  let ofComplexCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := ofComplex
      map_add' := ofComplex_add
      map_smul' := ofComplex_smul
      cont := continuous_ofComplex }
  let conjCLM : ℂ →L[ℝ] ℂ :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c z ↦ by simp [Complex.real_smul, mul_comm]
      cont := continuous_star }
  have hF'_real : HasFDerivAt (kadenCauchyTransform μ t)
      ((ContinuousLinearMap.toSpanSingleton ℂ F').restrictScalars ℝ) (star (toComplex x)) :=
    hF'_deriv.hasFDerivAt.restrictScalars ℝ
  have hchain : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ofComplexCLM (kadenCauchyTransform μ t (conjCLM (toComplexCLM y))))
      (ofComplexCLM.comp
        (((ContinuousLinearMap.toSpanSingleton ℂ F').restrictScalars ℝ).comp
          (conjCLM.comp toComplexCLM))) x :=
    ofComplexCLM.hasFDerivAt.comp x
      (HasFDerivAt.comp (g := kadenCauchyTransform μ t) (f := conjCLM.comp toComplexCLM) x
        hF'_real (conjCLM.comp toComplexCLM).hasFDerivAt)
  have heq_fn :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ofComplexCLM (kadenCauchyTransform μ t (conjCLM (toComplexCLM y)))) := by
    refine funext fun y ↦ ?_
    change ofComplex (kadenVelocity μ t (toComplex y)) =
      ofComplex (kadenCauchyTransform μ t (star (toComplex y)))
    rw [kadenVelocity_eq_integral hμ₁ t (toComplex y)]
    rfl
  have hfderiv : fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x =
      ofComplexCLM.comp
        (((ContinuousLinearMap.toSpanSingleton ℂ F').restrictScalars ℝ).comp
          (conjCLM.comp toComplexCLM)) := by
    rw [heq_fn, hchain.fderiv]
  have he0 : fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x
      (EuclideanSpace.single 0 1) = ofComplex F' := by
    rw [hfderiv]
    ext i
    fin_cases i <;> simp [ofComplexCLM, conjCLM, toComplexCLM, ofComplex_def, toComplex_def,
      EuclideanSpace.single, ContinuousLinearMap.toSpanSingleton_apply]
  have he1 : fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x
      (EuclideanSpace.single 1 1) = ofComplex (F' * (-Complex.I)) := by
    rw [hfderiv]
    ext i
    fin_cases i <;> simp [ofComplexCLM, conjCLM, toComplexCLM, ofComplex_def, toComplex_def,
      EuclideanSpace.single, ContinuousLinearMap.toSpanSingleton_apply]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, he0, he1]
    simp [ofComplex_def]
  · have hcurl :
        TauCeti.PDE.scalarCurl2D
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x =
          0 := by
      rw [TauCeti.PDE.scalarCurl2D_def, he0, he1]
      simp [ofComplex_def]
    exact hcurl

/-- Pointwise incompressibility $\mathrm{div}\, v(\cdot, t) = 0$ on
$\mathbb{R}^2 \setminus \Sigma_t$ for $\mu \in (1/2, 1)$ and $t \in \mathbb{R}$. -/
theorem kadenVelocity_pointwiseDiv_eq_zero {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ toComplex ⁻¹' (kadenSpiralCurve μ t)ᶜ) :
    TauCeti.PDE.pointwiseDiv
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x = 0 :=
  (kadenVelocity_div_and_curl_zero hμ₁ hμ₂ t hx).1

/-- Pointwise irrotationality $\mathrm{curl}\, v(\cdot, t) = 0$ on
$\mathbb{R}^2 \setminus \Sigma_t$ for $\mu \in (1/2, 1)$ and $t \in \mathbb{R}$. -/
theorem kadenVelocity_planarCurl2D_eq_zero {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ toComplex ⁻¹' (kadenSpiralCurve μ t)ᶜ) :
    planarCurl2D
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofComplex (kadenVelocity μ t (toComplex y))) x = 0 :=
  (kadenVelocity_div_and_curl_zero hμ₁ hμ₂ t hx).2

private lemma kadenSpiralRadiusParam_mul_rpow {μ t s : ℝ} (hμ : 0 < μ) (ht : 0 < t)
    (hs : 0 < s) :
    kadenSpiralRadiusParam μ t (s * t ^ μ) =
      ((t ^ μ : ℝ) : ℂ) * kadenSpiralRadiusParam μ 1 s := by
  have hst_pow : (s * t ^ μ) ^ (-1 / μ) = s ^ (-1 / μ) * t⁻¹ := by
    rw [Real.mul_rpow hs.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    have hexp : μ * (-1 / μ) = -1 := by field_simp [hμ.ne']
    rw [hexp, Real.rpow_neg_one]
  have hang : (t / (2 * Real.pi)) * (s * t ^ μ) ^ (-1 / μ) =
      (1 / (2 * Real.pi)) * s ^ (-1 / μ) := by
    rw [hst_pow]
    calc (t / (2 * Real.pi)) * (s ^ (-1 / μ) * t⁻¹)
        = (t * t⁻¹) * ((1 / (2 * Real.pi)) * s ^ (-1 / μ)) := by ring
      _ = (1 / (2 * Real.pi)) * s ^ (-1 / μ) := by rw [mul_inv_cancel₀ ht.ne', one_mul]
  simp only [kadenSpiralRadiusParam_def, hang, Complex.ofReal_mul]
  ring

private lemma map_mul_right_volume_Ioi {c : ℝ} (hc : 0 < c) :
    Measure.map (fun s : ℝ ↦ s * c) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  ext A hA
  rw [Measure.map_apply (measurable_mul_const c) hA,
    Measure.restrict_apply (measurable_mul_const c hA),
    smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hpre : (fun s : ℝ ↦ s * c) ⁻¹' A ∩ Ioi 0 = (fun s : ℝ ↦ s * c) ⁻¹' (A ∩ Ioi 0) := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_pos h2 hc⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, pos_of_mul_pos_left h2 hc.le⟩⟩
  rw [hpre, Real.volume_preimage_mul_right hc.ne', abs_of_pos (inv_pos.mpr hc)]

private lemma integral_Ioi_mul_right {c : ℝ} (hc : 0 < c) (g : ℝ → ℂ) :
    ∫ ζ in Ioi (0 : ℝ), g ζ = c • ∫ s in Ioi (0 : ℝ), g (s * c) := by
  by_cases hg : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ)))
  · have hmap := congrArg (fun ν : Measure ℝ ↦ ∫ ζ, g ζ ∂ν) (map_mul_right_volume_Ioi hc)
    rw [MeasureTheory.integral_map (measurable_mul_const c).aemeasurable
        (by rw [map_mul_right_volume_Ioi hc]; exact hg.smul_measure _),
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hc).le] at hmap
    rw [hmap, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hc.ne', one_smul]
  · have hg' : ¬AEStronglyMeasurable (fun s : ℝ ↦ g (s * c)) (volume.restrict (Ioi (0 : ℝ))) := by
      intro hgm
      apply hg
      have hmap_inv := map_mul_right_volume_Ioi (inv_pos.mpr hc)
      have h1 : AEStronglyMeasurable (fun s : ℝ ↦ g (s * c))
          (ENNReal.ofReal c⁻¹⁻¹ • volume.restrict (Ioi (0 : ℝ))) := hgm.smul_measure _
      rw [← hmap_inv] at h1
      have hgm' := h1.comp_measurable (measurable_mul_const c⁻¹)
      have heq : (fun s : ℝ ↦ g (s * c)) ∘ (fun s : ℝ ↦ s * c⁻¹) = g := funext fun ζ ↦ by
        simp [mul_assoc, inv_mul_cancel₀ hc.ne']
      rwa [heq] at hgm'
    rw [integral_non_aestronglyMeasurable hg, integral_non_aestronglyMeasurable hg', smul_zero]

/-- Self-similar scaling law $v(z, t) = t^{\mu - 1} w(t^{-\mu} z)$ for Kaden's spiral velocity
field for $t > 0$. -/
theorem kadenVelocity_scaling {μ : ℝ} (hμ₁ : 1 / 2 < μ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    kadenVelocity μ t z = (t ^ (μ - 1) : ℝ) • kadenProfile μ ((t ^ (-μ) : ℝ) • z) := by
  have hμ0 : 0 < μ := by linarith
  rw [kadenVelocity_eq_integral hμ₁ t z, kadenProfile_def,
    kadenVelocity_eq_integral hμ₁ 1 ((t ^ (-μ) : ℝ) • z),
    integral_Ioi_mul_right (Real.rpow_pos_of_pos ht μ)]
  have hint_congr : EqOn (fun s ↦ kadenIntegrand μ t z (s * t ^ μ))
      (fun s ↦ (((t ^ (μ - 1) : ℝ) * (t ^ (-μ) : ℝ)) : ℂ) *
        kadenIntegrand μ 1 ((t ^ (-μ) : ℝ) • z) s) (Ioi (0 : ℝ)) := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hnum : (((s * t ^ μ) ^ (1 - 1 / μ) : ℝ) : ℂ) =
        ((t ^ (μ - 1) : ℝ) : ℂ) * ((s ^ (1 - 1 / μ) : ℝ) : ℂ) := by
      have hr : (s * t ^ μ) ^ (1 - 1 / μ) = t ^ (μ - 1) * s ^ (1 - 1 / μ) := by
        rw [Real.mul_rpow hs_pos.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
        have hexp : μ * (1 - 1 / μ) = μ - 1 := by field_simp [hμ0.ne']
        rw [hexp, mul_comm]
      rw [hr, Complex.ofReal_mul]
    have hden : star z - star (kadenSpiralRadiusParam μ t (s * t ^ μ)) =
        ((t ^ μ : ℝ) : ℂ) *
          (star ((t ^ (-μ) : ℝ) • z) - star (kadenSpiralRadiusParam μ 1 s)) := by
      rw [kadenSpiralRadiusParam_mul_rpow hμ0 ht hs_pos, Complex.real_smul,
        star_mul, star_mul, Complex.star_def,
        mul_comm ((starRingEnd ℂ) (kadenSpiralRadiusParam μ 1 s))]
      simp only [Complex.conj_ofReal]
      have h1 : ((t ^ μ : ℝ) : ℂ) * ((t ^ (-μ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      calc (starRingEnd ℂ) z - ((t ^ μ : ℝ) : ℂ) * (starRingEnd ℂ) (kadenSpiralRadiusParam μ 1 s)
          = (((t ^ μ : ℝ) : ℂ) * ((t ^ (-μ) : ℝ) : ℂ)) * (starRingEnd ℂ) z -
              ((t ^ μ : ℝ) : ℂ) * (starRingEnd ℂ) (kadenSpiralRadiusParam μ 1 s) := by
            rw [h1, one_mul]
        _ = ((t ^ μ : ℝ) : ℂ) *
              ((starRingEnd ℂ) z * ((t ^ (-μ) : ℝ) : ℂ) -
                (starRingEnd ℂ) (kadenSpiralRadiusParam μ 1 s)) := by ring
    have hinv_t : (((t ^ μ : ℝ) : ℂ))⁻¹ = ((t ^ (-μ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Real.rpow_neg ht.le]
    dsimp only [kadenIntegrand]
    rw [hnum, hden, div_mul_eq_div_div, div_eq_mul_inv _ ((t ^ μ : ℝ) : ℂ), hinv_t]
    ring
  have hint_eq : ∫ s in Ioi (0 : ℝ), kadenIntegrand μ t z (s * t ^ μ) =
      ∫ s in Ioi (0 : ℝ),
        (((t ^ (μ - 1) : ℝ) * (t ^ (-μ) : ℝ)) : ℂ) *
          kadenIntegrand μ 1 ((t ^ (-μ) : ℝ) • z) s :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hint_congr
  dsimp only [kadenIntegrand] at hint_eq
  rw [hint_eq, MeasureTheory.integral_const_mul, Complex.real_smul, Complex.real_smul]
  have ht_cancel : ((t ^ μ : ℝ) : ℂ) * (((t ^ (μ - 1) : ℝ) : ℂ) * ((t ^ (-μ) : ℝ) : ℂ)) =
      ((t ^ (μ - 1) : ℝ) : ℂ) := by
    rw [mul_left_comm, ← Complex.ofReal_mul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one, mul_one]
  set I := ∫ s in Ioi (0 : ℝ), kadenIntegrand μ 1 ((t ^ (-μ) : ℝ) • z) s
  calc ((2 - 1 / μ : ℝ) : ℂ) * (Complex.I / (2 * Real.pi)) *
        (((t ^ μ : ℝ) : ℂ) * ((((t ^ (μ - 1) : ℝ) : ℂ) * ((t ^ (-μ) : ℝ) : ℂ)) * I))
      = (((t ^ μ : ℝ) : ℂ) * (((t ^ (μ - 1) : ℝ) : ℂ) * ((t ^ (-μ) : ℝ) : ℂ))) *
          (((2 - 1 / μ : ℝ) : ℂ) * (Complex.I / (2 * Real.pi)) * I) := by ring
    _ = ((t ^ (μ - 1) : ℝ) : ℂ) *
          (((2 - 1 / μ : ℝ) : ℂ) * (Complex.I / (2 * Real.pi)) * I) := by rw [ht_cancel]

/-! ### Complex inner and outer vorticity moment estimates -/

/-- Radial integral formula for the inner moments $m_{r,n}(\omega_t)$ of Kaden's spiral
vorticity for $\mu > 1/2$ and every $r \in \mathbb{R}$. -/
theorem innerMoment_kadenVorticityMeasure {μ : ℝ} (hμ : 1 / 2 < μ) (t r : ℝ) (n : ℕ) :
    innerMoment (kadenVorticityMeasure μ t) r n =
      ((2 - 1 / μ : ℝ) : ℂ) *
        ∫ s in Ioo (0 : ℝ) r,
          ((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ n := by
  have hmeas_d : Measurable (kadenDensity μ) := by
    have h : kadenDensity μ = fun s : ℝ ↦ (2 - 1 / μ) * s ^ (1 - 1 / μ) :=
      funext (kadenDensity_def μ)
    rw [h]
    fun_prop
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] kadenDensity μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [kadenDensity_def]
    exact mul_nonneg (kadenExponent_pos hμ).le (Real.rpow_nonneg hs.1.le _)
  rw [innerMoment_def, kadenVorticityMeasure_def,
    MeasureTheory.setIntegral_map measurableSet_ball (by fun_prop)
      (measurable_kadenSpiralRadiusParam μ t).aemeasurable]
  have hpre : kadenSpiralRadiusParam μ t ⁻¹' Metric.ball (0 : ℂ) r ∩ Ioi (0 : ℝ) = Ioo 0 r := by
    ext s
    simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by rwa [norm_kadenSpiralRadiusParam μ t h2.le] at h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [norm_kadenSpiralRadiusParam μ t h1.le], h1⟩⟩
  rw [MeasureTheory.restrict_withDensity
      ((measurable_kadenSpiralRadiusParam μ t) measurableSet_ball),
    MeasureTheory.Measure.restrict_restrict
      ((measurable_kadenSpiralRadiusParam μ t) measurableSet_ball),
    hpre, TauCeti.Probability.integral_withDensity_ofReal hmeas_d.aemeasurable hnn_oo]
  have hpoint : ∀ s : ℝ, kadenDensity μ s • (kadenSpiralRadiusParam μ t s) ^ n =
      ((2 - 1 / μ : ℝ) : ℂ) *
        (((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ n) := fun s ↦ by
    simp only [kadenDensity_def, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [hpoint, MeasureTheory.integral_const_mul]

/-- Radial integral formula for the outer moments $M_{r,k}(\omega_t)$ of Kaden's spiral
vorticity for $\mu > 1/2$ and $r > 0$. -/
theorem outerMoment_kadenVorticityMeasure {μ : ℝ} (hμ : 1 / 2 < μ) (t : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    outerMoment (kadenVorticityMeasure μ t) r k =
      ((2 - 1 / μ : ℝ) : ℂ) *
        ∫ s in Ioi r,
          ((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ (-(k : ℤ)) := by
  have hmeas_d : Measurable (kadenDensity μ) := by
    have h : kadenDensity μ = fun s : ℝ ↦ (2 - 1 / μ) * s ^ (1 - 1 / μ) :=
      funext (kadenDensity_def μ)
    rw [h]
    fun_prop
  have hnn_ci : 0 ≤ᵐ[volume.restrict (Ici r)] kadenDensity μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [kadenDensity_def]
    exact mul_nonneg (kadenExponent_pos hμ).le
      (Real.rpow_nonneg (le_trans hr.le hs) _)
  rw [outerMoment_def, kadenVorticityMeasure_def,
    MeasureTheory.setIntegral_map measurableSet_ball.compl (by fun_prop)
      (measurable_kadenSpiralRadiusParam μ t).aemeasurable]
  have hpre :
      kadenSpiralRadiusParam μ t ⁻¹' (Metric.ball (0 : ℂ) r)ᶜ ∩ Ioi (0 : ℝ) = Ici r := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_ball, dist_zero_right,
      not_lt, mem_Ioi, mem_Ici]
    refine ⟨fun ⟨h1, h2⟩ ↦ by rwa [norm_kadenSpiralRadiusParam μ t h2.le] at h1, fun h1 ↦ ?_⟩
    have h2 : 0 < s := lt_of_lt_of_le hr h1
    exact ⟨by rwa [norm_kadenSpiralRadiusParam μ t h2.le], h2⟩
  rw [MeasureTheory.restrict_withDensity
      ((measurable_kadenSpiralRadiusParam μ t) measurableSet_ball.compl),
    MeasureTheory.Measure.restrict_restrict
      ((measurable_kadenSpiralRadiusParam μ t) measurableSet_ball.compl),
    hpre, TauCeti.Probability.integral_withDensity_ofReal hmeas_d.aemeasurable hnn_ci,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hpoint : ∀ s : ℝ, kadenDensity μ s • (kadenSpiralRadiusParam μ t s) ^ (-(k : ℤ)) =
      ((2 - 1 / μ : ℝ) : ℂ) *
        (((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ (-(k : ℤ))) := fun s ↦ by
    simp only [kadenDensity_def, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [hpoint, MeasureTheory.integral_const_mul]

/-- Exact zeroth inner moment $m_{r,0}(\omega_t) = r^{2 - 1/\mu}$ of Kaden's spiral vorticity. -/
theorem kaden_innerMoment_zero {μ : ℝ} (hμ₁ : 1 / 2 < μ) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    innerMoment (kadenVorticityMeasure μ t) r 0 = ((r ^ (2 - 1 / μ) : ℝ) : ℂ) := by
  have hα : 0 < 2 - 1 / μ := kadenExponent_pos hμ₁
  rw [innerMoment_kadenVorticityMeasure hμ₁ t r 0]
  simp only [pow_zero, mul_one]
  have hcast : (∫ s in Ioo (0 : ℝ) r, ((s ^ (1 - 1 / μ) : ℝ) : ℂ)) =
      (((∫ s in (0 : ℝ)..r, s ^ (1 - 1 / μ)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hr.le, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_ofReal
  have hexp : 1 - 1 / μ + 1 = 2 - 1 / μ := by ring
  rw [hcast, integral_rpow (Or.inl (by linarith)), hexp, Real.zero_rpow hα.ne', sub_zero,
    ← Complex.ofReal_mul, mul_div_cancel₀ _ hα.ne']

/-- Norm of the zeroth inner moment $\|m_{r,0}(\omega_t)\| = r^{2 - 1/\mu}$. -/
theorem norm_kaden_innerMoment_zero {μ : ℝ} (hμ₁ : 1 / 2 < μ) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖innerMoment (kadenVorticityMeasure μ t) r 0‖ = r ^ (2 - 1 / μ) := by
  rw [kaden_innerMoment_zero hμ₁ t hr, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]

/-- Upper bound $\|m_{r,n}(\omega_t)\| \le \frac{1}{n + 2 - 1/\mu} r^{n + 2 - 1/\mu}$
for inner moments ($n \ge 1$) of Kaden's spiral vorticity. -/
theorem kaden_innerMoment_bound {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    ‖innerMoment (kadenVorticityMeasure μ t) r n‖ ≤
      (1 / ((n : ℝ) + 2 - 1 / μ)) * r ^ ((n : ℝ) + 2 - 1 / μ) := by
  have hα_pos : 0 < 2 - 1 / μ := kadenExponent_pos hμ₁
  have hα_lt_one : 2 - 1 / μ < 1 := kadenExponent_lt_one hμ₁ hμ₂
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden_pos : 0 < (n : ℝ) + 2 - 1 / μ := by linarith
  rw [innerMoment_kadenVorticityMeasure hμ₁ t r n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hα_pos.le]
  have hnorm_eq :
      EqOn (fun s : ℝ ↦ ‖((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ n‖)
        (fun s : ℝ ↦ s ^ ((n : ℝ) + 1 - 1 / μ)) (Ioo 0 r) := by
    intro s hs
    dsimp only
    rw [norm_mul, norm_pow, norm_kadenSpiralRadiusParam μ t hs.1.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), ← Real.rpow_natCast, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hint_le :
      ‖∫ s in Ioo (0 : ℝ) r, ((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ n‖ ≤
        ∫ s in Ioo (0 : ℝ) r, s ^ ((n : ℝ) + 1 - 1 / μ) :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hnorm_eq)
  have hexp : (n : ℝ) + 1 - 1 / μ + 1 = (n : ℝ) + 2 - 1 / μ := by ring
  have hint_val : ∫ s in Ioo (0 : ℝ) r, s ^ ((n : ℝ) + 1 - 1 / μ) =
      r ^ ((n : ℝ) + 2 - 1 / μ) / ((n : ℝ) + 2 - 1 / μ) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith)), hexp, Real.zero_rpow hden_pos.ne', sub_zero]
  have hval_nonneg : 0 ≤ r ^ ((n : ℝ) + 2 - 1 / μ) / ((n : ℝ) + 2 - 1 / μ) := by positivity
  exact (mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_val) hα_pos.le).trans
    ((mul_le_mul_of_nonneg_right hα_lt_one.le hval_nonneg).trans_eq (by ring))

/-- Upper bound $\|M_{r,n}(\omega_t)\| \le -\frac{1}{-n + 2 - 1/\mu} r^{-n + 2 - 1/\mu}$
for outer moments ($n \ge 1$) of Kaden's spiral vorticity. -/
theorem kaden_outerMoment_bound {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    ‖outerMoment (kadenVorticityMeasure μ t) r n‖ ≤
      -(1 / (-(n : ℝ) + 2 - 1 / μ)) * r ^ (-(n : ℝ) + 2 - 1 / μ) := by
  have hα_pos : 0 < 2 - 1 / μ := kadenExponent_pos hμ₁
  have hα_lt_one : 2 - 1 / μ < 1 := kadenExponent_lt_one hμ₁ hμ₂
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden_neg : -(n : ℝ) + 2 - 1 / μ < 0 := by linarith
  rw [outerMoment_kadenVorticityMeasure hμ₁ t hr n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hα_pos.le]
  have hnorm_eq : EqOn
      (fun s : ℝ ↦ ‖((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ (-(n : ℤ))‖)
      (fun s : ℝ ↦ s ^ (-(n : ℝ) + 1 - 1 / μ)) (Ioi r) := by
    intro s hs
    dsimp only
    have hs_pos : 0 < s := lt_trans hr hs
    rw [norm_mul, norm_zpow, norm_kadenSpiralRadiusParam μ t hs_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_intCast,
      ← Real.rpow_add hs_pos]
    congr 1
    simp only [Int.cast_neg, Int.cast_natCast]
    ring
  have hint_le :
      ‖∫ s in Ioi r, ((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ (-(n : ℤ))‖ ≤
        ∫ s in Ioi r, s ^ (-(n : ℝ) + 1 - 1 / μ) :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnorm_eq)
  have hint_val : ∫ s in Ioi r, s ^ (-(n : ℝ) + 1 - 1 / μ) =
      -(1 / (-(n : ℝ) + 2 - 1 / μ)) * r ^ (-(n : ℝ) + 2 - 1 / μ) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -(n : ℝ) + 1 - 1 / μ < -1) hr]
    have hexp2 : -(n : ℝ) + 1 - 1 / μ + 1 = -(n : ℝ) + 2 - 1 / μ := by ring
    rw [hexp2]
    ring
  have hval_nonneg : 0 ≤ -(1 / (-(n : ℝ) + 2 - 1 / μ)) * r ^ (-(n : ℝ) + 2 - 1 / μ) := by
    have h1 : 0 < -(1 / (-(n : ℝ) + 2 - 1 / μ)) := by
      rw [neg_pos, div_neg_iff]
      exact Or.inl ⟨zero_lt_one, hden_neg⟩
    exact mul_nonneg h1.le (Real.rpow_nonneg hr.le _)
  exact (mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_val) hα_pos.le).trans
    ((mul_le_mul_of_nonneg_right hα_lt_one.le hval_nonneg).trans_eq (one_mul _))

end Papers.arxiv_2305_15356
