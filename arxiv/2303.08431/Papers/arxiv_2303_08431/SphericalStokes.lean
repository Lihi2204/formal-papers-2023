module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.ZerothOrder
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import PaperLib.Optimization.FirstOrder.BallSmoothing
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Localized Spherical Stokes Identity and Smoothing-Bias Bound

This module proves the localized Flaxman--Kalai--McMahan spherical Stokes identity on a closed ball
`Metric.closedBall x r` and the resulting `e₁ ≤ h * r` zeroth-order smoothing-bias bound from
Section 6.7 of `arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.localized_spherical_stokes`: localized spherical Stokes identity
  relating `uniformSphereMeasure` to `uniformBallMeasure`.
* `Papers.arxiv_2303_08431.integral_sphereMeasure_eq_uniformBallMeasure`: pushforward form over
  `sphereMeasure E r`.
* `Papers.arxiv_2303_08431.localized_spherical_stokes_bias_le`: smoothing-bias bound `e₁ ≤ h * r`.

## Source correspondence

* `arxiv.tex`, Section 6.7 (`\label{eq:e_1}`,
  `arxiv.tex:1261--1273`), `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2303_08431

/-! ### 2. Localized Spherical Stokes Identity and Smoothing-Bias Bound `e₁` -/

section LocalizedStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def innerBump (α : ℝ) (u : E) : ℝ :=
  Real.smoothTransition ((2 / (1 - α)) * ((1 + α) / 2 - ‖u‖))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma innerBump_eq_one {α : ℝ} (hα : α < 1) {u : E} (hu : ‖u‖ ≤ α) :
    innerBump α u = 1 := by
  have hpos : 0 < 1 - α := sub_pos.2 hα
  have h1 : 1 ≤ (2 / (1 - α)) * ((1 + α) / 2 - ‖u‖) := by
    have : (1 - α) / 2 ≤ (1 + α) / 2 - ‖u‖ := by linarith
    calc (1 : ℝ) = (2 / (1 - α)) * ((1 - α) / 2) := by field_simp
      _ ≤ (2 / (1 - α)) * ((1 + α) / 2 - ‖u‖) := mul_le_mul_of_nonneg_left this (by positivity)
  exact Real.smoothTransition.one_of_one_le h1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma innerBump_eq_zero {α : ℝ} (hα : α < 1) {u : E} (hu : (1 + α) / 2 ≤ ‖u‖) :
    innerBump α u = 0 := by
  have hpos : 0 < 1 - α := sub_pos.2 hα
  exact Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_innerBump {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u : E) :
    HasFDerivAt (innerBump α)
      ((-(2 / (1 - α)) * deriv Real.smoothTransition ((2 / (1 - α)) * ((1 + α) / 2 - ‖u‖)) *
        ‖u‖⁻¹) • innerSL ℝ u) u := by
  by_cases hu : u = 0
  · subst hu
    simp only [norm_zero, inv_zero, mul_zero, zero_smul]
    refine (hasFDerivAt_const (1 : ℝ) (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) hα0] with y hy
    exact innerBump_eq_one hα1 (mem_ball_zero_iff.1 hy).le
  · have hlin :
        HasDerivAt (fun t : ℝ ↦ (2 / (1 - α)) * ((1 + α) / 2 - t)) (-(2 / (1 - α))) ‖u‖ := by
      simpa [sub_eq_add_neg] using
        ((hasDerivAt_const ‖u‖ ((1 + α) / 2)).sub (hasDerivAt_id ‖u‖)).const_mul (2 / (1 - α))
    have hcomp := hlin.smoothTransition.comp_hasFDerivAt u (TauCeti.hasFDerivAt_norm_of_ne hu)
    refine hcomp.congr_fderiv ?_
    ext w; simp [smul_eq_mul]; ring

/-- Localized unit-ball divergence identity via radial shrinking `u ↦ h (α • u)` and smooth cutoff
extension to all of `E`, invoking `TauCeti.integral_ball_inner_grad_eq_toSphere`. -/
private theorem integral_ball_inner_grad_eq_toSphere_local {h : E → ℝ} {g : E → E}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hg_cont : ContinuousOn g (closedBall (0 : E) 1))
    (hh : ∀ u ∈ ball (0 : E) 1, HasFDerivAt h (innerSL ℝ (g u)) u) (v : E) :
    ∫ u in ball (0 : E) 1, ⟪g u, v⟫_ℝ ∂(volume : Measure E) =
      ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * h (s : E) ∂(volume : Measure E).toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim v 0]
  have hstep : ∀ {α : ℝ}, 0 < α → α < 1 →
      ∫ u in ball (0 : E) 1, ⟪α • g (α • u), v⟫_ℝ ∂(volume : Measure E) =
        ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * h (α • (s : E))
          ∂(volume : Measure E).toSphere := by
    intro α hα0 hα1
    set β : ℝ := (1 + α) / 2
    have hβ_def : β = (1 + α) / 2 := rfl
    have hαβ : α < β := by rw [hβ_def]; linarith
    have hβ1 : β < 1 := by rw [hβ_def]; linarith
    let χ : E → ℝ := innerBump α
    let hExt : E → ℝ := fun u ↦ χ u * h u
    let gExt : E → E := fun u ↦
      χ u • g u +
        (-(2 / (1 - α)) * deriv Real.smoothTransition ((2 / (1 - α)) * (β - ‖u‖)) *
          ‖u‖⁻¹ * h u) • u
    have hh_at : ∀ u ∈ ball (0 : E) 1, ContinuousAt h u := fun u hu ↦
      (hh_cont.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hu)
    have hg_at : ∀ u ∈ ball (0 : E) 1, ContinuousAt g u := fun u hu ↦
      (hg_cont.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hu)
    have hderiv_ext : ∀ u : E, HasFDerivAt hExt (innerSL ℝ (gExt u)) u := fun u ↦ by
      rcases lt_or_ge ‖u‖ 1 with hu | hu
      · have hmul := (hasFDerivAt_innerBump hα0 hα1 u).mul (hh u (mem_ball_zero_iff.2 hu))
        refine hmul.congr_fderiv ?_
        ext w
        simp only [gExt, χ, β, add_apply, smul_apply, innerSL_apply_apply, map_add,
          real_inner_smul_left, smul_eq_mul]
        ring
      · have hgt : β < ‖u‖ := by linarith
        have hχ0 : χ u = 0 := innerBump_eq_zero hα1 hgt.le
        have hder0 : deriv Real.smoothTransition ((2 / (1 - α)) * (β - ‖u‖)) = 0 :=
          Real.smoothTransition.deriv_of_neg
            (mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hgt))
        have hg0 : gExt u = 0 := by simp [gExt, hχ0, hder0]
        rw [hg0, map_zero]
        refine (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        simp [hExt, χ, innerBump_eq_zero hα1 hy.le]
    have hgExt_cont : Continuous gExt := by
      rw [continuous_iff_continuousAt]
      intro u
      rcases lt_or_ge ‖u‖ α with huα | huα
      · have hev : gExt =ᶠ[𝓝 u] g := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds huα] with y hy
          have hχ1 : χ y = 1 := innerBump_eq_one hα1 hy.le
          have h1lt : 1 < (2 / (1 - α)) * (β - ‖y‖) := by
            have hpos : 0 < 1 - α := sub_pos.2 hα1
            have : (1 - α) / 2 < β - ‖y‖ := by simp only [β]; linarith
            calc (1 : ℝ) = (2 / (1 - α)) * ((1 - α) / 2) := by field_simp
              _ < (2 / (1 - α)) * (β - ‖y‖) := mul_lt_mul_of_pos_left this (by positivity)
          simp [gExt, hχ1, Real.smoothTransition.deriv_of_one_lt h1lt]
        exact (hg_at u (mem_ball_zero_iff.2 (huα.trans hα1))).congr hev.symm
      · rcases lt_or_ge ‖u‖ 1 with hu1 | hu1
        · have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at huα; linarith
          have hχ_cont : ContinuousAt χ u :=
            ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
              (continuous_const.mul (continuous_const.sub continuous_norm))).continuousAt
          have hd_cont : ContinuousAt
              (fun y : E ↦ deriv Real.smoothTransition ((2 / (1 - α)) * (β - ‖y‖))) u :=
            (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
              (continuous_const.mul (continuous_const.sub continuous_norm))).continuousAt
          exact (hχ_cont.smul (hg_at u (mem_ball_zero_iff.2 hu1))).add
            ((((continuousAt_const.mul hd_cont).mul
              (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hu0))).mul
              (hh_at u (mem_ball_zero_iff.2 hu1))).smul continuousAt_id)
        · have hgt : β < ‖u‖ := by linarith
          have hev : gExt =ᶠ[𝓝 u] fun _ ↦ 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
            have hχ0 : χ y = 0 := innerBump_eq_zero hα1 hy.le
            have hder0 : deriv Real.smoothTransition ((2 / (1 - α)) * (β - ‖y‖)) = 0 :=
              Real.smoothTransition.deriv_of_neg
                (mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hy))
            simp [gExt, hχ0, hder0]
          exact continuousAt_const.congr hev.symm
    have hcomp_deriv : ∀ u : E, HasFDerivAt (fun w : E ↦ hExt (α • w))
        (innerSL ℝ (α • gExt (α • u))) u := fun u ↦ by
      have hsc : HasFDerivAt (fun w : E ↦ α • w) (α • ContinuousLinearMap.id ℝ E) u :=
        (hasFDerivAt_id u).const_smul α
      refine ((hderiv_ext (α • u)).comp u hsc).congr_fderiv ?_
      ext w; simp
    have hcomp_cont : Continuous (fun u : E ↦ α • gExt (α • u)) :=
      continuous_const.smul (hgExt_cont.comp (continuous_const.smul continuous_id))
    have hdiv :=
      PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere hcomp_deriv hcomp_cont v
    have hL : ∫ u in ball (0 : E) 1, ⟪α • gExt (α • u), v⟫_ℝ ∂(volume : Measure E) =
        ∫ u in ball (0 : E) 1, ⟪α • g (α • u), v⟫_ℝ ∂(volume : Measure E) := by
      refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
      have hnorm : ‖α • u‖ < α := by
        rw [norm_smul, Real.norm_of_nonneg hα0.le]
        exact mul_lt_of_lt_one_right hα0 (mem_ball_zero_iff.1 hu)
      have hχ1 : χ (α • u) = 1 := innerBump_eq_one hα1 hnorm.le
      have h1lt : 1 < (2 / (1 - α)) * (β - ‖α • u‖) := by
        have hpos : 0 < 1 - α := sub_pos.2 hα1
        have : (1 - α) / 2 < β - ‖α • u‖ := by simp only [β]; linarith
        calc (1 : ℝ) = (2 / (1 - α)) * ((1 - α) / 2) := by field_simp
          _ < (2 / (1 - α)) * (β - ‖α • u‖) := mul_lt_mul_of_pos_left this (by positivity)
      simp [gExt, hχ1, Real.smoothTransition.deriv_of_one_lt h1lt]
    have hR : ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * hExt (α • (s : E))
          ∂(volume : Measure E).toSphere =
        ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * h (α • (s : E))
          ∂(volume : Measure E).toSphere := by
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      have hnorm : ‖α • (s : E)‖ ≤ α := by
        rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hα0.le]
      simp [hExt, χ, innerBump_eq_one hα1 hnorm]
    rw [← hL, ← hR]
    exact hdiv
  let a : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have ha0 : ∀ n : ℕ, 0 < a n := fun n ↦ by
    have hlt : ((n : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [show a n = 1 - ((n : ℝ) + 2)⁻¹ from rfl]
  have ha1 : ∀ n : ℕ, a n < 1 := fun n ↦ by
    have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith [show a n = 1 - ((n : ℝ) + 2)⁻¹ from rfl]
  have ha_tendsto : Tendsto a atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a] using tendsto_const_nhds.sub hinv
  have hL_lim : Tendsto
      (fun n : ℕ ↦ ∫ u in ball (0 : E) 1, ⟪a n • g (a n • u), v⟫_ℝ ∂(volume : Measure E))
      atTop (𝓝 (∫ u in ball (0 : E) 1, ⟪g u, v⟫_ℝ ∂(volume : Measure E))) := by
    have hgv_cont : ContinuousOn (fun u : E ↦ ⟪g u, v⟫_ℝ) (closedBall (0 : E) 1) :=
      hg_cont.inner continuousOn_const
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hgv_cont
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mg) (fun n ↦ ?_)
      (integrableOn_const (hs := measure_ball_lt_top.ne)) (fun n ↦ ?_) ?_
    · refine ((continuousOn_const.smul (hg_cont.comp (continuousOn_const.smul continuousOn_id)
        fun u hu ↦ ?_)).inner continuousOn_const).aestronglyMeasurable measurableSet_ball
      change a n • u ∈ closedBall (0 : E) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha0 n).le]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hu).le (ha0 n).le).trans
        (by linarith [ha1 n])
    · refine (ae_restrict_mem measurableSet_ball).mono fun u hu ↦ ?_
      have hmem : a n • u ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha0 n).le]
        exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hu).le (ha0 n).le).trans
          (by linarith [ha1 n])
      rw [real_inner_smul_left, norm_mul, Real.norm_of_nonneg (ha0 n).le]
      calc a n * ‖⟪g (a n • u), v⟫_ℝ‖ ≤ 1 * Mg :=
            mul_le_mul (ha1 n).le (hMg _ hmem) (norm_nonneg _) zero_le_one
        _ = Mg := one_mul Mg
    · refine (ae_restrict_mem measurableSet_ball).mono fun u hu ↦ ?_
      have hcont_at : ContinuousAt (fun t : ℝ ↦ ⟪t • g (t • u), v⟫_ℝ) 1 := by
        have h1 : ContinuousAt (fun t : ℝ ↦ g (t • u)) 1 := by
          have hg1 : ContinuousAt g ((1 : ℝ) • u) :=
            (hg_cont.mono ball_subset_closedBall).continuousAt
              (isOpen_ball.mem_nhds (by simpa using hu))
          have hsm : ContinuousAt (fun t : ℝ ↦ t • u) 1 :=
            continuousAt_id.smul (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ u) 1)
          exact ContinuousAt.comp (g := g) (f := fun t : ℝ ↦ t • u) hg1 hsm
        exact (continuousAt_id.smul h1).inner continuousAt_const
      simpa only [Function.comp_def, one_smul] using hcont_at.tendsto.comp ha_tendsto
  have hR_lim : Tendsto
      (fun n : ℕ ↦ ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * h (a n • (s : E))
        ∂(volume : Measure E).toSphere)
      atTop (𝓝 (∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * h (s : E)
        ∂(volume : Measure E).toSphere)) := by
    obtain ⟨Mh, hMh⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hh_cont
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖v‖ * Mh) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
    · have hcont_n : Continuous fun s : sphere (0 : E) 1 ↦ h (a n • (s : E)) :=
        hh_cont.comp_continuous (continuous_const.smul continuous_subtype_val) fun s ↦ by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere s, mul_one,
            Real.norm_of_nonneg (ha0 n).le]
          exact (ha1 n).le
      exact ((continuous_subtype_val.inner continuous_const).mul hcont_n).aestronglyMeasurable
    · have hmem : a n • (s : E) ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere s, mul_one,
          Real.norm_of_nonneg (ha0 n).le]
        exact (ha1 n).le
      rw [norm_mul]
      calc ‖⟪(s : E), v⟫_ℝ‖ * ‖h (a n • (s : E))‖
          ≤ (‖(s : E)‖ * ‖v‖) * Mh :=
            mul_le_mul (abs_real_inner_le_norm _ _) (hMh _ hmem) (norm_nonneg _) (by positivity)
        _ = ‖v‖ * Mh := by rw [norm_eq_of_mem_sphere s, one_mul]
    · have hcont_t : ContinuousOn (fun t : ℝ ↦ h (t • (s : E))) (Icc (0 : ℝ) 1) :=
        hh_cont.comp (continuousOn_id.smul continuousOn_const) fun t ht ↦ by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere s, mul_one,
            Real.norm_of_nonneg ht.1]
          exact ht.2
      have ha_mem : ∀ᶠ n in atTop, a n ∈ Icc (0 : ℝ) 1 :=
        Filter.Eventually.of_forall fun n ↦ ⟨(ha0 n).le, (ha1 n).le⟩
      have htend_h : Tendsto (fun n ↦ h (a n • (s : E))) atTop (𝓝 (h (s : E))) := by
        have h1 : Tendsto (fun n ↦ h (a n • (s : E))) atTop (𝓝 (h ((1 : ℝ) • (s : E)))) :=
          (hcont_t 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tendsto ha_mem)
        simpa using h1
      exact tendsto_const_nhds.mul htend_h
  exact tendsto_nhds_unique (hL_lim.congr' (Filter.Eventually.of_forall fun n ↦
    hstep (ha0 n) (ha1 n))) hR_lim

/-- **Localized Flaxman--Kalai--McMahan spherical Stokes identity** (`arxiv.tex:1261-1264`):
if `f : E → ℝ` and `g : E → E` are continuous on `Metric.closedBall x r` (`0 < r`) and `f` has
Fréchet derivative `innerSL ℝ (g y)` on `Metric.ball x r`, then the spherical one-point gradient
estimator has expectation equal to the ball-averaged gradient on `Metric.ball x r`. -/
theorem localized_spherical_stokes [Nontrivial E] {f : E → ℝ} {g : E → E} {x : E} {r : ℝ}
    (hr : 0 < r) (hf_cont : ContinuousOn f (closedBall x r))
    (hg_cont : ContinuousOn g (closedBall x r))
    (hf_deriv : ∀ y ∈ ball x r, HasFDerivAt f (innerSL ℝ (g y)) y) :
    ∫ s : sphere (0 : E) 1,
        (((Module.finrank ℝ E : ℝ) / r) * f (x + r • (s : E))) • (s : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ u, g (x + r • u) ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 Module.finrank_pos
  refine ext_inner_right ℝ fun v ↦ ?_
  have hs_mem : ∀ s : sphere (0 : E) 1, x + r • (s : E) ∈ closedBall x r := fun s ↦ by
    rw [mem_closedBall, dist_self_add_left, norm_smul, norm_eq_of_mem_sphere s, mul_one,
      Real.norm_of_nonneg hr.le]
  have hf_sphere_cont : Continuous fun s : sphere (0 : E) 1 ↦ f (x + r • (s : E)) :=
    hf_cont.comp_continuous (continuous_const.add (continuous_const.smul continuous_subtype_val))
      hs_mem
  let oracle : sphere (0 : E) 1 → E :=
    fun s ↦ (((d : ℝ) / r) * f (x + r • (s : E))) • (s : E)
  have hint_o : Integrable oracle (TauCeti.Probability.uniformSphereMeasure E) :=
    ((continuous_const.mul hf_sphere_cont).smul continuous_subtype_val)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLHS_inner :
      ⟪∫ s : sphere (0 : E) 1, oracle s ∂TauCeti.Probability.uniformSphereMeasure E, v⟫_ℝ =
        ((d : ℝ) / r) * ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * f (x + r • (s : E))
          ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [real_inner_comm, ← integral_inner hint_o]
    have hpt : (fun s : sphere (0 : E) 1 ↦ ⟪v, oracle s⟫_ℝ) =
        fun s : sphere (0 : E) 1 ↦ ((d : ℝ) / r) * (⟪(s : E), v⟫_ℝ * f (x + r • (s : E))) := by
      ext s
      simp only [oracle, real_inner_smul_right, real_inner_comm v]
      ring
    rw [hpt, integral_const_mul]
  have htoSphere : ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * f (x + r • (s : E))
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ((volume : Measure E).toSphere.real univ)⁻¹ *
        ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * f (x + r • (s : E))
          ∂(volume : Measure E).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, measureReal_def]
  have hu_mem_cb : ∀ u ∈ closedBall (0 : E) 1, x + r • u ∈ closedBall x r := fun u hu ↦ by
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu
  have hu_mem_b : ∀ u ∈ ball (0 : E) 1, x + r • u ∈ ball x r := fun u hu ↦ by
    rw [mem_ball_zero_iff] at hu
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hu
  have hstokes : ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫_ℝ * f (x + r • (s : E))
        ∂(volume : Measure E).toSphere =
      r * ∫ u in ball (0 : E) 1, ⟪g (x + r • u), v⟫_ℝ ∂(volume : Measure E) := by
    have hh_c : ContinuousOn (fun u : E ↦ f (x + r • u)) (closedBall (0 : E) 1) :=
      hf_cont.comp (continuousOn_const.add (continuousOn_const.smul continuousOn_id)) hu_mem_cb
    have hg_c : ContinuousOn (fun u : E ↦ r • g (x + r • u)) (closedBall (0 : E) 1) :=
      continuousOn_const.smul
        (hg_cont.comp (continuousOn_const.add (continuousOn_const.smul continuousOn_id)) hu_mem_cb)
    have hh_d : ∀ u ∈ ball (0 : E) 1, HasFDerivAt (fun w : E ↦ f (x + r • w))
        (innerSL ℝ (r • g (x + r • u))) u := fun u hu ↦ by
      have haff : HasFDerivAt (fun w : E ↦ x + r • w) (r • ContinuousLinearMap.id ℝ E) u :=
        ((hasFDerivAt_id u).const_smul r).const_add x
      refine ((hf_deriv (x + r • u) (hu_mem_b u hu)).comp u haff).congr_fderiv ?_
      ext w; simp
    rw [← integral_ball_inner_grad_eq_toSphere_local hh_c hg_c hh_d v]
    have hpull : (fun u : E ↦ ⟪r • g (x + r • u), v⟫_ℝ) = fun u ↦ r * ⟪g (x + r • u), v⟫_ℝ :=
      funext fun u ↦ real_inner_smul_left _ _ _
    rw [hpull, integral_const_mul]
  have hvol_rel : (volume : Measure E).toSphere.real univ =
      (d : ℝ) * (volume : Measure E).real (ball (0 : E) 1) :=
    Measure.toSphere_real_apply_univ (volume : Measure E)
  have hg_cb : ContinuousOn (fun u : E ↦ g (x + r • u)) (closedBall (0 : E) 1) :=
    hg_cont.comp (continuousOn_const.add (continuousOn_const.smul continuousOn_id)) hu_mem_cb
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hg_cb
  have hg_int : Integrable (fun u : E ↦ g (x + r • u))
      (TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
    have hae := TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1
    have haesm : AEStronglyMeasurable (fun u : E ↦ g (x + r • u))
        (TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
      have hrest : AEStronglyMeasurable (fun u : E ↦ g (x + r • u))
          ((TauCeti.Probability.uniformBallMeasure (0 : E) 1).restrict (closedBall (0 : E) 1)) :=
        hg_cb.aestronglyMeasurable measurableSet_closedBall
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at hrest
    exact Integrable.of_bound haesm Mg (hae.mono fun u hu ↦ hMg u hu)
  have hball : ∫ u in ball (0 : E) 1, ⟪g (x + r • u), v⟫_ℝ ∂(volume : Measure E) =
      (volume : Measure E).real (ball (0 : E) 1) *
        ⟪∫ u, g (x + r • u) ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1, v⟫_ℝ := by
    have hcond :
        ∫ u : E, ⟪g (x + r • u), v⟫_ℝ ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 =
          ((volume : Measure E).real (ball (0 : E) 1))⁻¹ *
            ∫ u in ball (0 : E) 1, ⟪g (x + r • u), v⟫_ℝ ∂(volume : Measure E) := by
      rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond,
        integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
    have hcomm :
        ⟪∫ u, g (x + r • u) ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1, v⟫_ℝ =
          ∫ u : E, ⟪g (x + r • u), v⟫_ℝ ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by
      rw [real_inner_comm, ← integral_inner hg_int]
      exact integral_congr_ae (ae_of_all _ fun u ↦ real_inner_comm _ _)
    rw [hcomm, hcond]
    have hvol_pos : (volume : Measure E).real (ball (0 : E) 1) ≠ 0 :=
      (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne).ne'
    field_simp
  rw [hLHS_inner, htoSphere, hstokes, hvol_rel, hball]
  have hvol_ne : (volume : Measure E).real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne).ne'
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp

/-- Pushforward form of `localized_spherical_stokes` over `sphereMeasure E r`. -/
theorem integral_sphereMeasure_eq_uniformBallMeasure [Nontrivial E] {f : E → ℝ} {g : E → E}
    {x : E} {r : ℝ} (hr : 0 < r) (hf_cont : ContinuousOn f (closedBall x r))
    (hg_cont : ContinuousOn g (closedBall x r))
    (hf_deriv : ∀ y ∈ ball x r, HasFDerivAt f (innerSL ℝ (g y)) y) :
    ∫ u, (((Module.finrank ℝ E : ℝ) / r ^ 2) * f (x + u)) • u ∂sphereMeasure E r =
      ∫ u, g (x + r • u) ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by
  have hm : AEMeasurable (fun s : sphere (0 : E) 1 ↦ r • (s : E))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (continuous_const.smul continuous_subtype_val).measurable.aemeasurable
  have haesm : AEStronglyMeasurable
      (fun u : E ↦ (((Module.finrank ℝ E : ℝ) / r ^ 2) * f (x + u)) • u)
      (sphereMeasure E r) := by
    have hae : ∀ᵐ u ∂sphereMeasure E r, u ∈ closedBall (0 : E) r :=
      (ae_norm_eq_of_sphereMeasure hr.le).mono fun u hu ↦ by rw [mem_closedBall_zero_iff, hu]
    have hcont_cb : ContinuousOn
        (fun u : E ↦ (((Module.finrank ℝ E : ℝ) / r ^ 2) * f (x + u)) • u)
        (closedBall (0 : E) r) :=
      (continuousOn_const.mul (hf_cont.comp (continuousOn_const.add continuousOn_id)
        fun u hu ↦ by
          change x + u ∈ closedBall x r
          rw [mem_closedBall, dist_self_add_left]
          exact mem_closedBall_zero_iff.1 hu)).smul continuousOn_id
    have hrest := hcont_cb.aestronglyMeasurable (μ := sphereMeasure E r) measurableSet_closedBall
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hrest
  rw [sphereMeasure_def] at haesm
  rw [sphereMeasure_def, integral_map hm haesm, ← localized_spherical_stokes hr hf_cont hg_cont
    hf_deriv]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  change (((Module.finrank ℝ E : ℝ) / r ^ 2) * f (x + r • (s : E))) • (r • (s : E)) =
    (((Module.finrank ℝ E : ℝ) / r) * f (x + r • (s : E))) • (s : E)
  rw [smul_smul]
  congr 1
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp

/-- **Localized spherical Stokes smoothing-bias bound `e₁ ≤ h * r`** (`\label{eq:e_1}`,
`arxiv.tex:1273`). -/
theorem localized_spherical_stokes_bias_le [Nontrivial E] {f : E → ℝ} {g : E → E} {x : E}
    {r h : ℝ} (hr : 0 < r) (hf_cont : ContinuousOn f (closedBall x r))
    (hg_cont : ContinuousOn g (closedBall x r))
    (hf_deriv : ∀ y ∈ ball x r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hlip : ∀ y ∈ closedBall x r, ‖g y - g x‖ ≤ h * ‖y - x‖) :
    ‖(∫ s : sphere (0 : E) 1,
        (((Module.finrank ℝ E : ℝ) / r) * f (x + r • (s : E))) • (s : E)
        ∂TauCeti.Probability.uniformSphereMeasure E) - g x‖ ≤ h * r := by
  rw [localized_spherical_stokes hr hf_cont hg_cont hf_deriv]
  set μB := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  have : IsProbabilityMeasure μB :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hh_nn : 0 ≤ h := by
    have hye : x + r • e ∈ closedBall x r := by
      rw [mem_closedBall, dist_self_add_left, norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]
    have hb := (norm_nonneg _).trans (hlip (x + r • e) hye)
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg hr.le] at hb
    exact nonneg_of_mul_nonneg_left hb hr
  have hu_mem : ∀ u ∈ closedBall (0 : E) 1, x + r • u ∈ closedBall x r := fun u hu ↦ by
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu
  have hg_cb : ContinuousOn (fun u : E ↦ g (x + r • u)) (closedBall (0 : E) 1) :=
    hg_cont.comp (continuousOn_const.add (continuousOn_const.smul continuousOn_id)) hu_mem
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hg_cb
  have hae := TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1
  have hg_int : Integrable (fun u : E ↦ g (x + r • u)) μB := by
    have haesm : AEStronglyMeasurable (fun u : E ↦ g (x + r • u)) μB := by
      have hrest : AEStronglyMeasurable (fun u : E ↦ g (x + r • u))
          (μB.restrict (closedBall (0 : E) 1)) :=
        hg_cb.aestronglyMeasurable measurableSet_closedBall
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at hrest
    exact Integrable.of_bound haesm Mg (hae.mono fun u hu ↦ hMg u hu)
  have hconst : g x = ∫ _ : E, g x ∂μB := by
    rw [integral_const, probReal_univ, one_smul]
  calc ‖(∫ u, g (x + r • u) ∂μB) - g x‖
      = ‖(∫ u, g (x + r • u) ∂μB) - ∫ _ : E, g x ∂μB‖ := by rw [← hconst]
    _ = ‖∫ u, (g (x + r • u) - g x) ∂μB‖ := by rw [← integral_sub hg_int (integrable_const _)]
    _ ≤ ∫ u, ‖g (x + r • u) - g x‖ ∂μB := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, (h * r) ∂μB := by
        refine integral_mono_ae (hg_int.sub (integrable_const _)).norm (integrable_const _)
          (hae.mono fun u hu ↦ ?_)
        have h1 := hlip (x + r • u) (hu_mem u hu)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at h1
        rw [mem_closedBall_zero_iff] at hu
        calc ‖g (x + r • u) - g x‖ ≤ h * (r * ‖u‖) := h1
          _ ≤ h * (r * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu hr.le) hh_nn
          _ = h * r := by rw [mul_one]
    _ = h * r := by rw [integral_const, probReal_univ, one_smul]

end LocalizedStokes

end Papers.arxiv_2303_08431

end
end
