module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, "Escaping
limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems",
arXiv:2302.09831, https://arxiv.org/abs/2302.09831. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/


public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2302_09831.ToyExamples.GlobalForsakenFlow

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Limit Cycles of the GlobalForsaken Polynomial System

Formalization of the limit-cycle existence results for the `GlobalForsaken` saddle gradient
operator `globalForsakenOp` on `EuclideanSpace ℝ (Fin 2)` from `arXiv:2302.09831`.

Because `globalForsakenThetaDot` satisfies $\dot{\theta}(r, \theta) \ge 1 / 21 > 0$ on
$r \in [0, 2]$, the Poincaré fixed points `rAtt` and `rRep` from `GlobalForsakenFlow`
reparameterize by time to an attracting limit cycle in $\sqrt{3/2} < \|z\| < 2$ and a
repelling limit cycle in $1 / \sqrt{2} < \|z\| < \sqrt{3/2}$.

## Main declarations

- **Time reparameterization and Cartesian trajectories**: `timeOfAngle`, `angleOfTime`,
  `cartesianOrbit`, `hasDerivAt_cartesianOrbit`, `isLeast_period_cartesianOrbit`.
- **Limit cycles and GlobalForsaken theorem**: `IsPeriodicOrbit`, `IsAttractingLimitCycle`,
  `IsRepellingLimitCycle`, `cartesianOrbit_rAtt_isAttractingLimitCycle`,
  `cartesianOrbit_rRep_isRepellingLimitCycle`, `cartesianOrbit_attracted_to_rAtt`,
  `cartesianOrbit_repelled_from_rRep`, `exists_attracting_limit_cycle_globalForsaken`,
  `exists_repelling_limit_cycle_globalForsaken`, `prop_globalForsaken_limit_cycles`.

## Source correspondence

- `\label{app:GlobalForsaken}` (`TeX/ICLRText/Supp/SuppToyExamples.tex`, lines 158–192) and
  `\label{ex:globalforsaken}` part 1 (`TeX/ICLRText/Sections/Experiments.tex`, line 53):
  `IsPeriodicOrbit`, `IsAttractingLimitCycle`, `IsRepellingLimitCycle`,
  `exists_attracting_limit_cycle_globalForsaken`, `exists_repelling_limit_cycle_globalForsaken`,
  `prop_globalForsaken_limit_cycles`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_09831

private lemma globalForsakenThetaDot_eq (r θ : ℝ) :
    globalForsakenThetaDot r θ = 1 + r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3) := rfl

private lemma inv_sqrt_two_pos : 0 < 1 / Real.sqrt 2 := by positivity

private lemma inv_sqrt_two_lt_sqrt_three_halves : 1 / Real.sqrt 2 < Real.sqrt (3 / 2) := by
  have h1 : (1 / Real.sqrt 2) ^ 2 < Real.sqrt (3 / 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h1

private lemma sqrt_three_halves_lt_two : Real.sqrt (3 / 2) < 2 :=
  (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)

private lemma inv_sqrt_two_le_two : 1 / Real.sqrt 2 ≤ 2 :=
  (inv_sqrt_two_lt_sqrt_three_halves.trans sqrt_three_halves_lt_two).le

private lemma globalForsakenThetaDot_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (θ : ℝ) :
    globalForsakenThetaDot r θ ≤ 2 := by
  have hu4 : r ^ 2 ≤ 4 := by nlinarith
  have hhi : r ^ 2 * (r ^ 2 / 7 - 1 / 3) ≤ 20 / 21 := by
    have : 20 / 21 - r ^ 2 * (r ^ 2 / 7 - 1 / 3) = (1 / 21) * (4 - r ^ 2) * (3 * r ^ 2 + 5) := by
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hu4) (by positivity : 0 ≤ 3 * r ^ 2 + 5)]
  have hlo : -(20 / 21 : ℝ) ≤ r ^ 2 * (r ^ 2 / 7 - 1 / 3) := by
    have : r ^ 2 * (r ^ 2 / 7 - 1 / 3) + 20 / 21 = (1 / 7) * (r ^ 2 - 7 / 6) ^ 2 + 191 / 252 := by
      ring
    nlinarith [sq_nonneg (r ^ 2 - 7 / 6)]
  have habs : |r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3)| ≤ 20 / 21 := by
    rw [show r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3) =
      Real.sin (4 * θ) * (r ^ 2 * (r ^ 2 / 7 - 1 / 3)) by ring, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (abs_le.mpr ⟨hlo, hhi⟩) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  rw [globalForsakenThetaDot_eq]; linarith [(abs_le.mp habs).2]


/-! ### Time Reparameterization and Cartesian ODE Trajectories -/

/-- Elapsed time along the polar trajectory starting at `(r₀, 0)` from angle `0` to angle `θ`. -/
noncomputable def timeOfAngle (r₀ θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, (globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s)⁻¹

theorem timeOfAngle_def (r₀ θ : ℝ) :
    timeOfAngle r₀ θ =
      ∫ s in (0 : ℝ)..θ, (globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s)⁻¹ := rfl

/-- Angle `θ` corresponding to time `t` along the trajectory starting at `(r₀, 0)`. -/
noncomputable def angleOfTime (r₀ t : ℝ) : ℝ := Function.invFun (timeOfAngle r₀) t

theorem angleOfTime_def (r₀ t : ℝ) : angleOfTime r₀ t = Function.invFun (timeOfAngle r₀) t := rfl

/-- Cartesian curve $t \mapsto r(\theta(t)) (\cos \theta(t), \sin \theta(t))$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cartesianOrbit (r₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[gfPolarSol r₀ (angleOfTime r₀ t) * Real.cos (angleOfTime r₀ t),
    gfPolarSol r₀ (angleOfTime r₀ t) * Real.sin (angleOfTime r₀ t)]

theorem cartesianOrbit_def (r₀ t : ℝ) :
    cartesianOrbit r₀ t =
      !₂[gfPolarSol r₀ (angleOfTime r₀ t) * Real.cos (angleOfTime r₀ t),
        gfPolarSol r₀ (angleOfTime r₀ t) * Real.sin (angleOfTime r₀ t)] := rfl

private lemma continuous_inv_thetaDot (r₀ : ℝ) :
    Continuous (fun s ↦ (globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s)⁻¹) := by
  have hcl : Continuous (fun s ↦ clampR (gfPolarSol r₀ s)) := by
    have hsol : Continuous (gfPolarSol r₀) :=
      continuous_gfPolarSol.comp (continuous_const.prodMk continuous_id)
    simpa [clampR_def] using continuous_const.max (continuous_const.min hsol)
  have hth : Continuous (fun s ↦ globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s) := by
    simp_rw [globalForsakenThetaDot_eq]; fun_prop
  refine hth.inv₀ fun s ↦ ?_
  linarith [globalForsakenThetaDot_ge
    (inv_sqrt_two_pos.le.trans (inv_sqrt_two_le_clampR (gfPolarSol r₀ s)))
    (clampR_le_two (gfPolarSol r₀ s)) s]

private lemma inv_thetaDot_bounds (r₀ s : ℝ) :
    1 / 2 ≤ (globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s)⁻¹ ∧
      (globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s)⁻¹ ≤ 21 := by
  have hr0 := inv_sqrt_two_pos.le.trans (inv_sqrt_two_le_clampR (gfPolarSol r₀ s))
  have hr2 := clampR_le_two (gfPolarSol r₀ s)
  have hlo := globalForsakenThetaDot_ge hr0 hr2 s
  have hhi := globalForsakenThetaDot_le_two hr0 hr2 s
  have hpos : 0 < globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s := by linarith
  exact ⟨by rw [one_div]; exact inv_anti₀ hpos hhi,
    (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)⟩

@[simp] theorem timeOfAngle_zero (r₀ : ℝ) : timeOfAngle r₀ 0 = 0 := by simp [timeOfAngle_def]

/-- `timeOfAngle r₀` has derivative `(globalForsakenThetaDot (clampR (gfPolarSol r₀ θ)) θ)⁻¹`. -/
theorem hasDerivAt_timeOfAngle (r₀ θ : ℝ) :
    HasDerivAt (timeOfAngle r₀)
      (globalForsakenThetaDot (clampR (gfPolarSol r₀ θ)) θ)⁻¹ θ :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_inv_thetaDot r₀).intervalIntegrable _ _)
    ((continuous_inv_thetaDot r₀).stronglyMeasurableAtFilter _ _)
    (continuous_inv_thetaDot r₀).continuousAt

/-- Two-sided linear growth bounds for increments of `timeOfAngle r₀`. -/
theorem timeOfAngle_sub_bounds (r₀ : ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    (1 / 2) * (θ₂ - θ₁) ≤ timeOfAngle r₀ θ₂ - timeOfAngle r₀ θ₁ ∧
      timeOfAngle r₀ θ₂ - timeOfAngle r₀ θ₁ ≤ 21 * (θ₂ - θ₁) := by
  let f : ℝ → ℝ := fun s ↦ (globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s)⁻¹
  have hf_int : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b ↦ (continuous_inv_thetaDot r₀).intervalIntegrable a b
  have hsub : timeOfAngle r₀ θ₂ - timeOfAngle r₀ θ₁ = ∫ s in θ₁..θ₂, f s := by
    rw [timeOfAngle_def, timeOfAngle_def, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 θ₁) (hf_int θ₁ θ₂)).symm
  rw [hsub]
  have hlo := intervalIntegral.integral_mono_on hθ (intervalIntegrable_const) (hf_int θ₁ θ₂)
    fun s _ ↦ (inv_thetaDot_bounds r₀ s).1
  have hhi := intervalIntegral.integral_mono_on hθ (hf_int θ₁ θ₂) (intervalIntegrable_const)
    fun s _ ↦ (inv_thetaDot_bounds r₀ s).2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- `timeOfAngle r₀` is strictly monotone on `ℝ`. -/
theorem strictMono_timeOfAngle (r₀ : ℝ) : StrictMono (timeOfAngle r₀) := fun _ _ hθ ↦ by
  linarith [(timeOfAngle_sub_bounds r₀ hθ.le).1]

/-- `timeOfAngle r₀` is surjective onto `ℝ`. -/
theorem surjective_timeOfAngle (r₀ : ℝ) : Function.Surjective (timeOfAngle r₀) := fun t ↦ by
  let R : ℝ := 2 * (|t| + 1)
  have hR0 : 0 ≤ R := by positivity
  have hcont : Continuous (timeOfAngle r₀) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_timeOfAngle r₀ θ).continuousAt
  have hlo : timeOfAngle r₀ (-R) ≤ t := by
    have h1 := (timeOfAngle_sub_bounds r₀ (neg_nonpos.mpr hR0)).1
    rw [timeOfAngle_zero] at h1; linarith [neg_le_abs t]
  have hhi : t ≤ timeOfAngle r₀ R := by
    have h1 := (timeOfAngle_sub_bounds r₀ hR0).1
    rw [timeOfAngle_zero] at h1; linarith [le_abs_self t]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (neg_le_self hR0) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨θ, hθ⟩

@[simp] theorem timeOfAngle_angleOfTime (r₀ t : ℝ) : timeOfAngle r₀ (angleOfTime r₀ t) = t :=
  Function.invFun_eq (surjective_timeOfAngle r₀ t)

@[simp] theorem angleOfTime_timeOfAngle (r₀ θ : ℝ) : angleOfTime r₀ (timeOfAngle r₀ θ) = θ :=
  Function.leftInverse_invFun (strictMono_timeOfAngle r₀).injective θ

@[simp] theorem angleOfTime_zero (r₀ : ℝ) : angleOfTime r₀ 0 = 0 := by
  simpa using angleOfTime_timeOfAngle r₀ 0

/-- `angleOfTime r₀` is strictly monotone on `ℝ`. -/
theorem strictMono_angleOfTime (r₀ : ℝ) : StrictMono (angleOfTime r₀) := fun t₁ t₂ ht ↦ by
  by_contra hle; rw [not_lt] at hle
  have h := (strictMono_timeOfAngle r₀).monotone hle
  rw [timeOfAngle_angleOfTime, timeOfAngle_angleOfTime] at h; linarith

/-- `angleOfTime r₀` is $2$-Lipschitz, hence continuous. -/
theorem abs_angleOfTime_sub_le (r₀ t₁ t₂ : ℝ) :
    |angleOfTime r₀ t₁ - angleOfTime r₀ t₂| ≤ 2 * |t₁ - t₂| := by
  rcases le_total t₁ t₂ with ht | ht
  · have hθ := (strictMono_angleOfTime r₀).monotone ht
    have hbd := (timeOfAngle_sub_bounds r₀ hθ).1
    rw [timeOfAngle_angleOfTime, timeOfAngle_angleOfTime] at hbd
    rw [abs_of_nonpos (sub_nonpos.mpr hθ), abs_of_nonpos (sub_nonpos.mpr ht)]; linarith
  · have hθ := (strictMono_angleOfTime r₀).monotone ht
    have hbd := (timeOfAngle_sub_bounds r₀ hθ).1
    rw [timeOfAngle_angleOfTime, timeOfAngle_angleOfTime] at hbd
    rw [abs_of_nonneg (sub_nonneg.mpr hθ), abs_of_nonneg (sub_nonneg.mpr ht)]; linarith

/-- Continuity of `angleOfTime r₀`. -/
theorem continuous_angleOfTime (r₀ : ℝ) : Continuous (angleOfTime r₀) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun t₁ t₂ ↦ by
    simpa [Real.dist_eq] using abs_angleOfTime_sub_le r₀ t₁ t₂).continuous

/-- `angleOfTime r₀ t → +∞` as `t → +∞`. -/
theorem tendsto_angleOfTime_atTop (r₀ : ℝ) : Tendsto (angleOfTime r₀) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max 0 (21 * B), fun t ht ↦ ?_⟩
  have hθ0 : 0 ≤ angleOfTime r₀ t := by
    simpa using (strictMono_angleOfTime r₀).monotone ((le_max_left _ _).trans ht)
  have hbd := (timeOfAngle_sub_bounds r₀ hθ0).2
  rw [timeOfAngle_zero, timeOfAngle_angleOfTime] at hbd
  linarith [(le_max_right (0 : ℝ) (21 * B)).trans ht]

/-- `angleOfTime r₀ t → -∞` as `t → -∞`. -/
theorem tendsto_angleOfTime_atBot (r₀ : ℝ) : Tendsto (angleOfTime r₀) atBot atBot := by
  refine tendsto_atBot_atBot.mpr fun B ↦ ⟨min 0 (21 * B), fun t ht ↦ ?_⟩
  have hθ0 : angleOfTime r₀ t ≤ 0 := by
    simpa using (strictMono_angleOfTime r₀).monotone (ht.trans (min_le_left _ _))
  have hbd := (timeOfAngle_sub_bounds r₀ hθ0).2
  rw [timeOfAngle_zero, timeOfAngle_angleOfTime] at hbd
  linarith [ht.trans (min_le_right (0 : ℝ) (21 * B))]

/-- Derivative of `angleOfTime r₀` at time `t`. -/
theorem hasDerivAt_angleOfTime (r₀ t : ℝ) :
    HasDerivAt (angleOfTime r₀)
      (globalForsakenThetaDot (clampR (gfPolarSol r₀ (angleOfTime r₀ t)))
        (angleOfTime r₀ t)) t := by
  have hne : (globalForsakenThetaDot (clampR (gfPolarSol r₀ (angleOfTime r₀ t)))
      (angleOfTime r₀ t))⁻¹ ≠ 0 := by linarith [(inv_thetaDot_bounds r₀ (angleOfTime r₀ t)).1]
  simpa only [inv_inv] using (hasDerivAt_timeOfAngle r₀ (angleOfTime r₀ t)).of_local_left_inverse
    (continuous_angleOfTime r₀).continuousAt hne
    (Filter.Eventually.of_forall fun y ↦ timeOfAngle_angleOfTime r₀ y)

@[simp] theorem cartesianOrbit_zero (r₀ : ℝ) : cartesianOrbit r₀ 0 = !₂[r₀, 0] := by
  simp [cartesianOrbit_def]

/-- Norm formula `‖cartesianOrbit r₀ t‖ = gfPolarSol r₀ (angleOfTime r₀ t)` when
`0 ≤ gfPolarSol r₀ (angleOfTime r₀ t)`. -/
theorem norm_cartesianOrbit {r₀ t : ℝ} (hr : 0 ≤ gfPolarSol r₀ (angleOfTime r₀ t)) :
    ‖cartesianOrbit r₀ t‖ = gfPolarSol r₀ (angleOfTime r₀ t) := by
  have hsq : ‖cartesianOrbit r₀ t‖ ^ 2 = (gfPolarSol r₀ (angleOfTime r₀ t)) ^ 2 := by
    rw [cartesianOrbit_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (gfPolarSol r₀ (angleOfTime r₀ t) * Real.cos (angleOfTime r₀ t)) ^ 2 +
          (gfPolarSol r₀ (angleOfTime r₀ t) * Real.sin (angleOfTime r₀ t)) ^ 2
        = gfPolarSol r₀ (angleOfTime r₀ t) ^ 2 *
            (Real.cos (angleOfTime r₀ t) ^ 2 + Real.sin (angleOfTime r₀ t) ^ 2) := by ring
      _ = gfPolarSol r₀ (angleOfTime r₀ t) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr]

private lemma norm_vec2_fst {r : ℝ} (hr : 0 ≤ r) :
    ‖(!₂[r, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq hr]

private lemma neg_globalForsakenOp_polar_coords {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    -globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 0 =
        globalForsakenRDot r θ * Real.cos θ - r * globalForsakenThetaDot r θ * Real.sin θ ∧
      -globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 1 =
        globalForsakenRDot r θ * Real.sin θ + r * globalForsakenThetaDot r θ * Real.cos θ := by
  have hrad := globalForsakenOp_polar_radial r θ; have hang := globalForsakenOp_polar_angular r θ
  set Fx := -globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 0
  set Fy := -globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 1
  have hx : r * Fx = r * (globalForsakenRDot r θ * Real.cos θ -
      r * globalForsakenThetaDot r θ * Real.sin θ) := by
    rw [show r * Fx = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (r * Fx) by
      rw [Real.cos_sq_add_sin_sq, one_mul]]
    linear_combination Real.cos θ * hrad - Real.sin θ * hang
  have hy : r * Fy = r * (globalForsakenRDot r θ * Real.sin θ +
      r * globalForsakenThetaDot r θ * Real.cos θ) := by
    rw [show r * Fy = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (r * Fy) by
      rw [Real.cos_sq_add_sin_sq, one_mul]]
    linear_combination Real.sin θ * hrad + Real.cos θ * hang
  exact ⟨mul_left_cancel₀ hr hx, mul_left_cancel₀ hr hy⟩

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ !₂[f s, g s]) !₂[f', g'] t := by
  have heq : (fun s ↦ !₂[f s, g s]) =
      fun s ↦ f s • !₂[(1 : ℝ), 0] + g s • !₂[(0 : ℝ), 1] := by
    funext s; ext i; fin_cases i <;> simp
  rw [heq]; convert (hf.smul_const !₂[(1 : ℝ), 0]).add (hg.smul_const !₂[(0 : ℝ), 1]) using 1
  ext i; fin_cases i <;> simp

/-- `cartesianOrbit r₀` solves `z' = -globalForsakenOp z` wherever
`gfPolarSol r₀ (angleOfTime r₀ t) ∈ [1 / √2, 2]`. -/
theorem hasDerivAt_cartesianOrbit {r₀ t : ℝ}
    (hband : gfPolarSol r₀ (angleOfTime r₀ t) ∈ Set.Icc (1 / Real.sqrt 2) 2) :
    HasDerivAt (cartesianOrbit r₀) (-globalForsakenOp (cartesianOrbit r₀ t)) t := by
  set θ := angleOfTime r₀ t; set r := gfPolarSol r₀ θ
  have hclamp : clampR r = r := clampR_eq_self hband.1 hband.2
  have hrpos : 0 < r := inv_sqrt_two_pos.trans_le hband.1
  have hθ_drv : HasDerivAt (angleOfTime r₀) (globalForsakenThetaDot r θ) t := by
    simpa [θ, r, hclamp] using hasDerivAt_angleOfTime r₀ t
  have hr_drv : HasDerivAt (fun s ↦ gfPolarSol r₀ (angleOfTime r₀ s))
      (globalForsakenRDot r θ) t := by
    have hcomp := (hasDerivAt_gfPolarSol r₀ θ).comp t hθ_drv
    have hth_ne : globalForsakenThetaDot r θ ≠ 0 := by
      linarith [globalForsakenThetaDot_ge hrpos.le hband.2 θ]
    refine hcomp.congr_deriv ?_; rw [hclamp, gfPolarSlope_def, div_mul_cancel₀ _ hth_ne]
  have hx_drv : HasDerivAt
      (fun s ↦ gfPolarSol r₀ (angleOfTime r₀ s) * Real.cos (angleOfTime r₀ s))
      (globalForsakenRDot r θ * Real.cos θ - r * globalForsakenThetaDot r θ * Real.sin θ) t := by
    convert hr_drv.mul (hθ_drv.cos) using 1; ring
  have hy_drv : HasDerivAt
      (fun s ↦ gfPolarSol r₀ (angleOfTime r₀ s) * Real.sin (angleOfTime r₀ s))
      (globalForsakenRDot r θ * Real.sin θ + r * globalForsakenThetaDot r θ * Real.cos θ) t := by
    convert hr_drv.mul (hθ_drv.sin) using 1; ring
  obtain ⟨h0, h1⟩ := neg_globalForsakenOp_polar_coords hrpos.ne' θ
  refine (hasDerivAt_vec2 hx_drv hy_drv).congr_deriv ?_
  ext i; fin_cases i <;> [simpa [cartesianOrbit_def, r, θ] using h0.symm;
    simpa [cartesianOrbit_def, r, θ] using h1.symm]

/-- Periodicity of `timeOfAngle r₀` when `gfPolarReturn r₀ = r₀`. -/
theorem timeOfAngle_add_two_pi {r₀ : ℝ} (hfix : gfPolarReturn r₀ = r₀) (θ : ℝ) :
    timeOfAngle r₀ (θ + 2 * Real.pi) = timeOfAngle r₀ θ + timeOfAngle r₀ (2 * Real.pi) := by
  let f : ℝ → ℝ := fun s ↦ (globalForsakenThetaDot (clampR (gfPolarSol r₀ s)) s)⁻¹
  have hf_per : ∀ s, f (s + 2 * Real.pi) = f s := fun s ↦ by
    have hsol : gfPolarSol r₀ (s + 2 * Real.pi) = gfPolarSol r₀ s := by
      rw [gfPolarSol_add_two_pi, hfix]
    have h4 : 4 * (s + 2 * Real.pi) = 4 * s + ((4 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    simp only [f, globalForsakenThetaDot_eq, hsol, h4, Real.sin_add_int_mul_two_pi]
  have hf_int : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b ↦ (continuous_inv_thetaDot r₀).intervalIntegrable a b
  have hshift : ∫ s in (2 * Real.pi)..(θ + 2 * Real.pi), f s = ∫ s in (0 : ℝ)..θ, f s := by
    have h1 := (intervalIntegral.integral_comp_add_right f (2 * Real.pi) (a := 0) (b := θ)).symm
    rw [zero_add] at h1; rw [h1]; exact intervalIntegral.integral_congr fun s _ ↦ hf_per s
  rw [timeOfAngle_def, timeOfAngle_def, timeOfAngle_def]
  calc ∫ s in (0 : ℝ)..(θ + 2 * Real.pi), f s
      = (∫ s in (0 : ℝ)..(2 * Real.pi), f s) + ∫ s in (2 * Real.pi)..(θ + 2 * Real.pi), f s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf_int 0 (2 * Real.pi)) (hf_int (2 * Real.pi) (θ + 2 * Real.pi))).symm
    _ = (∫ s in (0 : ℝ)..θ, f s) + ∫ s in (0 : ℝ)..(2 * Real.pi), f s := by rw [hshift, add_comm]

/-- `cartesianOrbit r₀` is periodic with period `timeOfAngle r₀ (2 * π)` when
`gfPolarReturn r₀ = r₀`. -/
theorem cartesianOrbit_periodic {r₀ : ℝ} (hfix : gfPolarReturn r₀ = r₀) (t : ℝ) :
    cartesianOrbit r₀ (t + timeOfAngle r₀ (2 * Real.pi)) = cartesianOrbit r₀ t := by
  have hang : angleOfTime r₀ (t + timeOfAngle r₀ (2 * Real.pi)) =
      angleOfTime r₀ t + 2 * Real.pi := by
    have h := timeOfAngle_add_two_pi hfix (angleOfTime r₀ t)
    rw [timeOfAngle_angleOfTime] at h
    exact (congrArg (angleOfTime r₀) h.symm).trans (angleOfTime_timeOfAngle r₀ _)
  have hsol : ∀ θ, gfPolarSol r₀ (θ + 2 * Real.pi) = gfPolarSol r₀ θ := fun θ ↦ by
    rw [gfPolarSol_add_two_pi, hfix]
  simp only [cartesianOrbit_def, hang, hsol, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma cartesianOrbit_eq_vec2_zero {r₁ r₀ t : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : 0 < gfPolarSol r₁ (angleOfTime r₁ t)) (h : cartesianOrbit r₁ t = !₂[r₀, 0]) :
    gfPolarSol r₁ (angleOfTime r₁ t) = r₀ ∧
      ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = angleOfTime r₁ t := by
  have hn : ‖cartesianOrbit r₁ t‖ = ‖(!₂[r₀, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ :=
    congrArg norm h
  rw [norm_cartesianOrbit hr₁.le, norm_vec2_fst hr₀.le] at hn
  have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [cartesianOrbit_def, Matrix.cons_val_zero, hn] at hc0
  exact ⟨hn, (Real.cos_eq_one_iff (angleOfTime r₁ t)).mp (mul_left_cancel₀ hr₀.ne' (by linarith))⟩

/-- Minimal positive period of `cartesianOrbit r₀`. -/
theorem isLeast_period_cartesianOrbit {r₀ : ℝ} (hfix : gfPolarReturn r₀ = r₀)
    (hband : ∀ θ, gfPolarSol r₀ θ ∈ Set.Icc (1 / Real.sqrt 2) 2) :
    IsLeast {S : ℝ | 0 < S ∧ ∀ t, cartesianOrbit r₀ (t + S) = cartesianOrbit r₀ t}
      (timeOfAngle r₀ (2 * Real.pi)) := by
  have hTpos : 0 < timeOfAngle r₀ (2 * Real.pi) := by
    simpa using strictMono_timeOfAngle r₀ Real.two_pi_pos
  refine ⟨⟨hTpos, cartesianOrbit_periodic hfix⟩, fun S ⟨hSpos, hSper⟩ ↦ ?_⟩
  have hr₀ : 0 < r₀ := inv_sqrt_two_pos.trans_le (by simpa using (hband 0).1)
  have hθS : 0 < angleOfTime r₀ S := by simpa using strictMono_angleOfTime r₀ hSpos
  have hrS : 0 < gfPolarSol r₀ (angleOfTime r₀ S) := inv_sqrt_two_pos.trans_le (hband _).1
  obtain ⟨_, k, hk⟩ := cartesianOrbit_eq_vec2_zero hr₀ hrS
    (by simpa [cartesianOrbit_zero] using hSper 0)
  have hk_pos : 0 < k := by
    by_contra hk0; rw [not_lt] at hk0
    have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) Real.two_pi_pos.le
    linarith [hk]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Int.cast_one (R := ℝ) ▸ Int.cast_le.mpr hk_pos
  have hle_ang : 2 * Real.pi ≤ angleOfTime r₀ S := by nlinarith [Real.two_pi_pos]
  calc timeOfAngle r₀ (2 * Real.pi) ≤ timeOfAngle r₀ (angleOfTime r₀ S) :=
        (strictMono_timeOfAngle r₀).monotone hle_ang
    _ = S := timeOfAngle_angleOfTime r₀ S

/-! ### Limit-Cycle Predicates and Proposition 2 Theorems -/

/-- A curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` is a `T`-periodic orbit of `v`. -/
def IsPeriodicOrbit (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t, HasDerivAt γ (v (γ t)) t) ∧ (∀ t, γ (t + T) = γ t) ∧ (∀ t, v (γ t) ≠ 0)

@[simp, grind =]
theorem isPeriodicOrbit_iff {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} :
    IsPeriodicOrbit v γ T ↔
      0 < T ∧ (∀ t, HasDerivAt γ (v (γ t)) t) ∧ (∀ t, γ (t + T) = γ t) ∧ (∀ t, v (γ t) ≠ 0) :=
  Iff.rfl

/-- A periodic orbit `γ` of `v` is an attracting limit cycle if a non-periodic trajectory `z`
starting outside `Set.range γ` approaches `Set.range γ` as `t → +∞` and accumulates at every
point of `Set.range γ`. -/
def IsAttractingLimitCycle (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ T, IsPeriodicOrbit v γ T) ∧ ∃ z : ℝ → EuclideanSpace ℝ (Fin 2),
    (∀ t, HasDerivAt z (v (z t)) t) ∧ z 0 ∉ Set.range γ ∧
    (¬ ∃ T' > 0, ∀ t, z (t + T') = z t) ∧
    Tendsto (fun t ↦ Metric.infDist (z t) (Set.range γ)) atTop (𝓝 0) ∧
    (∀ p ∈ Set.range γ, MapClusterPt p atTop z)

@[simp, grind =]
theorem isAttractingLimitCycle_iff {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsAttractingLimitCycle v γ ↔ (∃ T, IsPeriodicOrbit v γ T) ∧
      ∃ z : ℝ → EuclideanSpace ℝ (Fin 2), (∀ t, HasDerivAt z (v (z t)) t) ∧
        z 0 ∉ Set.range γ ∧ (¬ ∃ T' > 0, ∀ t, z (t + T') = z t) ∧
        Tendsto (fun t ↦ Metric.infDist (z t) (Set.range γ)) atTop (𝓝 0) ∧
        (∀ p ∈ Set.range γ, MapClusterPt p atTop z) := Iff.rfl

/-- A periodic orbit `γ` of `v` is a repelling limit cycle if a non-periodic trajectory `z`
starting outside `Set.range γ` approaches `Set.range γ` as `t → -∞` and accumulates backward at
every point of `Set.range γ`. -/
def IsRepellingLimitCycle (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ T, IsPeriodicOrbit v γ T) ∧ ∃ z : ℝ → EuclideanSpace ℝ (Fin 2),
    (∀ t, HasDerivAt z (v (z t)) t) ∧ z 0 ∉ Set.range γ ∧
    (¬ ∃ T' > 0, ∀ t, z (t + T') = z t) ∧
    Tendsto (fun t ↦ Metric.infDist (z t) (Set.range γ)) atBot (𝓝 0) ∧
    (∀ p ∈ Set.range γ, MapClusterPt p atBot z)

@[simp, grind =]
theorem isRepellingLimitCycle_iff {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsRepellingLimitCycle v γ ↔ (∃ T, IsPeriodicOrbit v γ T) ∧
      ∃ z : ℝ → EuclideanSpace ℝ (Fin 2), (∀ t, HasDerivAt z (v (z t)) t) ∧
        z 0 ∉ Set.range γ ∧ (¬ ∃ T' > 0, ∀ t, z (t + T') = z t) ∧
        Tendsto (fun t ↦ Metric.infDist (z t) (Set.range γ)) atBot (𝓝 0) ∧
        (∀ p ∈ Set.range γ, MapClusterPt p atBot z) := Iff.rfl

private lemma cartesianOrbit_notMem_range_periodic {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hne : r₀ ≠ r₁)
    (hband : ∀ θ, gfPolarSol r₁ θ ∈ Set.Icc (1 / Real.sqrt 2) 2)
    (hper : ∀ θ (k : ℤ), gfPolarSol r₁ (θ + k * (2 * Real.pi)) = gfPolarSol r₁ θ) :
    cartesianOrbit r₀ 0 ∉ Set.range (cartesianOrbit r₁) := by
  rintro ⟨s, hs⟩
  have hr₁ : 0 < gfPolarSol r₁ (angleOfTime r₁ s) := inv_sqrt_two_pos.trans_le (hband _).1
  obtain ⟨hr_eq, k, hk⟩ := cartesianOrbit_eq_vec2_zero hr₀ hr₁ (hs.trans (cartesianOrbit_zero r₀))
  have hr_r₁ : gfPolarSol r₁ (angleOfTime r₁ s) = r₁ := by
    rw [← hk, show ((k : ℤ) : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) * (2 * Real.pi) by ring,
      hper 0 k, gfPolarSol_zero]
  exact hne (by linarith)

private lemma not_periodic_cartesianOrbit_fwd {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hgt : r₀ < gfPolarReturn r₀) (hpos : ∀ θ ≥ 0, 0 < gfPolarSol r₀ θ) :
    ¬ ∃ T' > 0, ∀ t, cartesianOrbit r₀ (t + T') = cartesianOrbit r₀ t := by
  rintro ⟨T', hT', hper⟩
  have hθ : 0 < angleOfTime r₀ T' := by simpa using strictMono_angleOfTime r₀ hT'
  obtain ⟨hr_eq, k, hk⟩ := cartesianOrbit_eq_vec2_zero hr₀ (hpos _ hθ.le)
    (by simpa [cartesianOrbit_zero] using hper 0)
  have hk_pos : 0 < k := by
    by_contra hk0; rw [not_lt] at hk0
    have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) Real.two_pi_pos.le
    linarith [hk]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
  have hm : 0 < m := by omega
  have hiter_gt : ∀ n : ℕ, 0 < n → r₀ < gfPolarReturn^[n] r₀ := fun n hn0 ↦ by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simpa using hgt
      · rw [Function.iterate_succ_apply']
        exact hgt.trans (strictMono_gfPolarReturn (ih (Nat.pos_of_ne_zero hn)))
  have hsol_eq : gfPolarSol r₀ (angleOfTime r₀ T') = gfPolarReturn^[m] r₀ := by
    rw [← hk, Int.cast_natCast, show (m : ℝ) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) + 0 by simp,
      gfPolarSol_add_nat_two_pi, gfPolarSol_zero]
  linarith [hiter_gt m hm]

private lemma not_periodic_cartesianOrbit_bwd {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hlt : gfPolarBackReturn r₀ < r₀) (hpos : ∀ θ ≤ 0, 0 < gfPolarSol r₀ θ) :
    ¬ ∃ T' > 0, ∀ t, cartesianOrbit r₀ (t + T') = cartesianOrbit r₀ t := by
  rintro ⟨T', hT', hper⟩
  have hθ : angleOfTime r₀ (-T') < 0 := by
    simpa using strictMono_angleOfTime r₀ (neg_lt_zero.mpr hT')
  obtain ⟨hr_eq, k, hk⟩ := cartesianOrbit_eq_vec2_zero hr₀ (hpos _ hθ.le)
    (by simpa [cartesianOrbit_zero] using (hper (-T')).symm)
  have hk_neg : k < 0 := by
    by_contra hk0; rw [not_lt] at hk0
    have : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) :=
      mul_nonneg (by exact_mod_cast hk0) Real.two_pi_pos.le
    linarith [hk]
  obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk_neg.le)
  have hk_cast : (k : ℝ) = -(m : ℝ) := by
    have : k = -(m : ℤ) := by omega
    rw [this, Int.cast_neg, Int.cast_natCast]
  have hm : 0 < m := by omega
  have hiter_lt : ∀ n : ℕ, 0 < n → gfPolarBackReturn^[n] r₀ < r₀ := fun n hn0 ↦ by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simpa using hlt
      · rw [Function.iterate_succ_apply']
        exact (strictMono_gfPolarBackReturn (ih (Nat.pos_of_ne_zero hn))).trans hlt
  have hsol_eq : gfPolarSol r₀ (angleOfTime r₀ (-T')) = gfPolarBackReturn^[m] r₀ := by
    rw [← hk, hk_cast, neg_mul,
      show -((m : ℝ) * (2 * Real.pi)) = -((m : ℝ) * (2 * Real.pi)) + 0 by simp,
      gfPolarSol_sub_nat_two_pi, gfPolarSol_zero]
  linarith [hiter_lt m hm]

private lemma infDist_cartesianOrbit_le_of_angle (r₀ r₁ t : ℝ) :
    Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit r₁)) ≤
      |gfPolarSol r₀ (angleOfTime r₀ t) - gfPolarSol r₁ (angleOfTime r₀ t)| := by
  set θ := angleOfTime r₀ t; let s := timeOfAngle r₁ θ
  have hs_ang : angleOfTime r₁ s = θ := angleOfTime_timeOfAngle r₁ θ
  have hsq : ‖cartesianOrbit r₀ t - cartesianOrbit r₁ s‖ ^ 2 =
      (gfPolarSol r₀ θ - gfPolarSol r₁ θ) ^ 2 := by
    rw [cartesianOrbit_def, cartesianOrbit_def, hs_ang, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (gfPolarSol r₀ θ * Real.cos θ - gfPolarSol r₁ θ * Real.cos θ) ^ 2 +
          (gfPolarSol r₀ θ * Real.sin θ - gfPolarSol r₁ θ * Real.sin θ) ^ 2
        = (gfPolarSol r₀ θ - gfPolarSol r₁ θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (gfPolarSol r₀ θ - gfPolarSol r₁ θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  calc Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit r₁))
      ≤ dist (cartesianOrbit r₀ t) (cartesianOrbit r₁ s) := Metric.infDist_le_dist_of_mem ⟨s, rfl⟩
    _ = |gfPolarSol r₀ θ - gfPolarSol r₁ θ| := by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

private lemma tendsto_infDist_cartesianOrbit_atTop {r₀ r₁ : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ gfPolarReturn^[n] r₀) atTop (𝓝 r₁))
    (hper : ∀ θ (k : ℤ), gfPolarSol r₁ (θ + k * (2 * Real.pi)) = gfPolarSol r₁ θ) :
    Tendsto (fun t ↦ Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit r₁)))
      atTop (𝓝 0) := by
  let C : ℝ := Real.exp (1200000 * (2 * Real.pi))
  let N : ℝ → ℕ := fun θ ↦ Nat.floor (θ / (2 * Real.pi))
  have hN_tend : Tendsto (fun t ↦ N (angleOfTime r₀ t)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_angleOfTime_atTop r₀).atTop_div_const Real.two_pi_pos)
  have h0 : Tendsto (fun n ↦ |gfPolarReturn^[n] r₀ - r₁| * C) atTop (𝓝 0) := by
    simpa [sub_self] using ((htend.sub_const r₁).abs).mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_ (h0.comp hN_tend)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  set θ := angleOfTime r₀ t
  have hθ0 : 0 ≤ θ := by simpa using (strictMono_angleOfTime r₀).monotone ht0
  have hq0 : 0 ≤ θ / (2 * Real.pi) := div_nonneg hθ0 Real.two_pi_pos.le
  set n := N θ; set φ := θ - n * (2 * Real.pi)
  have hφ0 : 0 ≤ φ := by
    have h2 := mul_le_mul_of_nonneg_right (Nat.floor_le hq0) Real.two_pi_pos.le
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
  have hφ2 : φ < 2 * Real.pi := by
    have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (θ / (2 * Real.pi))) Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
  have hθ_eq : θ = (n : ℝ) * (2 * Real.pi) + φ := by ring
  have hexp : Real.exp (1200000 * |φ|) ≤ C := by
    apply Real.exp_le_exp.mpr
    have : |φ| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [Real.two_pi_pos], hφ2.le⟩
    nlinarith
  calc Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit r₁))
      ≤ |gfPolarSol r₀ θ - gfPolarSol r₁ θ| := infDist_cartesianOrbit_le_of_angle r₀ r₁ t
    _ = |gfPolarSol (gfPolarReturn^[n] r₀) φ - gfPolarSol r₁ φ| := by
        rw [hθ_eq, gfPolarSol_add_nat_two_pi, ← hper φ n, show φ + (n : ℤ) * (2 * Real.pi) =
          (n : ℝ) * (2 * Real.pi) + φ by push_cast; ring]
    _ ≤ |gfPolarReturn^[n] r₀ - r₁| * Real.exp (1200000 * |φ|) := abs_gfPolarSol_sub_le _ _ _
    _ ≤ |gfPolarReturn^[n] r₀ - r₁| * C := by gcongr

private lemma tendsto_infDist_cartesianOrbit_atBot {r₀ r₁ : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ gfPolarBackReturn^[n] r₀) atTop (𝓝 r₁))
    (hper : ∀ θ (k : ℤ), gfPolarSol r₁ (θ + k * (2 * Real.pi)) = gfPolarSol r₁ θ) :
    Tendsto (fun t ↦ Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit r₁)))
      atBot (𝓝 0) := by
  let C : ℝ := Real.exp (1200000 * (2 * Real.pi))
  let N : ℝ → ℕ := fun θ ↦ Nat.floor ((-θ) / (2 * Real.pi))
  have hN_tend : Tendsto (fun t ↦ N (angleOfTime r₀ t)) atBot atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_neg_atTop_iff.mpr (tendsto_angleOfTime_atBot r₀)).atTop_div_const Real.two_pi_pos)
  have h0 : Tendsto (fun n ↦ |gfPolarBackReturn^[n] r₀ - r₁| * C) atTop (𝓝 0) := by
    simpa [sub_self] using ((htend.sub_const r₁).abs).mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_ (h0.comp hN_tend)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht0
  set θ := angleOfTime r₀ t
  have hθ0 : θ ≤ 0 := by simpa using (strictMono_angleOfTime r₀).monotone ht0
  have hq0 : 0 ≤ (-θ) / (2 * Real.pi) := div_nonneg (neg_nonneg.mpr hθ0) Real.two_pi_pos.le
  set n := N θ; set φ := θ + n * (2 * Real.pi)
  have hφ0 : φ ≤ 0 := by
    have h2 := mul_le_mul_of_nonneg_right (Nat.floor_le hq0) Real.two_pi_pos.le
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
  have hφ2 : -(2 * Real.pi) < φ := by
    have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((-θ) / (2 * Real.pi))) Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
  have hθ_eq : θ = -((n : ℝ) * (2 * Real.pi)) + φ := by ring
  have hexp : Real.exp (1200000 * |φ|) ≤ C := by
    apply Real.exp_le_exp.mpr
    have : |φ| ≤ 2 * Real.pi := abs_le.mpr ⟨hφ2.le, by linarith [Real.two_pi_pos]⟩
    nlinarith
  calc Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit r₁))
      ≤ |gfPolarSol r₀ θ - gfPolarSol r₁ θ| := infDist_cartesianOrbit_le_of_angle r₀ r₁ t
    _ = |gfPolarSol (gfPolarBackReturn^[n] r₀) φ - gfPolarSol r₁ φ| := by
        rw [hθ_eq, gfPolarSol_sub_nat_two_pi, ← hper φ (-n),
          show φ + ((-n : ℤ) : ℝ) * (2 * Real.pi) = -((n : ℝ) * (2 * Real.pi)) + φ by
            push_cast; ring]
    _ ≤ |gfPolarBackReturn^[n] r₀ - r₁| * Real.exp (1200000 * |φ|) := abs_gfPolarSol_sub_le _ _ _
    _ ≤ |gfPolarBackReturn^[n] r₀ - r₁| * C := by gcongr

private lemma vec2_polar_continuous (φ : ℝ) :
    Continuous (fun r : ℝ ↦ (!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2))) := by
  have hid : (fun r : ℝ ↦ (!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2))) =
      fun r ↦ r • !₂[Real.cos φ, Real.sin φ] := by funext r; ext i; fin_cases i <;> simp
  rw [hid]; exact continuous_id.smul continuous_const

private lemma mapClusterPt_cartesianOrbit_atTop {r₀ r₁ : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ gfPolarReturn^[n] r₀) atTop (𝓝 r₁))
    (hper : ∀ θ (k : ℤ), gfPolarSol r₁ (θ + k * (2 * Real.pi)) = gfPolarSol r₁ θ) :
    ∀ p ∈ Set.range (cartesianOrbit r₁), MapClusterPt p atTop (cartesianOrbit r₀) := by
  rintro p ⟨s₀, rfl⟩
  set φ := angleOfTime r₁ s₀
  obtain ⟨M, hM⟩ := exists_nat_gt ((-φ) / (2 * Real.pi))
  let φ' := φ + (M : ℝ) * (2 * Real.pi)
  have hφ' : 0 ≤ φ' := by
    have h1 := mul_lt_mul_of_pos_right hM Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1; linarith
  let tseq : ℕ → ℝ := fun n ↦ timeOfAngle r₀ (φ' + (n : ℝ) * (2 * Real.pi))
  have ht_top : Tendsto tseq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / Real.pi)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hbd := (timeOfAngle_sub_bounds r₀ (by positivity : 0 ≤ φ' + (n : ℝ) * (2 * Real.pi))).1
    rw [timeOfAngle_zero] at hbd
    have h2 := mul_lt_mul_of_pos_right (hN₀.trans_le (Nat.cast_le.mpr hn)) Real.pi_pos
    rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
    change B ≤ timeOfAngle r₀ (φ' + (n : ℝ) * (2 * Real.pi)); linarith
  have hp_eq : cartesianOrbit r₁ s₀ =
      !₂[gfPolarSol r₁ φ' * Real.cos φ', gfPolarSol r₁ φ' * Real.sin φ'] := by
    have hr : gfPolarSol r₁ φ = gfPolarSol r₁ φ' := by simpa [φ'] using (hper φ M).symm
    rw [cartesianOrbit_def]
    dsimp only [φ']
    rw [hr, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hz_tend : Tendsto (fun n ↦ cartesianOrbit r₀ (tseq n)) atTop (𝓝 (cartesianOrbit r₁ s₀)) := by
    rw [hp_eq]
    have hseq_eq : ∀ n : ℕ, cartesianOrbit r₀ (tseq n) =
        !₂[gfPolarSol (gfPolarReturn^[n] r₀) φ' * Real.cos φ',
          gfPolarSol (gfPolarReturn^[n] r₀) φ' * Real.sin φ'] := fun n ↦ by
      have hsol : gfPolarSol r₀ (φ' + (n : ℝ) * (2 * Real.pi)) =
          gfPolarSol (gfPolarReturn^[n] r₀) φ' := by rw [add_comm φ', gfPolarSol_add_nat_two_pi]
      dsimp only [tseq]
      rw [cartesianOrbit_def, angleOfTime_timeOfAngle, hsol, Real.cos_add_nat_mul_two_pi,
        Real.sin_add_nat_mul_two_pi]
    simp_rw [hseq_eq]
    exact ((vec2_polar_continuous φ').tendsto _).comp
      (((continuous_gfPolarSol.comp (continuous_id.prodMk continuous_const)).tendsto r₁).comp htend)
  rw [mapClusterPt_iff_frequently]; intro s hs; rw [frequently_atTop]; intro B
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_top.eventually (Ici_mem_atTop B))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hz_tend.eventually hs)
  exact ⟨tseq (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

private lemma mapClusterPt_cartesianOrbit_atBot {r₀ r₁ : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ gfPolarBackReturn^[n] r₀) atTop (𝓝 r₁))
    (hper : ∀ θ (k : ℤ), gfPolarSol r₁ (θ + k * (2 * Real.pi)) = gfPolarSol r₁ θ) :
    ∀ p ∈ Set.range (cartesianOrbit r₁), MapClusterPt p atBot (cartesianOrbit r₀) := by
  rintro p ⟨s₀, rfl⟩
  set φ := angleOfTime r₁ s₀
  obtain ⟨M, hM⟩ := exists_nat_gt (φ / (2 * Real.pi))
  let φ' := φ - (M : ℝ) * (2 * Real.pi)
  have hφ' : φ' ≤ 0 := by
    have h1 := mul_lt_mul_of_pos_right hM Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1; linarith
  let tseq : ℕ → ℝ := fun n ↦ timeOfAngle r₀ (φ' - (n : ℝ) * (2 * Real.pi))
  have ht_bot : Tendsto tseq atTop atBot := by
    refine tendsto_atTop_atBot.mpr fun B ↦ ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((-B) / Real.pi)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hθ0 : φ' - (n : ℝ) * (2 * Real.pi) ≤ 0 := by
      have : 0 ≤ (n : ℝ) * (2 * Real.pi) := by positivity
      linarith
    have hbd := (timeOfAngle_sub_bounds r₀ hθ0).1
    rw [timeOfAngle_zero] at hbd
    have h2 := mul_lt_mul_of_pos_right (hN₀.trans_le (Nat.cast_le.mpr hn)) Real.pi_pos
    rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
    change timeOfAngle r₀ (φ' - (n : ℝ) * (2 * Real.pi)) ≤ B; linarith
  have hp_eq : cartesianOrbit r₁ s₀ =
      !₂[gfPolarSol r₁ φ' * Real.cos φ', gfPolarSol r₁ φ' * Real.sin φ'] := by
    have hr : gfPolarSol r₁ φ = gfPolarSol r₁ φ' := by
      simpa [φ', sub_eq_add_neg] using (hper φ (-M)).symm
    have hcos : Real.cos φ = Real.cos φ' := by
      simpa [φ', sub_eq_add_neg] using (Real.cos_add_int_mul_two_pi φ (-M)).symm
    have hsin : Real.sin φ = Real.sin φ' := by
      simpa [φ', sub_eq_add_neg] using (Real.sin_add_int_mul_two_pi φ (-M)).symm
    simp [cartesianOrbit_def, φ, hr, hcos, hsin]
  have hz_tend : Tendsto (fun n ↦ cartesianOrbit r₀ (tseq n)) atTop (𝓝 (cartesianOrbit r₁ s₀)) := by
    rw [hp_eq]
    have hseq_eq : ∀ n : ℕ, cartesianOrbit r₀ (tseq n) =
        !₂[gfPolarSol (gfPolarBackReturn^[n] r₀) φ' * Real.cos φ',
          gfPolarSol (gfPolarBackReturn^[n] r₀) φ' * Real.sin φ'] := fun n ↦ by
      have hsol : gfPolarSol r₀ (φ' - (n : ℝ) * (2 * Real.pi)) =
          gfPolarSol (gfPolarBackReturn^[n] r₀) φ' := by
        rw [sub_eq_add_neg, add_comm φ', gfPolarSol_sub_nat_two_pi]
      have hcos : Real.cos (φ' - (n : ℝ) * (2 * Real.pi)) = Real.cos φ' := by
        simpa [sub_eq_add_neg] using Real.cos_add_int_mul_two_pi φ' (-n)
      have hsin : Real.sin (φ' - (n : ℝ) * (2 * Real.pi)) = Real.sin φ' := by
        simpa [sub_eq_add_neg] using Real.sin_add_int_mul_two_pi φ' (-n)
      dsimp only [tseq]
      rw [cartesianOrbit_def, angleOfTime_timeOfAngle, hsol, hcos, hsin]
    simp_rw [hseq_eq]
    exact ((vec2_polar_continuous φ').tendsto _).comp
      (((continuous_gfPolarSol.comp (continuous_id.prodMk continuous_const)).tendsto r₁).comp htend)
  rw [mapClusterPt_iff_frequently]; intro s hs; rw [frequently_atBot]; intro B
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_bot.eventually (Iic_mem_atBot B))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hz_tend.eventually hs)
  exact ⟨tseq (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

/-- Forward attraction to `cartesianOrbit rAtt` from
$r_0 \in [\sqrt{3 / 2}, \mathrm{rAtt})$. -/
theorem cartesianOrbit_attracted_to_rAtt {r₀ : ℝ}
    (hlo : Real.sqrt (3 / 2) ≤ r₀) (hhi : r₀ < rAtt) :
    (∀ t ≥ 0, HasDerivAt (cartesianOrbit r₀) (-globalForsakenOp (cartesianOrbit r₀ t)) t) ∧
      (∀ t ≥ 0, Real.sqrt (3 / 2) ≤ ‖cartesianOrbit r₀ t‖ ∧ ‖cartesianOrbit r₀ t‖ < 2) ∧
      cartesianOrbit r₀ 0 ∉ Set.range (cartesianOrbit rAtt) ∧
      (¬ ∃ T' > 0, ∀ t, cartesianOrbit r₀ (t + T') = cartesianOrbit r₀ t) ∧
      Tendsto (fun t ↦ Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit rAtt)))
        atTop (𝓝 0) ∧
      (∀ p ∈ Set.range (cartesianOrbit rAtt), MapClusterPt p atTop (cartesianOrbit r₀)) := by
  obtain ⟨hgt_ret, htend_ret⟩ := tendsto_iterate_gfPolarReturn_rAtt hlo hhi
  have hr₀pos : 0 < r₀ := (Real.sqrt_pos.mpr (by norm_num)).trans_le hlo
  have hsol_fwd : ∀ θ ≥ 0, gfPolarSol r₀ θ ∈ Set.Icc (Real.sqrt (3 / 2)) 2 := fun θ hθ ↦
    ⟨(gfPolarSol_sqrt_three_halves_fwd.1 θ hθ).trans (by
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · exact le_rfl
      · exact (gfPolarSol_strictMono hlt θ).le),
     (gfPolarSol_strictMono (hhi.trans rAtt_lt) θ).le.trans (gfPolarSol_two_fwd.1 θ hθ)⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_,
    cartesianOrbit_notMem_range_periodic hr₀pos hhi.ne
      (fun θ ↦ ⟨inv_sqrt_two_lt_sqrt_three_halves.le.trans (gfPolarSol_rAtt_mem_Ioo θ).1.le,
        (gfPolarSol_rAtt_mem_Ioo θ).2.le⟩) gfPolarSol_rAtt_add_int_two_pi,
    not_periodic_cartesianOrbit_fwd hr₀pos hgt_ret fun θ hθ ↦
      (Real.sqrt_pos.mpr (by norm_num)).trans_le (hsol_fwd θ hθ).1,
    tendsto_infDist_cartesianOrbit_atTop htend_ret gfPolarSol_rAtt_add_int_two_pi,
    mapClusterPt_cartesianOrbit_atTop htend_ret gfPolarSol_rAtt_add_int_two_pi⟩
  · have hθ0 : 0 ≤ angleOfTime r₀ t := by simpa using (strictMono_angleOfTime r₀).monotone ht
    exact hasDerivAt_cartesianOrbit ⟨inv_sqrt_two_lt_sqrt_three_halves.le.trans (hsol_fwd _ hθ0).1,
      (hsol_fwd _ hθ0).2⟩
  · have hθ0 : 0 ≤ angleOfTime r₀ t := by simpa using (strictMono_angleOfTime r₀).monotone ht
    have hmem := hsol_fwd (angleOfTime r₀ t) hθ0
    rw [norm_cartesianOrbit ((Real.sqrt_nonneg _).trans hmem.1)]
    exact ⟨hmem.1, (gfPolarSol_strictMono hhi _).trans (gfPolarSol_rAtt_mem_Ioo _).2⟩

/-- Backward attraction to `cartesianOrbit rRep` from
$r_0 \in (\mathrm{rRep}, \sqrt{3 / 2}]$. -/
theorem cartesianOrbit_repelled_from_rRep {r₀ : ℝ}
    (hlo : rRep < r₀) (hhi : r₀ ≤ Real.sqrt (3 / 2)) :
    (∀ t ≤ 0, HasDerivAt (cartesianOrbit r₀) (-globalForsakenOp (cartesianOrbit r₀ t)) t) ∧
      (∀ t ≤ 0, 1 / Real.sqrt 2 < ‖cartesianOrbit r₀ t‖ ∧
        ‖cartesianOrbit r₀ t‖ ≤ Real.sqrt (3 / 2)) ∧
      cartesianOrbit r₀ 0 ∉ Set.range (cartesianOrbit rRep) ∧
      (¬ ∃ T' > 0, ∀ t, cartesianOrbit r₀ (t + T') = cartesianOrbit r₀ t) ∧
      Tendsto (fun t ↦ Metric.infDist (cartesianOrbit r₀ t) (Set.range (cartesianOrbit rRep)))
        atBot (𝓝 0) ∧
      (∀ p ∈ Set.range (cartesianOrbit rRep), MapClusterPt p atBot (cartesianOrbit r₀)) := by
  obtain ⟨hlt_ret, htend_ret⟩ := tendsto_iterate_gfPolarBackReturn_rRep hlo hhi
  have hr₀pos : 0 < r₀ := inv_sqrt_two_pos.trans (rRep_gt.trans hlo)
  have hsol_bwd : ∀ θ ≤ 0, gfPolarSol r₀ θ ∈ Set.Icc (1 / Real.sqrt 2) (Real.sqrt (3 / 2)) :=
    fun θ hθ ↦ by
      refine ⟨(gfPolarSol_inv_sqrt_two_bwd.1 θ hθ).trans
        (gfPolarSol_strictMono (rRep_gt.trans hlo) θ).le, ?_⟩
      have hle : gfPolarSol r₀ θ ≤ gfPolarSol (Real.sqrt (3 / 2)) θ := by
        rcases eq_or_lt_of_le hhi with rfl | hlt
        · exact le_rfl
        · exact (gfPolarSol_strictMono hlt θ).le
      exact hle.trans (gfPolarSol_sqrt_three_halves_bwd.1 θ hθ)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_,
    cartesianOrbit_notMem_range_periodic hr₀pos hlo.ne'
      (fun θ ↦ ⟨(gfPolarSol_rRep_mem_Ioo θ).1.le,
        (gfPolarSol_rRep_mem_Ioo θ).2.le.trans sqrt_three_halves_lt_two.le⟩)
      gfPolarSol_rRep_add_int_two_pi,
    not_periodic_cartesianOrbit_bwd hr₀pos hlt_ret fun θ hθ ↦
      inv_sqrt_two_pos.trans_le (hsol_bwd θ hθ).1,
    tendsto_infDist_cartesianOrbit_atBot htend_ret gfPolarSol_rRep_add_int_two_pi,
    mapClusterPt_cartesianOrbit_atBot htend_ret gfPolarSol_rRep_add_int_two_pi⟩
  · have hθ0 : angleOfTime r₀ t ≤ 0 := by simpa using (strictMono_angleOfTime r₀).monotone ht
    exact hasDerivAt_cartesianOrbit ⟨(hsol_bwd _ hθ0).1,
      (hsol_bwd _ hθ0).2.trans sqrt_three_halves_lt_two.le⟩
  · have hθ0 : angleOfTime r₀ t ≤ 0 := by simpa using (strictMono_angleOfTime r₀).monotone ht
    have hmem := hsol_bwd (angleOfTime r₀ t) hθ0
    rw [norm_cartesianOrbit (inv_sqrt_two_pos.le.trans hmem.1)]
    exact ⟨(gfPolarSol_rRep_mem_Ioo _).1.trans (gfPolarSol_strictMono hlo _), hmem.2⟩

private lemma cartesianOrbit_sqrt_three_halves_hasDerivAt (t : ℝ) :
    HasDerivAt (cartesianOrbit (Real.sqrt (3 / 2)))
      (-globalForsakenOp (cartesianOrbit (Real.sqrt (3 / 2)) t)) t :=
  hasDerivAt_cartesianOrbit (gfPolarSol_sqrt_three_halves_mem_Icc _)

/-- `cartesianOrbit rAtt` is an attracting limit cycle of `-globalForsakenOp`. -/
theorem cartesianOrbit_rAtt_isAttractingLimitCycle :
    IsAttractingLimitCycle (fun z ↦ -globalForsakenOp z) (cartesianOrbit rAtt) := by
  have hband : ∀ θ, gfPolarSol rAtt θ ∈ Set.Icc (1 / Real.sqrt 2) 2 := fun θ ↦
    ⟨inv_sqrt_two_lt_sqrt_three_halves.le.trans (gfPolarSol_rAtt_mem_Ioo θ).1.le,
      (gfPolarSol_rAtt_mem_Ioo θ).2.le⟩
  have hTpos : 0 < timeOfAngle rAtt (2 * Real.pi) := by
    simpa using strictMono_timeOfAngle rAtt Real.two_pi_pos
  have hper : IsPeriodicOrbit (fun z ↦ -globalForsakenOp z) (cartesianOrbit rAtt)
      (timeOfAngle rAtt (2 * Real.pi)) := by
    refine ⟨hTpos, fun t ↦ hasDerivAt_cartesianOrbit (hband _),
      cartesianOrbit_periodic gfPolarReturn_rAtt, fun t hz ↦ ?_⟩
    have h0 := (globalForsakenOp_eq_zero_iff (cartesianOrbit rAtt t)).mp (neg_eq_zero.mp hz)
    have hpos : 0 < ‖cartesianOrbit rAtt t‖ := by
      rw [norm_cartesianOrbit (inv_sqrt_two_pos.le.trans (hband _).1)]
      exact (Real.sqrt_pos.mpr (by norm_num)).trans (gfPolarSol_rAtt_mem_Ioo _).1
    rw [h0, norm_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨_, _, hnot_mem, hnot_per, htend_inf, hclust⟩ :=
    cartesianOrbit_attracted_to_rAtt le_rfl rAtt_gt
  exact ⟨⟨_, hper⟩, cartesianOrbit (Real.sqrt (3 / 2)),
    cartesianOrbit_sqrt_three_halves_hasDerivAt, hnot_mem, hnot_per, htend_inf, hclust⟩

/-- `cartesianOrbit rRep` is a repelling limit cycle of `-globalForsakenOp`. -/
theorem cartesianOrbit_rRep_isRepellingLimitCycle :
    IsRepellingLimitCycle (fun z ↦ -globalForsakenOp z) (cartesianOrbit rRep) := by
  have hband : ∀ θ, gfPolarSol rRep θ ∈ Set.Icc (1 / Real.sqrt 2) 2 := fun θ ↦
    ⟨(gfPolarSol_rRep_mem_Ioo θ).1.le,
      (gfPolarSol_rRep_mem_Ioo θ).2.le.trans sqrt_three_halves_lt_two.le⟩
  have hTpos : 0 < timeOfAngle rRep (2 * Real.pi) := by
    simpa using strictMono_timeOfAngle rRep Real.two_pi_pos
  have hper : IsPeriodicOrbit (fun z ↦ -globalForsakenOp z) (cartesianOrbit rRep)
      (timeOfAngle rRep (2 * Real.pi)) := by
    refine ⟨hTpos, fun t ↦ hasDerivAt_cartesianOrbit (hband _),
      cartesianOrbit_periodic gfPolarReturn_rRep, fun t hz ↦ ?_⟩
    have h0 := (globalForsakenOp_eq_zero_iff (cartesianOrbit rRep t)).mp (neg_eq_zero.mp hz)
    have hpos : 0 < ‖cartesianOrbit rRep t‖ := by
      rw [norm_cartesianOrbit (inv_sqrt_two_pos.le.trans (hband _).1)]
      exact inv_sqrt_two_pos.trans (gfPolarSol_rRep_mem_Ioo _).1
    rw [h0, norm_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨_, _, hnot_mem, hnot_per, htend_inf, hclust⟩ :=
    cartesianOrbit_repelled_from_rRep rRep_lt le_rfl
  exact ⟨⟨_, hper⟩, cartesianOrbit (Real.sqrt (3 / 2)),
    cartesianOrbit_sqrt_three_halves_hasDerivAt, hnot_mem, hnot_per, htend_inf, hclust⟩

/-- Explicit attracting limit cycle of `-globalForsakenOp` in $\sqrt{3 / 2} < \|z\| < 2$, with
minimal period `timeOfAngle rAtt (2 * π)` and inner witness `cartesianOrbit (Real.sqrt (3 / 2))`. -/
theorem exists_attracting_limit_cycle_globalForsaken :
    let γ := cartesianOrbit rAtt
    let T := timeOfAngle rAtt (2 * Real.pi)
    let z := cartesianOrbit (Real.sqrt (3 / 2))
    IsAttractingLimitCycle (fun w ↦ -globalForsakenOp w) γ ∧
      IsLeast {S : ℝ | 0 < S ∧ ∀ t, γ (t + S) = γ t} T ∧
      (∀ t, Real.sqrt (3 / 2) < ‖γ t‖ ∧ ‖γ t‖ < 2) ∧
      (∀ t, HasDerivAt z (-globalForsakenOp (z t)) t) ∧
      z 0 ∉ Set.range γ ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (Set.range γ)) atTop (𝓝 0) := by
  have hband : ∀ θ, gfPolarSol rAtt θ ∈ Set.Icc (1 / Real.sqrt 2) 2 := fun θ ↦
    ⟨inv_sqrt_two_lt_sqrt_three_halves.le.trans (gfPolarSol_rAtt_mem_Ioo θ).1.le,
      (gfPolarSol_rAtt_mem_Ioo θ).2.le⟩
  obtain ⟨_, _, hnot_mem, _, htend_inf, _⟩ := cartesianOrbit_attracted_to_rAtt le_rfl rAtt_gt
  refine ⟨cartesianOrbit_rAtt_isAttractingLimitCycle,
    isLeast_period_cartesianOrbit gfPolarReturn_rAtt hband, fun t ↦ ?_,
    cartesianOrbit_sqrt_three_halves_hasDerivAt, hnot_mem, htend_inf⟩
  rw [norm_cartesianOrbit (inv_sqrt_two_pos.le.trans (hband _).1)]
  exact gfPolarSol_rAtt_mem_Ioo _

/-- Explicit repelling limit cycle of `-globalForsakenOp` in $1 / \sqrt{2} < \|z\| < \sqrt{3 / 2}$,
with minimal period `timeOfAngle rRep (2 * π)` and witness `t ↦ z (-t)`. -/
theorem exists_repelling_limit_cycle_globalForsaken :
    let γ := cartesianOrbit rRep
    let T := timeOfAngle rRep (2 * Real.pi)
    let z := cartesianOrbit (Real.sqrt (3 / 2))
    IsRepellingLimitCycle (fun w ↦ -globalForsakenOp w) γ ∧
      IsLeast {S : ℝ | 0 < S ∧ ∀ t, γ (t + S) = γ t} T ∧
      (∀ t, 1 / Real.sqrt 2 < ‖γ t‖ ∧ ‖γ t‖ < Real.sqrt (3 / 2)) ∧
      (∀ t, HasDerivAt z (-globalForsakenOp (z t)) t) ∧
      z 0 ∉ Set.range γ ∧
      Tendsto (fun t ↦ Metric.infDist (z (-t)) (Set.range γ)) atTop (𝓝 0) := by
  have hband : ∀ θ, gfPolarSol rRep θ ∈ Set.Icc (1 / Real.sqrt 2) 2 := fun θ ↦
    ⟨(gfPolarSol_rRep_mem_Ioo θ).1.le,
      (gfPolarSol_rRep_mem_Ioo θ).2.le.trans sqrt_three_halves_lt_two.le⟩
  obtain ⟨_, _, hnot_mem, _, htend_inf, _⟩ := cartesianOrbit_repelled_from_rRep rRep_lt le_rfl
  refine ⟨cartesianOrbit_rRep_isRepellingLimitCycle,
    isLeast_period_cartesianOrbit gfPolarReturn_rRep hband, fun t ↦ ?_,
    cartesianOrbit_sqrt_three_halves_hasDerivAt, hnot_mem,
    htend_inf.comp tendsto_neg_atTop_atBot⟩
  rw [norm_cartesianOrbit (inv_sqrt_two_pos.le.trans (hband _).1)]
  exact gfPolarSol_rRep_mem_Ioo _

/-- Global phase portrait summary for `globalForsakenOp`: unique critical point `(0, 0)` with
exponential stability on $\|z(0)\| \le 1 / \sqrt{2}$, an attracting limit cycle in
$\sqrt{3 / 2} < \|z\| < 2$, and a repelling limit cycle in $0 < \|z\| < \sqrt{3 / 2}$. -/
theorem prop_globalForsaken_limit_cycles :
    (∀ z, globalForsakenOp z = 0 ↔ z = 0) ∧
      (∀ (z : ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ≥ 0, HasDerivAt z (-globalForsakenOp (z t)) t) →
        ‖z 0‖ ≤ 1 / Real.sqrt 2 →
        ∀ t ≥ 0, ‖z t‖ ^ 2 ≤ ‖z 0‖ ^ 2 * Real.exp (-(2 / 7) * t)) ∧
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsAttractingLimitCycle (fun w ↦ -globalForsakenOp w) γ ∧
        ∀ t, Real.sqrt (3 / 2) < ‖γ t‖ ∧ ‖γ t‖ < 2) ∧
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsRepellingLimitCycle (fun w ↦ -globalForsakenOp w) γ ∧
        ∀ t, 0 < ‖γ t‖ ∧ ‖γ t‖ < Real.sqrt (3 / 2)) := by
  refine ⟨globalForsakenOp_eq_zero_iff,
    fun z hz hz0 t ht ↦ globalForsaken_origin_exponentially_stable hz hz0 ht,
    ⟨cartesianOrbit rAtt, exists_attracting_limit_cycle_globalForsaken.1,
      exists_attracting_limit_cycle_globalForsaken.2.2.1⟩,
    ⟨cartesianOrbit rRep, exists_repelling_limit_cycle_globalForsaken.1, fun t ↦ ?_⟩⟩
  have h := exists_repelling_limit_cycle_globalForsaken.2.2.1 t
  exact ⟨inv_sqrt_two_pos.trans h.1, h.2⟩

end Papers.arxiv_2302_09831
