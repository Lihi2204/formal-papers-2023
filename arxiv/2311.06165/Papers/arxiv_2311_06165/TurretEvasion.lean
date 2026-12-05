module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Von Moll, Isaac E. Weintraub,
   "Basic Engagement Zones", arXiv:2311.06165, https://arxiv.org/abs/2311.06165. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_06165/README.md.
-/

public import Papers.arxiv_2311_06165.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Turret-Evasion Engagement Zones and Proposition 1 Repairs

Formal analysis of the stationary range-limited turret-evasion Engagement Zone from Section 3
of Alexander Von Moll and Isaac E. Weintraub, *Basic Engagement Zones* (`arXiv:2311.06165v1`,
CC0 1.0):

1. **Turret ODE angular reachability and agent kinematics**:
   constant-rate and bang-off admissibility, angular excursion bounds
   (`turret_angle_dist_le_of_admissible`), exact geodesic reachability
   (`exists_turret_admissible_reach`), and constant-heading agent integration
   (`agent_pos_eq_of_admissible`).
2. **Exit turn-angle range**: equivalence between
   `turretExitAngleRange θ₀` and right half-circle exit look angles modulo `2 * π`
   (`mem_turretExitAngleRange_iff_mod_rightHalf`).
3. **Complete chord-intercept characterization of `turretEZSet`**: exact necessary and sufficient
   conditions (`mem_turretEZSet_iff_exists_chord_intercept`), head-on unbounded corridor
   (`mem_turretEZSet_of_headOn_corridor`, `mem_turretEZSet_of_headOn_axis`), and exterior/past-exit
   exclusion (`notMem_turretEZSet_of_past_exit_or_outside_strip`).
4. **Counterexamples for statement discrepancies**: unsquared reachability radius in
   `\label{eq:T_reachability}` (`counterexample_turretPaperReachSet`), and non-necessity of
   exit neutralization in Proposition 1 under Fig. 4b parameters
   (`counterexample_proposition1_fig4b`), head-on origin capture
   (`counterexample_proposition1_axis`), and exterior-start entry capture
   (`counterexample_proposition1_exterior`).
5. **Repaired Proposition 1**: constant-rate and full-speed minimal-time optimality
   (`turret_max_turn_rate_optimal`, `turret_full_speed_minimal_time`), sharp exit-limiting
   equivalence when the exit objective maximizes over the chord
   (`turretEZSet_eq_exit_iff_of_exit_maximizes`, `turretEZSet_iff_exit_bangOff_of_exit_maximizes`),
   strict monotonicity on `[0, x_exit]` (`strictMonoOn_turretExitObjective_nonneg`), and
   unconditional exit-limiting criteria for initially aligned (`turretEZSet_aligned_exit_limiting`)
   and opposite-side (`turretEZSet_oppositeSide_exit_limiting`) turret orientations.

## Main declarations

- `Papers.arxiv_2311_06165.turret_const_admissible`,
  `Papers.arxiv_2311_06165.turret_angle_dist_le_of_admissible`,
  `Papers.arxiv_2311_06165.exists_turret_admissible_reach`,
  `Papers.arxiv_2311_06165.agent_pos_eq_of_admissible`,
  `Papers.arxiv_2311_06165.agent_const_admissible`.
- `Papers.arxiv_2311_06165.mem_turretExitAngleRange_iff_mod_rightHalf`.
- `Papers.arxiv_2311_06165.mem_turretEZSet_iff_exists_chord_intercept`,
  `Papers.arxiv_2311_06165.mem_turretEZSet_of_headOn_corridor`,
  `Papers.arxiv_2311_06165.mem_turretEZSet_of_headOn_axis`,
  `Papers.arxiv_2311_06165.notMem_turretEZSet_of_past_exit_or_outside_strip`.
- `Papers.arxiv_2311_06165.counterexample_turretPaperReachSet`,
  `Papers.arxiv_2311_06165.counterexample_proposition1_fig4b`,
  `Papers.arxiv_2311_06165.counterexample_proposition1_axis`,
  `Papers.arxiv_2311_06165.counterexample_proposition1_exterior`.
- `Papers.arxiv_2311_06165.turret_max_turn_rate_optimal`,
  `Papers.arxiv_2311_06165.turret_full_speed_minimal_time`,
  `Papers.arxiv_2311_06165.turretEZSet_iff_axis_or_exit_of_exit_maximizes`,
  `Papers.arxiv_2311_06165.turretEZSet_eq_exit_iff_of_exit_maximizes`,
  `Papers.arxiv_2311_06165.turretEZSet_iff_exit_bangOff_of_exit_maximizes`,
  `Papers.arxiv_2311_06165.turretEZSet_aligned_exit_limiting`,
  `Papers.arxiv_2311_06165.strictMonoOn_turretExitObjective_nonneg`,
  `Papers.arxiv_2311_06165.turretEZSet_oppositeSide_exit_limiting`.

## Source correspondence

* `main.tex` (`arXiv:2311.06165v1`, Section 3):
  - `\label{eq:f_turret}`: `turret_const_admissible`, `turret_angle_dist_le_of_admissible`,
    `exists_turret_admissible_reach`, `agent_pos_eq_of_admissible`, `agent_const_admissible`.
  - `\label{eq:T_reachability}`: `counterexample_turretPaperReachSet`.
  - Lines 414–415 (unbounded head-on corridor): `mem_turretEZSet_of_headOn_corridor`,
    `mem_turretEZSet_of_headOn_axis`, `notMem_turretEZSet_of_past_exit_or_outside_strip`.
  - `\label{eq:γrange}` (lines 417–431): `mem_turretExitAngleRange_iff_mod_rightHalf`.
  - Proposition 1 (lines 433–435) and Fig. 4b (lines 437–449):
    `counterexample_proposition1_fig4b`, `counterexample_proposition1_axis`,
    `counterexample_proposition1_exterior`, `turret_max_turn_rate_optimal`,
    `turret_full_speed_minimal_time`, `turretEZSet_eq_exit_iff_of_exit_maximizes`,
    `turretEZSet_iff_exit_bangOff_of_exit_maximizes`, `turretEZSet_aligned_exit_limiting`,
    `strictMonoOn_turretExitObjective_nonneg`, `turretEZSet_oppositeSide_exit_limiting`.

## Formalization Notes

* `\label{eq:T_reachability}` prints `(x - x_T)^2 + (y - y_T)^2 ≤ R` rather than `≤ R^2`
  (`counterexample_turretPaperReachSet`).
* Proposition 1 (lines 433–435) asserts unconditionally that the most limiting scenario occurs
  when the turret turns at maximum speed and neutralizes `A` at the right-half-circle exit of
  `turretReachSet`. Interior/entry capture can hold without exit neutralization, as witnessed by
  Fig. 4b (`counterexample_proposition1_fig4b`), head-on origin capture
  (`counterexample_proposition1_axis`), and exterior-start entry capture
  (`counterexample_proposition1_exterior`). Repair: `turret_max_turn_rate_optimal`,
  `turretEZSet_eq_exit_iff_of_exit_maximizes`, `turretEZSet_aligned_exit_limiting`, and
  `turretEZSet_oppositeSide_exit_limiting`.
-/

public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2311_06165

private lemma fin2_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]; ring

private lemma abs_toReal_coe_le_abs (x : ℝ) : |(x : Real.Angle).toReal| ≤ |x| := by
  rcases le_or_gt (|x|) Real.pi with hle | hlt
  · rcases eq_or_lt_of_le (abs_le.mp hle).1 with hneg | hgt
    · rw [← hneg]; simp
    · rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨hgt, (abs_le.mp hle).2⟩]
  · exact (Real.Angle.abs_toReal_le_pi _).trans hlt.le

private lemma angleDist_congr_right {θ₀ θ₁ θ₂ : ℝ} (h : (θ₁ : Real.Angle) = (θ₂ : Real.Angle)) :
    angleDist θ₀ θ₁ = angleDist θ₀ θ₂ := by
  rw [angleDist_apply, angleDist_apply, Real.Angle.coe_sub, h, ← Real.Angle.coe_sub]

private lemma angleDist_sub_left (θ₀ ψ_A α : ℝ) :
    angleDist (θ₀ - ψ_A) α = angleDist θ₀ (ψ_A + α) := by
  rw [angleDist_apply, angleDist_apply, show α - (θ₀ - ψ_A) = (ψ_A + α) - θ₀ by ring]

private lemma coe_angle_add_signedAngleDiff (θ₀ θ_f : ℝ) :
    ((θ₀ + signedAngleDiff θ₀ θ_f : ℝ) : Real.Angle) = (θ_f : Real.Angle) := by
  rw [signedAngleDiff_apply, Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_sub,
    add_sub_cancel]

private lemma frame_norm_sq (ψ_A : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = inner ℝ (unitVec ψ_A) w ^ 2 + EuclideanGeometry.planarCross (unitVec ψ_A) w ^ 2 := by
  have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq (unitVec ψ_A) w
  rw [norm_unitVec, one_pow, one_mul] at hlag; linarith

private lemma frame_sub_agent_step {A₀ T₀ : EuclideanSpace ℝ (Fin 2)} {ψ_A v_A t : ℝ} :
    inner ℝ (unitVec ψ_A) ((A₀ + (v_A * t) • unitVec ψ_A) - T₀) =
        inner ℝ (unitVec ψ_A) (A₀ - T₀) + v_A * t ∧
      EuclideanGeometry.planarCross (unitVec ψ_A) ((A₀ + (v_A * t) • unitVec ψ_A) - T₀) =
        EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) := by
  rw [show (A₀ + (v_A * t) • unitVec ψ_A) - T₀ = (A₀ - T₀) + (v_A * t) • unitVec ψ_A by abel]
  exact ⟨by rw [inner_add_right, inner_smul_right, inner_unitVec_eq_cos, sub_self, Real.cos_zero,
      mul_one],
    by rw [EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_self, mul_zero, add_zero]⟩

private lemma eq_dist_smul_unitVec_iff {T₀ A : EuclideanSpace ℝ (Fin 2)} {ψ_A θ : ℝ}
    (hne : A ≠ T₀) :
    A - T₀ = dist A T₀ • unitVec θ ↔
      (θ : Real.Angle) =
        ((ψ_A + Complex.arg ⟨inner ℝ (unitVec ψ_A) (A - T₀),
          EuclideanGeometry.planarCross (unitVec ψ_A) (A - T₀)⟩ : ℝ) : Real.Angle) := by
  let x := inner ℝ (unitVec ψ_A) (A - T₀)
  let y := EuclideanGeometry.planarCross (unitVec ψ_A) (A - T₀)
  let z : ℂ := ⟨x, y⟩
  have hd_pos : 0 < dist A T₀ := dist_pos.mpr hne
  have hz_norm : ‖z‖ = dist A T₀ := by
    have hsq : ‖z‖ ^ 2 = dist A T₀ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, dist_eq_norm, frame_norm_sq ψ_A (A - T₀)]
      change x * x + y * y = x ^ 2 + y ^ 2; ring
    nlinarith [norm_nonneg z, hd_pos]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm ▸ hd_pos.ne')
  have hcos_z : Real.cos z.arg = x / dist A T₀ := by simpa [z, hz_norm] using Complex.cos_arg hz_ne
  have hsin_z : Real.sin z.arg = y / dist A T₀ := by simpa [z, hz_norm] using Complex.sin_arg z
  rw [show ((θ : Real.Angle) = ((ψ_A + z.arg : ℝ) : Real.Angle) ↔
      ((θ - ψ_A : ℝ) : Real.Angle) = (z.arg : Real.Angle)) from by
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, sub_eq_iff_eq_add, add_comm]]
  constructor
  · intro hvec
    have h1 : x = dist A T₀ * Real.cos (θ - ψ_A) := by
      have hi := congrArg (inner ℝ (unitVec ψ_A)) hvec
      rwa [inner_smul_right, inner_unitVec_eq_cos, show ψ_A - θ = -(θ - ψ_A) by ring,
        Real.cos_neg] at hi
    have h2 : y = dist A T₀ * Real.sin (θ - ψ_A) := by
      have hc := congrArg (EuclideanGeometry.planarCross (unitVec ψ_A)) hvec
      rwa [EuclideanGeometry.planarCross_smul_right, planarCross_unitVec_eq_sin] at hc
    exact Real.Angle.cos_sin_inj
      (by rw [hcos_z, h1, mul_div_cancel_left₀ _ hd_pos.ne'])
      (by rw [hsin_z, h2, mul_div_cancel_left₀ _ hd_pos.ne'])
  · intro hcoe
    have hcos : Real.cos (θ - ψ_A) = x / dist A T₀ := by
      rw [← hcos_z, ← Real.Angle.cos_coe, hcoe, Real.Angle.cos_coe]
    have hsin : Real.sin (θ - ψ_A) = y / dist A T₀ := by
      rw [← hsin_z, ← Real.Angle.sin_coe, hcoe, Real.Angle.sin_coe]
    have hdec1 := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one (norm_unitVec ψ_A)
      (A - T₀)
    have hdec2 := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one (norm_unitVec ψ_A)
      (dist A T₀ • unitVec θ)
    have hc1 : inner ℝ (A - T₀) (unitVec ψ_A) = x := real_inner_comm _ _
    have hc2 : inner ℝ (A - T₀) (EuclideanGeometry.rot90 (unitVec ψ_A)) = y := by
      rw [real_inner_comm, ← EuclideanGeometry.planarCross_eq_inner_rot90]
    have hc3 : inner ℝ (dist A T₀ • unitVec θ) (unitVec ψ_A) = x := by
      rw [real_inner_comm, inner_smul_right, inner_unitVec_eq_cos,
        show ψ_A - θ = -(θ - ψ_A) by ring, Real.cos_neg, hcos, mul_div_cancel₀ _ hd_pos.ne']
    have hc4 : inner ℝ (dist A T₀ • unitVec θ) (EuclideanGeometry.rot90 (unitVec ψ_A)) = y := by
      rw [real_inner_comm, ← EuclideanGeometry.planarCross_eq_inner_rot90,
        EuclideanGeometry.planarCross_smul_right, planarCross_unitVec_eq_sin, hsin,
        mul_div_cancel₀ _ hd_pos.ne']
    rw [hc1, hc2] at hdec1; rw [hc3, hc4] at hdec2
    exact hdec1.trans hdec2.symm

/-! ### Section 1: Turret ODE Angular Reachability and Agent Kinematics -/

section TurretKinematics

/-- A constant angular rate `ω₀ ∈ Set.Icc (-ω_bar) ω_bar` defines an admissible turret process
`(fun s ↦ θ₀ + ω₀ * s, fun _ ↦ ω₀)` on `[0, t]`. -/
theorem turret_const_admissible {ω_bar t θ₀ ω₀ : ℝ} (hω : ω₀ ∈ Set.Icc (-ω_bar) ω_bar) :
    Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
      (Set.Icc (-ω_bar) ω_bar) 0 t θ₀ (fun s ↦ θ₀ + ω₀ * s) (fun _ ↦ ω₀) := by
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨by ring, (continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
      fun _ _ ↦ hω, by simp [turretDynamics_apply, intervalIntegrable_const],
      by simp [intervalIntegrable_const], ∅, fun s _ ↦ ?_⟩
  have hd : HasDerivAt (fun τ : ℝ ↦ θ₀ + ω₀ * τ) ω₀ s := by
    simpa using ((hasDerivAt_id s).const_mul ω₀).const_add θ₀
  simpa [turretDynamics_apply] using hd

/-- Any admissible constant-heading agent process on `[0, t]` (`0 ≤ t`) evolves linearly as
`A t = A₀ + (v_A * t) • unitVec ψ_A`. -/
theorem agent_pos_eq_of_admissible {v_A ψ_A t : ℝ} (ht : 0 ≤ t)
    {A₀ : EuclideanSpace ℝ (Fin 2)} {A : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hA : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_A) (fun _ _ _ ↦ 0)
      Set.univ 0 t A₀ A (fun _ ↦ ψ_A)) :
    A t = A₀ + (v_A * t) • unitVec ψ_A := by
  obtain ⟨hA0, hcont, -, -, -, F, hderiv⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hA
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (Set.uIcc_of_le ht ▸ hcont)
    (fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs
      simpa [simpleMotionRHS_apply] using hderiv s hs)
    intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, mul_comm t v_A, hA0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Constant-heading straight-line motion `fun s ↦ A₀ + (v_A * s) • unitVec ψ_A` is an admissible
agent process on `[0, t]` for `(simpleMotionRHS v_A)` with constant control `fun _ ↦ ψ_A`. -/
theorem agent_const_admissible {v_A ψ_A t : ℝ} {A₀ : EuclideanSpace ℝ (Fin 2)} :
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_A) (fun _ _ _ ↦ 0)
      Set.univ 0 t A₀ (fun s ↦ A₀ + (v_A * s) • unitVec ψ_A) (fun _ ↦ ψ_A) := by
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨by simp, (continuous_const.add
        ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn,
      fun _ _ ↦ trivial, by simp [simpleMotionRHS_apply, intervalIntegrable_const],
      by simp [intervalIntegrable_const], ∅, fun s _ ↦ ?_⟩
  have hlin : HasDerivAt (fun τ : ℝ ↦ v_A * τ) v_A s := by
    simpa using (hasDerivAt_id s).const_mul v_A
  simpa [simpleMotionRHS_apply, one_smul] using (hlin.smul_const (unitVec ψ_A)).const_add A₀

/-- **Turret angular excursion bound.** Any piecewise admissible turret
process on `[0, t]` (`0 ≤ t`) with angular speed bounded in `[-ω_bar, ω_bar]` satisfies
`|θ t - θ₀| ≤ ω_bar * t` and `angleDist θ₀ (θ t) ≤ ω_bar * t`. -/
theorem turret_angle_dist_le_of_admissible {ω_bar t θ₀ : ℝ} (ht : 0 ≤ t) {θ ω : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
      (Set.Icc (-ω_bar) ω_bar) 0 t θ₀ θ ω) :
    |θ t - θ₀| ≤ ω_bar * t ∧ angleDist θ₀ (θ t) ≤ ω_bar * t := by
  obtain ⟨h0, hcont, hctrl, hint, -, F, hderiv⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (Set.uIcc_of_le ht ▸ hcont)
    (fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs
      simpa [turretDynamics_apply] using hderiv s hs)
    (by simpa [turretDynamics_apply] using hint)
  have hbound : ∀ s ∈ Set.uIoc 0 t, ‖ω s‖ ≤ ω_bar := fun s hs ↦ by
    rw [Set.uIoc_of_le ht] at hs
    exact Real.norm_eq_abs (ω s) ▸ abs_le.mpr (hctrl s (Set.Ioc_subset_Icc_self hs))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hftc, h0, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hle
  exact ⟨hle, angleDist_apply θ₀ (θ t) ▸ (abs_toReal_coe_le_abs (θ t - θ₀)).trans hle⟩

/-- **Turret exact geodesic reachability.** If `0 ≤ t`, `0 ≤ ω_bar`, and
`angleDist θ₀ θ_f ≤ ω_bar * t`, then a constant-rate admissible turret process reaches
`(θ t : Real.Angle) = (θ_f : Real.Angle)`. -/
theorem exists_turret_admissible_reach {ω_bar t θ₀ θ_f : ℝ} (ht : 0 ≤ t) (hω : 0 ≤ ω_bar)
    (hreach : angleDist θ₀ θ_f ≤ ω_bar * t) :
    ∃ (θ ω : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
        (Set.Icc (-ω_bar) ω_bar) 0 t θ₀ θ ω ∧
      (θ t : Real.Angle) = (θ_f : Real.Angle) := by
  let ω₀ : ℝ := if t = 0 then 0 else signedAngleDiff θ₀ θ_f / t
  refine ⟨fun s ↦ θ₀ + ω₀ * s, fun _ ↦ ω₀, turret_const_admissible ?_, ?_⟩
  · by_cases ht0 : t = 0
    · simp [ω₀, ht0, hω]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      apply abs_le.mp
      simp only [ω₀, ht0, ↓reduceIte, abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
      simpa [angleDist_apply, signedAngleDiff_apply] using hreach
  · by_cases ht0 : t = 0
    · subst ht0; simp only [mul_zero, add_zero] at *
      exact (angleDist_eq_zero_iff θ₀ θ_f).mp (le_antisymm hreach (angleDist_nonneg _ _))
    · simp only [ω₀, ht0, ↓reduceIte, div_mul_cancel₀ _ ht0]
      exact coe_angle_add_signedAngleDiff θ₀ θ_f

end TurretKinematics

/-! ### Section 2: Exit Turn-Angle Range Characterization -/

section ExitAngleRange

private lemma exists_mem_Icc_pi_div_two_coe_angle_eq_iff (x : ℝ) :
    (∃ θ_f ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), (x : Real.Angle) = (θ_f : Real.Angle)) ↔
      0 ≤ Real.cos x := by
  refine ⟨fun ⟨θ_f, ⟨hl, hu⟩, heq⟩ ↦ ?_, fun hcos ↦ ⟨(x : Real.Angle).toReal, ?_,
    (Real.Angle.coe_toReal _).symm⟩⟩
  · rw [← Real.Angle.cos_coe, heq, Real.Angle.cos_coe]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, hu⟩
  · have hcos_ang : 0 ≤ Real.Angle.cos (x : Real.Angle) := by simpa [Real.Angle.cos_coe] using hcos
    have habs := Real.Angle.cos_nonneg_iff_abs_toReal_le_pi_div_two.mp hcos_ang
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩

private lemma mem_Ioo_pi_div_two_of_cos_pos {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioc (-Real.pi) Real.pi) (hcos : 0 < Real.cos θ₀) :
    θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp at hcos
    · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ₀) (by linarith)
        (by linarith [hθ₀.1, Real.pi_pos])
      rw [Real.cos_neg] at hneg; linarith
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp at hcos
    · linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [hθ₀.2, Real.pi_pos])]

private lemma mem_Ioo_of_cos_neg_sin_pos {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioc (-Real.pi) Real.pi) (hcos : Real.cos θ₀ < 0) (hsin : 0 < Real.sin θ₀) :
    θ₀ ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have hpos : 0 < θ₀ := by
    by_contra hle; push Not at hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hθ₀.1.le]
  refine ⟨?_, lt_of_le_of_ne hθ₀.2 fun h ↦ by simp [h] at hsin⟩
  by_contra hle; push Not at hle
  linarith [Real.cos_nonneg_of_mem_Icc (x := θ₀) ⟨by linarith [Real.pi_pos], hle⟩]

private lemma mem_Ioo_of_cos_neg_sin_neg {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioc (-Real.pi) Real.pi) (hcos : Real.cos θ₀ < 0) (hsin : Real.sin θ₀ < 0) :
    θ₀ ∈ Set.Ioo (-Real.pi) (-(Real.pi / 2)) := by
  have hneg : θ₀ < 0 := by
    by_contra hle; push Not at hle
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hle hθ₀.2]
  refine ⟨hθ₀.1, ?_⟩; by_contra hle; push Not at hle
  linarith [Real.cos_nonneg_of_mem_Icc (x := θ₀) ⟨hle, by linarith [Real.pi_pos]⟩]

private lemma cos_nonneg_iff_on_three_pi_div_two {u : ℝ}
    (hu : u ∈ Set.Ioo (-(3 * Real.pi / 2)) (3 * Real.pi / 2)) :
    0 ≤ Real.cos u ↔ u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨fun hcos ↦ ⟨?_, ?_⟩, Real.cos_nonneg_of_mem_Icc⟩
  · by_contra hlt; push Not at hlt
    have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -u) (by linarith) (by linarith [hu.1])
    rw [Real.cos_neg] at hneg; linarith
  · by_contra hlt; push Not at hlt
    linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [hu.2])]

private lemma cos_nonneg_iff_on_upper_two_pi {u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (2 * Real.pi)) :
    0 ≤ Real.cos u ↔ u ≤ Real.pi / 2 ∨ 3 * Real.pi / 2 ≤ u := by
  refine ⟨fun hcos ↦ ?_, fun h ↦ h.elim (fun hle ↦ Real.cos_nonneg_of_mem_Icc ⟨hu.1.le, hle⟩)
    fun hge ↦ Real.cos_sub_two_pi u ▸ Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hu.2]⟩⟩
  by_contra hnot; push Not at hnot
  linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hnot.1 (by linarith [hnot.2])]

private lemma cos_nonneg_iff_on_lower_two_pi {u : ℝ}
    (hu : u ∈ Set.Ioo (-(2 * Real.pi)) (Real.pi / 2)) :
    0 ≤ Real.cos u ↔ u ≤ -(3 * Real.pi / 2) ∨ -(Real.pi / 2) ≤ u := by
  rw [← Real.cos_neg u, cos_nonneg_iff_on_upper_two_pi ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ .inr (by linarith)) (fun h1 ↦ .inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ .inr (by linarith)) (fun h1 ↦ .inl (by linarith))⟩

/-- **Exit turn-angle range characterization.** For `θ₀ ∈ (-π, π]` away
from the vertical axes `±π / 2` and the negative real axis `π`, a turn angle `γ ∈ [-π, π]` lies in
`turretExitAngleRange θ₀` if and only if `θ₀ + γ` is congruent modulo `2 * π` to some
`θ_f ∈ [-π / 2, π / 2]`. -/
theorem mem_turretExitAngleRange_iff_mod_rightHalf {θ₀ γ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcos : Real.cos θ₀ ≠ 0) (hsin : Real.cos θ₀ < 0 → Real.sin θ₀ ≠ 0)
    (hγ : γ ∈ Set.Icc (-Real.pi) Real.pi) :
    γ ∈ turretExitAngleRange θ₀ ↔
      ∃ θ_f ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
        ((θ₀ + γ : ℝ) : Real.Angle) = (θ_f : Real.Angle) := by
  rw [exists_mem_Icc_pi_div_two_coe_angle_eq_iff, mem_turretExitAngleRange_iff]
  rcases lt_or_gt_of_ne hcos with hcos_lt | hcos_gt
  · rcases lt_or_gt_of_ne (hsin hcos_lt) with hsin_lt | hsin_gt
    · have hθ_int := mem_Ioo_of_cos_neg_sin_neg hθ₀ hcos_lt hsin_lt
      simp only [not_lt.mpr hcos_lt.le, false_and, not_lt.mpr hsin_lt.le, hcos_lt, hsin_lt,
        true_and, false_or, Set.mem_Icc, hγ.1, hγ.2, and_true]
      rw [cos_nonneg_iff_on_lower_two_pi ⟨by linarith [hθ_int.1, hγ.1],
        by linarith [hθ_int.2, hγ.2]⟩]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ .inl (by linarith)) (fun h1 ↦ .inr (by linarith)),
        fun h ↦ h.elim (fun h1 ↦ .inl (by linarith)) (fun h1 ↦ .inr (by linarith))⟩
    · have hθ_int := mem_Ioo_of_cos_neg_sin_pos hθ₀ hcos_lt hsin_gt
      simp only [not_lt.mpr hcos_lt.le, false_and, hcos_lt, hsin_gt, true_and,
        not_lt.mpr hsin_gt.le, and_false, or_false, false_or, Set.mem_Icc, hγ.1, hγ.2, and_true]
      rw [cos_nonneg_iff_on_upper_two_pi ⟨by linarith [hθ_int.1, hγ.1],
        by linarith [hθ_int.2, hγ.2]⟩]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ .inl (by linarith)) (fun h1 ↦ .inr (by linarith)),
        fun h ↦ h.elim (fun h1 ↦ .inl (by linarith)) (fun h1 ↦ .inr (by linarith))⟩
  · have hθ_int := mem_Ioo_pi_div_two_of_cos_pos hθ₀ hcos_gt
    simp only [hcos_gt, true_and, not_lt.mpr hcos_gt.le, false_and, or_false, Set.mem_Icc]
    rw [cos_nonneg_iff_on_three_pi_div_two ⟨by linarith [hθ_int.1, hγ.1],
      by linarith [hθ_int.2, hγ.2]⟩, Set.mem_Icc]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;>
        exact ⟨by linarith [hθ_int.1, hθ_int.2], by linarith [hθ_int.1, hθ_int.2]⟩
    · exact (le_or_gt γ 0).elim (fun hle ↦ .inl ⟨by linarith, hle⟩)
        fun hgt ↦ .inr ⟨hgt.le, by linarith⟩

end ExitAngleRange

/-! ### Section 3: Complete Chord-Intercept Characterization of `turretEZSet` -/

section TurretEZCharacterization

/-- **Exact chord-intercept characterization of `turretEZSet`.** With `0 < ω_bar`, `0 < v_A`, and
`0 ≤ R`, `A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A` holds if and only if
`|planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R` and there exists a chord coordinate `x_f` in
`[max x₀ (-√(R² - y₀²)), √(R² - y₀²)]` (where `x₀ = inner ℝ (unitVec ψ_A) (A₀ - T₀)` and
`y₀ = planarCross (unitVec ψ_A) (A₀ - T₀)`) such that either `(x_f, y₀) = (0, 0)` or
`0 < x_f² + y₀²` and `(v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_f, y₀⟩) ≤ x_f - x₀`. -/
theorem mem_turretEZSet_iff_exists_chord_intercept
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 ≤ R) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ↔
      |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R ∧
        ∃ x_f ∈ Set.Icc
            (max (inner ℝ (unitVec ψ_A) (A₀ - T₀))
              (-Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2)))
            (Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2)),
          (x_f = 0 ∧ EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) = 0) ∨
            (0 < x_f ^ 2 + EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2 ∧
              (v_A / ω_bar) * angleDist (θ₀ - ψ_A)
                (Complex.arg ⟨x_f, EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩) ≤
                x_f - inner ℝ (unitVec ψ_A) (A₀ - T₀)) := by
  set x₀ := inner ℝ (unitVec ψ_A) (A₀ - T₀)
  set y₀ := EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)
  constructor
  · intro hmem
    rw [mem_turretEZSet_iff, mem_turretEZ_iff, mem_engagementZone_iff] at hmem
    obtain ⟨t, ht0, -, θ, ω, A, hT, hA, hneut⟩ := hmem
    rw [mem_turretNeutralization_iff] at hneut; dsimp only at hneut
    rw [agent_pos_eq_of_admissible ht0 hA] at hneut
    let x_f := x₀ + v_A * t
    have hframe := frame_sub_agent_step (A₀ := A₀) (T₀ := T₀) (ψ_A := ψ_A) (v_A := v_A) (t := t)
    have hdist_sq : dist (A₀ + (v_A * t) • unitVec ψ_A) T₀ ^ 2 = x_f ^ 2 + y₀ ^ 2 := by
      rw [dist_eq_norm, frame_norm_sq ψ_A, hframe.1, hframe.2]
    have hsq_le : x_f ^ 2 + y₀ ^ 2 ≤ R ^ 2 := hdist_sq ▸ (sq_le_sq₀ dist_nonneg hR).mpr hneut.1
    have hy : |y₀| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg x_f]) hR)
    have hx_abs : |x_f| ≤ Real.sqrt (R ^ 2 - y₀ ^ 2) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    refine ⟨hy, x_f, ⟨max_le (by linarith [mul_nonneg hv.le ht0]) (abs_le.mp hx_abs).1,
      (abs_le.mp hx_abs).2⟩, ?_⟩
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg x_f) (sq_nonneg y₀)) with hzero | hpos
    · exact .inl ⟨by nlinarith [sq_nonneg x_f, sq_nonneg y₀],
        by nlinarith [sq_nonneg x_f, sq_nonneg y₀]⟩
    · refine .inr ⟨hpos, ?_⟩
      have hne : A₀ + (v_A * t) • unitVec ψ_A ≠ T₀ := fun heq ↦ by
        have h0 : dist (A₀ + (v_A * t) • unitVec ψ_A) T₀ ^ 2 = 0 := by simp [heq]
        linarith
      have hθ : (θ t : Real.Angle) = ((ψ_A + Complex.arg ⟨x_f, y₀⟩ : ℝ) : Real.Angle) := by
        have h1 := (eq_dist_smul_unitVec_iff (ψ_A := ψ_A) hne).mp hneut.2
        rwa [hframe.1, hframe.2] at h1
      have hdist_ang := (turret_angle_dist_le_of_admissible ht0 hT).2
      rw [angleDist_congr_right hθ, ← angleDist_sub_left] at hdist_ang
      have hmul := mul_le_mul_of_nonneg_left hdist_ang (div_pos hv hω).le
      have hcancel : (v_A / ω_bar) * (ω_bar * t) = x_f - x₀ := by
        rw [show x_f - x₀ = v_A * t by ring]; field_simp [hω.ne']
      exact hmul.trans_eq hcancel
  · rintro ⟨hy, x_f, ⟨hmin, hmax⟩, hcase⟩
    have hx₀_le : x₀ ≤ x_f := (le_max_left _ _).trans hmin
    have hx_abs : |x_f| ≤ Real.sqrt (R ^ 2 - y₀ ^ 2) :=
      abs_le.mpr ⟨(le_max_right _ _).trans hmin, hmax⟩
    have hy_sq : y₀ ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y₀]; exact (sq_le_sq₀ (abs_nonneg y₀) hR).mpr hy
    have hx_sq : x_f ^ 2 ≤ R ^ 2 - y₀ ^ 2 := by
      have hsq := (sq_le_sq₀ (abs_nonneg x_f) (Real.sqrt_nonneg (R ^ 2 - y₀ ^ 2))).mpr hx_abs
      rwa [sq_abs, Real.sq_sqrt (sub_nonneg.mpr hy_sq)] at hsq
    let t : ℝ := (x_f - x₀) / v_A
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx₀_le) hv.le
    have hframe := frame_sub_agent_step (A₀ := A₀) (T₀ := T₀) (ψ_A := ψ_A) (v_A := v_A) (t := t)
    have hxf_eq : x₀ + v_A * t = x_f := by linarith [mul_div_cancel₀ (x_f - x₀) hv.ne']
    have hdist_sq : dist (A₀ + (v_A * t) • unitVec ψ_A) T₀ ^ 2 = x_f ^ 2 + y₀ ^ 2 := by
      rw [dist_eq_norm, frame_norm_sq ψ_A, hframe.1, hframe.2, hxf_eq]
    have hdist_le : dist (A₀ + (v_A * t) • unitVec ψ_A) T₀ ≤ R := by
      rw [← sq_le_sq₀ dist_nonneg hR, hdist_sq]; linarith
    rw [mem_turretEZSet_iff, mem_turretEZ_iff, mem_engagementZone_iff]
    rcases hcase with ⟨rfl, hy0⟩ | ⟨hpos, hineq⟩
    · refine ⟨t, ht0, trivial, fun s ↦ θ₀ + 0 * s, fun _ ↦ 0,
        fun s ↦ A₀ + (v_A * s) • unitVec ψ_A,
        turret_const_admissible ⟨by linarith [hω.le], hω.le⟩, agent_const_admissible, ?_⟩
      rw [mem_turretNeutralization_iff]; dsimp only
      have hzero_vec : A₀ + (v_A * t) • unitVec ψ_A - T₀ = 0 := by
        have hsq0 : ‖(A₀ + (v_A * t) • unitVec ψ_A) - T₀‖ ^ 2 = 0 := by
          rw [← dist_eq_norm, hdist_sq, hy0]; norm_num
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((A₀ + (v_A * t) • unitVec ψ_A) - T₀)])
      refine ⟨hdist_le, ?_⟩; rw [dist_eq_norm, hzero_vec, norm_zero, zero_smul]
    · let θ_f : ℝ := ψ_A + Complex.arg ⟨x_f, y₀⟩
      have hreach : angleDist θ₀ θ_f ≤ ω_bar * t := by
        rw [← angleDist_sub_left]
        have hdiv := mul_le_mul_of_nonneg_left hineq (div_pos hω hv).le
        have hl : (ω_bar / v_A) * ((v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_f, y₀⟩)) =
            angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_f, y₀⟩) := by field_simp [hω.ne', hv.ne']
        have hr : (ω_bar / v_A) * (x_f - x₀) = ω_bar * t := by simp only [t]; field_simp [hv.ne']
        exact hl ▸ hr ▸ hdiv
      obtain ⟨θ, ω, hT, hθ⟩ := exists_turret_admissible_reach ht0 hω.le hreach
      refine ⟨t, ht0, trivial, θ, ω, fun s ↦ A₀ + (v_A * s) • unitVec ψ_A, hT,
        agent_const_admissible, ?_⟩
      rw [mem_turretNeutralization_iff]; dsimp only
      have hne : A₀ + (v_A * t) • unitVec ψ_A ≠ T₀ := fun heq ↦ by
        have h0 : dist (A₀ + (v_A * t) • unitVec ψ_A) T₀ ^ 2 = 0 := by simp [heq]
        linarith
      refine ⟨hdist_le, (eq_dist_smul_unitVec_iff (ψ_A := ψ_A) hne).mpr ?_⟩
      rw [hframe.1, hframe.2]
      have hxf' : inner ℝ (unitVec ψ_A) (A₀ - T₀) + v_A * t = x_f := hxf_eq
      rw [hxf']; exact hθ

/-- **Unbounded head-on corridor inside `turretEZSet`.** Whenever `0 < ω_bar`, `0 < v_A`, `0 ≤ R`,
`|y₀| ≤ R`, and `x₀ ≤ √(R² - y₀²) - (v_A / ω_bar) * π`, the initial position `A₀` belongs to
`turretEZSet T₀ θ₀ ω_bar v_A R ψ_A` regardless of initial distance from `T₀`. -/
theorem mem_turretEZSet_of_headOn_corridor
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 ≤ R)
    (hy : |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R)
    (hx : inner ℝ (unitVec ψ_A) (A₀ - T₀) ≤
      Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2) -
        (v_A / ω_bar) * Real.pi) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A := by
  set x₀ := inner ℝ (unitVec ψ_A) (A₀ - T₀)
  set y₀ := EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)
  let x_f := Real.sqrt (R ^ 2 - y₀ ^ 2)
  have hpi : 0 ≤ (v_A / ω_bar) * Real.pi := mul_nonneg (div_pos hv hω).le Real.pi_pos.le
  rw [mem_turretEZSet_iff_exists_chord_intercept hω hv hR]
  refine ⟨hy, x_f, ⟨max_le (by linarith) (by linarith [Real.sqrt_nonneg (R ^ 2 - y₀ ^ 2)]),
    le_rfl⟩, ?_⟩
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg x_f) (sq_nonneg y₀)) with hzero | hpos
  · exact .inl ⟨by nlinarith [sq_nonneg x_f, sq_nonneg y₀],
      by nlinarith [sq_nonneg x_f, sq_nonneg y₀]⟩
  · exact .inr ⟨hpos, (mul_le_mul_of_nonneg_left (angleDist_le_pi _ _) (div_pos hv hω).le).trans
      (by linarith)⟩

/-- **Unbounded zero-cross-track head-on ray inside `turretEZSet` (lines 414–415).** If the Agent
lies directly on or behind the turret along its heading (`y₀ = 0` and `x₀ ≤ 0`) with `0 < ω_bar`,
`0 < v_A`, and `0 ≤ R`, then `A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A` regardless of `x₀` or `θ₀`. -/
theorem mem_turretEZSet_of_headOn_axis
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 ≤ R)
    (hy : EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) = 0)
    (hx : inner ℝ (unitVec ψ_A) (A₀ - T₀) ≤ 0) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A := by
  rw [mem_turretEZSet_iff_exists_chord_intercept hω hv hR]
  have hyR : |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R := by simpa [hy] using hR
  have hsqrt :
      Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2) = R := by
    rw [hy, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hR]
  refine ⟨hyR, 0, ⟨max_le hx ?_, ?_⟩, .inl ⟨rfl, hy⟩⟩ <;> linarith

/-- **Outside-strip and past-exit exclusion from `turretEZSet`.** Under `0 ≤ v_A` and `0 ≤ R`,
if `R < |y₀|` or `√(R² - y₀²) < x₀`, then `A₀ ∉ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A`. -/
theorem notMem_turretEZSet_of_past_exit_or_outside_strip
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hv : 0 ≤ v_A) (hR : 0 ≤ R)
    (hout : R < |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ∨
      Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2) <
        inner ℝ (unitVec ψ_A) (A₀ - T₀)) :
    A₀ ∉ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A := by
  rw [mem_turretEZSet_iff, mem_turretEZ_iff, mem_engagementZone_iff]
  rintro ⟨t, ht0, -, θ, ω, A, -, hA, hneut⟩
  rw [mem_turretNeutralization_iff] at hneut; dsimp only at hneut
  rw [agent_pos_eq_of_admissible ht0 hA] at hneut
  have hframe := frame_sub_agent_step (A₀ := A₀) (T₀ := T₀) (ψ_A := ψ_A) (v_A := v_A) (t := t)
  have hdist_sq : dist (A₀ + (v_A * t) • unitVec ψ_A) T₀ ^ 2 =
      (inner ℝ (unitVec ψ_A) (A₀ - T₀) + v_A * t) ^ 2 +
        EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2 := by
    rw [dist_eq_norm, frame_norm_sq ψ_A, hframe.1, hframe.2]
  have hsq_le : (inner ℝ (unitVec ψ_A) (A₀ - T₀) + v_A * t) ^ 2 +
      EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2 ≤ R ^ 2 :=
    hdist_sq ▸ (sq_le_sq₀ dist_nonneg hR).mpr hneut.1
  rcases hout with hy_gt | hx_gt
  · have hy_sq : EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2 ≤ R ^ 2 := by
      linarith [sq_nonneg (inner ℝ (unitVec ψ_A) (A₀ - T₀) + v_A * t)]
    linarith [abs_le.mpr (abs_le_of_sq_le_sq' hy_sq hR)]
  · have hle_sq : |inner ℝ (unitVec ψ_A) (A₀ - T₀) + v_A * t| ^ 2 ≤
        R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2 := by
      rw [sq_abs]; linarith
    linarith [(le_abs_self _).trans (Real.le_sqrt_of_sq_le hle_sq), mul_nonneg hv ht0]

end TurretEZCharacterization

/-! ### Section 4: Counterexamples for Source Discrepancies -/

section Counterexamples

private lemma mem_turretEZSet_of_zero_rate {T₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {θ₀ ω_bar v_A R ψ_A t₀ r₀ : ℝ} (ht₀ : 0 ≤ t₀) (hω : 0 ≤ ω_bar)
    (hr₀ : dist (A₀ + (v_A * t₀) • unitVec ψ_A) T₀ = r₀) (hR : r₀ ≤ R)
    (hvec : A₀ + (v_A * t₀) • unitVec ψ_A - T₀ = r₀ • unitVec θ₀) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A := by
  rw [mem_turretEZSet_iff, mem_turretEZ_iff, mem_engagementZone_iff]
  refine ⟨t₀, ht₀, trivial, fun s ↦ θ₀ + 0 * s, fun _ ↦ 0, fun s ↦ A₀ + (v_A * s) • unitVec ψ_A,
    turret_const_admissible ⟨neg_nonpos.mpr hω, hω⟩, agent_const_admissible, ?_⟩
  rw [mem_turretNeutralization_iff]; dsimp only
  exact ⟨hr₀.le.trans hR, by simpa [hr₀] using hvec⟩

private lemma not_neutralized_at_exit_of_angleDist_lt
    {T₀ A_exit : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar R t_exit θ_exit : ℝ}
    (ht : 0 ≤ t_exit) (hdist : dist A_exit T₀ = R) (hR : 0 < R)
    (hvec : A_exit - T₀ = R • unitVec θ_exit) (hlt : ω_bar * t_exit < angleDist θ₀ θ_exit) :
    ∀ (θ ω : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
        (Set.Icc (-ω_bar) ω_bar) 0 t_exit θ₀ θ ω →
      (θ t_exit, A_exit) ∉ turretNeutralization T₀ R := by
  intro θ ω hadm hneut
  rw [mem_turretNeutralization_iff] at hneut; dsimp only at hneut
  have h2 := hneut.2; rw [hdist] at h2
  have hcoe := (unitVec_eq_iff _ _).mp ((smul_right_inj hR.ne').mp (h2.symm.trans hvec))
  have hle := (turret_angle_dist_le_of_admissible ht hadm).2
  rw [angleDist_congr_right hcoe] at hle; linarith

/-- **Counterexample to `\label{eq:T_reachability}` (`turretPaperReachSet`).** For `T₀ = 0`,
`R = 2`, the point `x = (2, 0)` lies at distance `2 ≤ R` inside `turretReachSet T₀ 2`, yet
fails the unsquared source inequality `(x 0 - T₀ 0) ^ 2 + (x 1 - T₀ 1) ^ 2 ≤ R`. -/
theorem counterexample_turretPaperReachSet :
    let T₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    dist x T₀ = 2 ∧ x ∈ turretReachSet T₀ 2 ∧ x ∉ turretPaperReachSet T₀ 2 := by
  intro T₀ x
  refine ⟨?_, by rw [mem_turretReachSet_iff]; norm_num [x, T₀],
    by rw [mem_turretPaperReachSet_iff]; norm_num [x, T₀]⟩
  have hsq : dist x T₀ ^ 2 = 2 ^ 2 := by rw [fin2_dist_sq]; norm_num [x, T₀]
  nlinarith [dist_nonneg (x := x) (y := T₀)]

/-- **Counterexample to Proposition 1 (lines 433–435) under exact Fig. 4b parameters.** For
`T₀ = 0`, `θ₀ = 5 * π / 6`, `ω_bar = 1`, `v_A = 1 / 2`, `R = 1`, `ψ_A = 0`, and
`A₀ = (-1 / 5, 1 / 10)`:
(a) `A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A` (neutralized on the initial beam at `x_f = -√3 / 10`),
yet (b) at the exit time `t_exit = (√(1 - (1 / 10)^2) - (-1 / 5)) / (1 / 2)`, `dist A_exit T₀ = R`
and no admissible turret process neutralizes `A` at `t_exit`. -/
theorem counterexample_proposition1_fig4b :
    let T₀ : EuclideanSpace ℝ (Fin 2) := 0
    let θ₀ : ℝ := 5 * Real.pi / 6
    let ω_bar : ℝ := 1
    let v_A : ℝ := 1 / 2
    let R : ℝ := 1
    let ψ_A : ℝ := 0
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 5, 1 / 10]
    let t_exit : ℝ := (Real.sqrt (1 - (1 / 10) ^ 2) - (-1 / 5)) / v_A
    let A_exit : EuclideanSpace ℝ (Fin 2) := A₀ + (v_A * t_exit) • unitVec ψ_A
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ∧
      dist A_exit T₀ = R ∧
      (∀ (θ ω : ℝ → ℝ),
        Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
          (Set.Icc (-ω_bar) ω_bar) 0 t_exit θ₀ θ ω →
        (θ t_exit, A_exit) ∉ turretNeutralization T₀ R) := by
  intro T₀ θ₀ ω_bar v_A R ψ_A A₀ t_exit A_exit
  have hcos56 : Real.cos θ₀ = -Real.sqrt 3 / 2 := by
    rw [show θ₀ = Real.pi - Real.pi / 6 by simp only [θ₀]; ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]; ring
  have hsin56 : Real.sin θ₀ = 1 / 2 := by
    rw [show θ₀ = Real.pi - Real.pi / 6 by simp only [θ₀]; ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h99_nonneg : (0 : ℝ) ≤ 1 - (1 / 10 : ℝ) ^ 2 := by norm_num
  have hA_exit_coord : A_exit = WithLp.toLp 2 ![Real.sqrt (1 - (1 / 10) ^ 2), 1 / 10] := by
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_apply_zero, Real.cos_zero,
        mul_one, A_exit, A₀, t_exit, v_A, ψ_A, Fin.zero_eta, Matrix.cons_val_zero]; ring
    · simp [A_exit, A₀, ψ_A]
  have hdist_exit : dist A_exit T₀ = R := by
    have hsq : dist A_exit T₀ ^ 2 = R ^ 2 := by
      rw [fin2_dist_sq, hA_exit_coord]
      simp only [T₀, PiLp.zero_apply, sub_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.sq_sqrt h99_nonneg]; norm_num [R]
    nlinarith [dist_nonneg (x := A_exit) (y := T₀)]
  refine ⟨?_, hdist_exit, ?_⟩
  · let t₀ : ℝ := (1 / 5 - Real.sqrt 3 / 10) / v_A
    have hA0 : A₀ + (v_A * t₀) • unitVec ψ_A = WithLp.toLp 2 ![-Real.sqrt 3 / 10, 1 / 10] := by
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_apply_zero, Real.cos_zero,
          mul_one, A₀, t₀, v_A, ψ_A, Fin.zero_eta, Matrix.cons_val_zero]; ring
      · simp [A₀, ψ_A]
    have hd0 : dist (A₀ + (v_A * t₀) • unitVec ψ_A) T₀ = 1 / 5 := by
      have hsq : dist (A₀ + (v_A * t₀) • unitVec ψ_A) T₀ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
        rw [fin2_dist_sq, hA0]
        simp only [T₀, PiLp.zero_apply, sub_zero, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      nlinarith [dist_nonneg (x := A₀ + (v_A * t₀) • unitVec ψ_A) (y := T₀)]
    refine mem_turretEZSet_of_zero_rate (div_nonneg (by linarith) (by norm_num [v_A]))
      (by norm_num [ω_bar]) hd0 (by norm_num [R]) ?_
    rw [hA0]; ext i; fin_cases i <;> [simp [T₀, hcos56]; simp [T₀, hsin56]] <;> ring
  · let α := Real.arcsin (1 / 10)
    have hα_nonneg : 0 ≤ α := Real.arcsin_nonneg.mpr (by norm_num)
    have hα_lt : α < 1 / 5 :=
      (Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_gt_three]⟩).mpr
        (by linarith [Real.sin_gt_sub_cube (x := (1 / 5 : ℝ)) (by norm_num)])
    have hθ_gt : (261 / 100 : ℝ) < θ₀ := by simp only [θ₀]; linarith [Real.pi_gt_d2]
    have hθ_le : θ₀ ≤ Real.pi := by simp only [θ₀]; linarith [Real.pi_pos]
    have hang : angleDist θ₀ α = θ₀ - α := by
      rw [angleDist_apply, show α - θ₀ = -(θ₀ - α) by ring, Real.Angle.coe_neg,
        Real.Angle.abs_toReal_neg, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
          ⟨by linarith [Real.pi_pos], by linarith⟩, abs_of_nonneg (by linarith)]
    have hsqrt99_lt : Real.sqrt (1 - (1 / 10) ^ 2) < 1 := by
      have hsq : Real.sqrt (1 - (1 / 10) ^ 2) ^ 2 < 1 ^ 2 := by
        rw [Real.sq_sqrt h99_nonneg]; norm_num
      nlinarith [Real.sqrt_nonneg (1 - (1 / 10 : ℝ) ^ 2)]
    have hsin_α : Real.sin α = 1 / 10 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos_α : Real.cos α = Real.sqrt (1 - (1 / 10) ^ 2) := Real.cos_arcsin (1 / 10)
    have hvec : A_exit - T₀ = R • unitVec α := by
      rw [hA_exit_coord]; ext i; fin_cases i <;> simp [T₀, R, hcos_α, hsin_α]
    have hlt : ω_bar * t_exit < angleDist θ₀ α := by
      rw [hang]
      have hupper : ω_bar * t_exit < 12 / 5 := by simp only [ω_bar, t_exit, v_A]; linarith
      linarith
    exact not_neutralized_at_exit_of_angleDist_lt
      (div_nonneg (by linarith [Real.sqrt_nonneg (1 - (1 / 10 : ℝ) ^ 2)]) (by norm_num [v_A]))
      hdist_exit (by norm_num [R]) hvec hlt

/-- **Counterexample to Proposition 1 (lines 433–435) on the head-on axis.** For `T₀ = 0`,
`θ₀ = π`, `ω_bar = 1`, `v_A = 1 / 2`, `R = 1`, `ψ_A = 0`, and `A₀ = (-1 / 2, 0)`, `A₀` lies in
`turretEZSet` (captured immediately at `t = 0`), yet at `t_exit = 3` (exit at `(1, 0)`), no
admissible turret process can neutralize `A` at `t_exit`. -/
theorem counterexample_proposition1_axis :
    let T₀ : EuclideanSpace ℝ (Fin 2) := 0
    let θ₀ : ℝ := Real.pi
    let ω_bar : ℝ := 1
    let v_A : ℝ := 1 / 2
    let R : ℝ := 1
    let ψ_A : ℝ := 0
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
    let t_exit : ℝ := 3
    let A_exit : EuclideanSpace ℝ (Fin 2) := A₀ + (v_A * t_exit) • unitVec ψ_A
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ∧
      A_exit = WithLp.toLp 2 ![1, 0] ∧ dist A_exit T₀ = R ∧
      (∀ θ ω, Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
        (Set.Icc (-ω_bar) ω_bar) 0 t_exit θ₀ θ ω →
        (θ t_exit, A_exit) ∉ turretNeutralization T₀ R) := by
  intro T₀ θ₀ ω_bar v_A R ψ_A A₀ t_exit A_exit
  have hA_exit : A_exit = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> [simp [A_exit, A₀, v_A, t_exit, ψ_A]; simp [A_exit, A₀, ψ_A]]
    norm_num
  have hdist_exit : dist A_exit T₀ = R := by
    have hsq : dist A_exit T₀ ^ 2 = R ^ 2 := by rw [fin2_dist_sq, hA_exit]; norm_num [T₀, R]
    nlinarith [dist_nonneg (x := A_exit) (y := T₀)]
  refine ⟨?_, hA_exit, hdist_exit, ?_⟩
  · apply mem_turretEZSet_of_headOn_axis (by norm_num [ω_bar]) (by norm_num [v_A])
      (by norm_num [R])
    · rw [EuclideanGeometry.planarCross_def]; simp [A₀, T₀, ψ_A]
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, A₀, T₀, ψ_A]; norm_num
  · have hvec : A_exit - T₀ = R • unitVec 0 := by
      rw [hA_exit]; ext i; fin_cases i <;> simp [T₀, R]
    have hang : angleDist θ₀ 0 = Real.pi := by
      rw [angleDist_apply, zero_sub, Real.Angle.coe_neg, Real.Angle.abs_toReal_neg]; simp [θ₀]
    exact not_neutralized_at_exit_of_angleDist_lt (by norm_num [t_exit]) hdist_exit
      (by norm_num [R]) hvec (by rw [hang]; simp only [ω_bar, t_exit]; linarith [Real.pi_gt_three])

/-- **Counterexample to Proposition 1 (lines 433–435) starting strictly outside `turretReachSet`.**
For `T₀ = 0`, `θ₀ = 5 * π / 6`, `ω_bar = 1`, `v_A = 3 / 2`, `R = 1`, `ψ_A = 0`, and
`A₀ = (-19 / 20, 1 / 2)`, we have `R < dist A₀ T₀` and `A₀ ∈ turretEZSet`, yet at exit time
`t_exit = (√(1 - (1 / 2)^2) - (-19 / 20)) / (3 / 2)`, no admissible turret process neutralizes `A`
at `t_exit`. -/
theorem counterexample_proposition1_exterior :
    let T₀ : EuclideanSpace ℝ (Fin 2) := 0
    let θ₀ : ℝ := 5 * Real.pi / 6
    let ω_bar : ℝ := 1
    let v_A : ℝ := 3 / 2
    let R : ℝ := 1
    let ψ_A : ℝ := 0
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-19 / 20, 1 / 2]
    let t_exit : ℝ := (Real.sqrt (1 - (1 / 2) ^ 2) - (-19 / 20)) / v_A
    let A_exit : EuclideanSpace ℝ (Fin 2) := A₀ + (v_A * t_exit) • unitVec ψ_A
    R < dist A₀ T₀ ∧ A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ∧ dist A_exit T₀ = R ∧
      (∀ θ ω, Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
        (Set.Icc (-ω_bar) ω_bar) 0 t_exit θ₀ θ ω →
        (θ t_exit, A_exit) ∉ turretNeutralization T₀ R) := by
  intro T₀ θ₀ ω_bar v_A R ψ_A A₀ t_exit A_exit
  have hcos56 : Real.cos θ₀ = -Real.sqrt 3 / 2 := by
    rw [show θ₀ = Real.pi - Real.pi / 6 by simp only [θ₀]; ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]; ring
  have hsin56 : Real.sin θ₀ = 1 / 2 := by
    rw [show θ₀ = Real.pi - Real.pi / 6 by simp only [θ₀]; ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
  have hsqrt3_lt_2 : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hsqrt3_lt_19 : Real.sqrt 3 / 2 < 19 / 20 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 < (19 / 20 : ℝ) ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [Real.sqrt_nonneg 3]
  have hsqrt_eq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hA_exit_coord : A_exit = WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2] := by
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_apply_zero, Real.cos_zero,
        mul_one, A_exit, A₀, t_exit, v_A, ψ_A, Fin.zero_eta, Matrix.cons_val_zero, hsqrt_eq]; ring
    · simp [A_exit, A₀, ψ_A]
  have hdist_exit : dist A_exit T₀ = R := by
    have hsq : dist A_exit T₀ ^ 2 = R ^ 2 := by
      rw [fin2_dist_sq, hA_exit_coord]
      simp only [T₀, PiLp.zero_apply, sub_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), show R = 1 from rfl]
    nlinarith [dist_nonneg (x := A_exit) (y := T₀)]
  refine ⟨?_, ?_, hdist_exit, ?_⟩
  · have hsq : R ^ 2 < dist A₀ T₀ ^ 2 := by rw [fin2_dist_sq]; norm_num [A₀, T₀, R]
    nlinarith [dist_nonneg (x := A₀) (y := T₀)]
  · let t₀ : ℝ := (19 / 20 - Real.sqrt 3 / 2) / v_A
    have hA0 : A₀ + (v_A * t₀) • unitVec ψ_A = WithLp.toLp 2 ![-Real.sqrt 3 / 2, 1 / 2] := by
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_apply_zero, Real.cos_zero,
          mul_one, A₀, t₀, v_A, ψ_A, Fin.zero_eta, Matrix.cons_val_zero]; ring
      · simp [A₀, ψ_A]
    have hd0 : dist (A₀ + (v_A * t₀) • unitVec ψ_A) T₀ = 1 := by
      have hsq : dist (A₀ + (v_A * t₀) • unitVec ψ_A) T₀ ^ 2 = 1 ^ 2 := by
        rw [fin2_dist_sq, hA0]
        simp only [T₀, PiLp.zero_apply, sub_zero, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      nlinarith [dist_nonneg (x := A₀ + (v_A * t₀) • unitVec ψ_A) (y := T₀)]
    refine mem_turretEZSet_of_zero_rate
      (div_nonneg (sub_nonneg.mpr hsqrt3_lt_19.le) (by norm_num [v_A]))
      (by norm_num [ω_bar]) hd0 (by norm_num [R]) ?_
    rw [hA0]; ext i; fin_cases i <;> simp [T₀, hcos56, hsin56]
  · have hvec : A_exit - T₀ = R • unitVec (Real.pi / 6) := by
      rw [hA_exit_coord]
      ext i; fin_cases i <;> simp [T₀, R, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hang : angleDist θ₀ (Real.pi / 6) = 2 * Real.pi / 3 := by
      rw [angleDist_apply, show (Real.pi / 6 - θ₀ : ℝ) = -(2 * Real.pi / 3) by simp only [θ₀]; ring,
        Real.Angle.coe_neg, Real.Angle.abs_toReal_neg,
        Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_of_nonneg (by positivity)]
    have hlt : ω_bar * t_exit < angleDist θ₀ (Real.pi / 6) := by
      rw [hang]
      have hupper : ω_bar * t_exit < 13 / 10 := by
        simp only [ω_bar, t_exit, v_A, hsqrt_eq]; linarith
      linarith [Real.pi_gt_three]
    exact not_neutralized_at_exit_of_angleDist_lt
      (div_nonneg (by linarith [Real.sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2)]) (by norm_num [v_A]))
      hdist_exit (by norm_num [R]) hvec hlt

end Counterexamples

/-! ### Section 5: Repaired Proposition 1 (Bang-Off Optimality and Exit-Limiting Criteria) -/

section RepairedProposition1

private lemma bangOff_admissible {ω_bar t_turn t_exit θ₀ σ : ℝ}
    (hω : 0 < ω_bar) (hσ : σ = 1 ∨ σ = -1) (ht_turn : 0 ≤ t_turn) (hle : t_turn ≤ t_exit) :
    Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
      (Set.Icc (-ω_bar) ω_bar) 0 t_exit θ₀
      (fun s ↦ θ₀ + (σ * ω_bar) * min s t_turn)
      (fun s ↦ if s ≤ t_turn then σ * ω_bar else 0) := by
  have hctrl : ∀ s, (if s ≤ t_turn then σ * ω_bar else 0) ∈ Set.Icc (-ω_bar) ω_bar := fun s ↦ by
    split_ifs
    · rcases hσ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hint1 : IntervalIntegrable (fun s ↦ if s ≤ t_turn then σ * ω_bar else 0)
      MeasureTheory.volume 0 t_turn :=
    (intervalIntegrable_const (c := σ * ω_bar)).congr fun s hs ↦ by
      rw [Set.uIoc_of_le ht_turn] at hs; simp [hs.2]
  have hint2 : IntervalIntegrable (fun s ↦ if s ≤ t_turn then σ * ω_bar else 0)
      MeasureTheory.volume t_turn t_exit :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ by
      rw [Set.uIoc_of_le hle] at hs; simp [not_le.mpr hs.1]
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨by simp [min_eq_left ht_turn], (continuous_const.add
        (continuous_const.mul (continuous_id.min continuous_const))).continuousOn,
      fun s _ ↦ hctrl s, by simpa [turretDynamics_apply] using hint1.trans hint2,
      by simp [intervalIntegrable_const], {t_turn}, fun s hs ↦ ?_⟩
  simp only [Finset.coe_singleton, Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff] at hs
  rcases lt_or_gt_of_ne hs.2 with hlt | hgt
  · have hev : (fun τ ↦ θ₀ + (σ * ω_bar) * min τ t_turn) =ᶠ[nhds s]
        fun τ ↦ θ₀ + (σ * ω_bar) * τ := by
      filter_upwards [eventually_lt_nhds hlt] with τ hτ; rw [min_eq_left hτ.le]
    have hd : HasDerivAt (fun τ ↦ θ₀ + (σ * ω_bar) * τ) (σ * ω_bar) s := by
      simpa using ((hasDerivAt_id s).const_mul (σ * ω_bar)).const_add θ₀
    simpa [turretDynamics_apply, hlt.le] using hd.congr_of_eventuallyEq hev
  · have hev : (fun τ ↦ θ₀ + (σ * ω_bar) * min τ t_turn) =ᶠ[nhds s]
        fun _ ↦ θ₀ + (σ * ω_bar) * t_turn := by
      filter_upwards [eventually_gt_nhds hgt] with τ hτ; rw [min_eq_right hτ.le]
    simpa [turretDynamics_apply, not_le.mpr hgt] using
      (hasDerivAt_const s (θ₀ + (σ * ω_bar) * t_turn)).congr_of_eventuallyEq hev

/-- **Constant-rate sufficiency (Proposition 1 optimality, part 1).** If `θ₀` neutralizes `A_t`
at time `t ≥ 0` via any admissible turret process, it also neutralizes `A_t` at `t` via a
constant-rate admissible process `ω ≡ ω_const` with `|ω_const| ≤ ω_bar`. -/
theorem turret_max_turn_rate_optimal {T₀ A_t : EuclideanSpace ℝ (Fin 2)}
    {θ₀ ω_bar R t : ℝ} (ht : 0 ≤ t) (hω : 0 ≤ ω_bar) {θ ω : ℝ → ℝ}
    (hT : Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
      (Set.Icc (-ω_bar) ω_bar) 0 t θ₀ θ ω)
    (hneut : (θ t, A_t) ∈ turretNeutralization T₀ R) :
    ∃ ω_const : ℝ, |ω_const| ≤ ω_bar ∧
      Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
        (Set.Icc (-ω_bar) ω_bar) 0 t θ₀ (fun s ↦ θ₀ + ω_const * s) (fun _ ↦ ω_const) ∧
      (θ₀ + ω_const * t, A_t) ∈ turretNeutralization T₀ R := by
  have hreach := (turret_angle_dist_le_of_admissible ht hT).2
  let ω_const : ℝ := if t = 0 then 0 else signedAngleDiff θ₀ (θ t) / t
  have hω_abs : |ω_const| ≤ ω_bar := by
    by_cases ht0 : t = 0
    · simp [ω_const, ht0, hω]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      simp only [ω_const, ht0, ↓reduceIte, abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
      simpa [angleDist_apply, signedAngleDiff_apply] using hreach
  refine ⟨ω_const, hω_abs, turret_const_admissible (abs_le.mp hω_abs), ?_⟩
  rw [mem_turretNeutralization_iff] at hneut ⊢
  have hcoe : ((θ₀ + ω_const * t : ℝ) : Real.Angle) = (θ t : Real.Angle) := by
    by_cases ht0 : t = 0
    · subst ht0; simp only [mul_zero, add_zero] at *
      exact (angleDist_eq_zero_iff θ₀ (θ 0)).mp (le_antisymm hreach (angleDist_nonneg _ _))
    · simp only [ω_const, ht0, ↓reduceIte, div_mul_cancel₀ _ ht0]
      exact coe_angle_add_signedAngleDiff θ₀ (θ t)
  exact ⟨hneut.1, (unitVec_eq_iff (θ₀ + ω_const * t) (θ t)).mpr hcoe ▸ hneut.2⟩

/-- **Full-speed minimal-time optimality (Proposition 1 optimality, part 2).** Any admissible
turret process reaching `(θ_f : Real.Angle)` at time `t_f ≥ 0` satisfies
`t_min := angleDist θ₀ θ_f / ω_bar ≤ t_f` (for `0 < ω_bar`), and turning at full speed `±ω_bar`
achieves `(θ_f : Real.Angle)` at `t_min`. -/
theorem turret_full_speed_minimal_time {ω_bar t_f θ₀ θ_f : ℝ}
    (ht : 0 ≤ t_f) (hω : 0 < ω_bar) {θ ω : ℝ → ℝ}
    (hT : Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
      (Set.Icc (-ω_bar) ω_bar) 0 t_f θ₀ θ ω)
    (hθ : (θ t_f : Real.Angle) = (θ_f : Real.Angle)) :
    angleDist θ₀ θ_f / ω_bar ≤ t_f ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
          (Set.Icc (-ω_bar) ω_bar) 0 (angleDist θ₀ θ_f / ω_bar) θ₀
          (fun s ↦ θ₀ + (σ * ω_bar) * s) (fun _ ↦ σ * ω_bar) ∧
        ((θ₀ + (σ * ω_bar) * (angleDist θ₀ θ_f / ω_bar) : ℝ) : Real.Angle) =
          (θ_f : Real.Angle) := by
  let t_min := angleDist θ₀ θ_f / ω_bar
  have hle := (turret_angle_dist_le_of_admissible ht hT).2
  rw [angleDist_congr_right hθ] at hle
  let σ : ℝ := if 0 ≤ signedAngleDiff θ₀ θ_f then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ_abs : σ * angleDist θ₀ θ_f = signedAngleDiff θ₀ θ_f := by
    dsimp only [σ]; rw [angleDist_apply, ← signedAngleDiff_apply]
    split_ifs with hs
    · rw [one_mul, abs_of_nonneg hs]
    · rw [abs_of_neg (not_le.mp hs)]; ring
  refine ⟨(div_le_iff₀ hω).mpr (by simpa [mul_comm] using hle), σ, hσ,
    turret_const_admissible ?_, ?_⟩
  · rcases hσ with hσ_eq | hσ_eq <;> rw [hσ_eq] <;> exact ⟨by linarith, by linarith⟩
  · rw [show (σ * ω_bar) * t_min = signedAngleDiff θ₀ θ_f from by
      simp only [t_min]; field_simp [hω.ne']; exact hσ_abs]
    exact coe_angle_add_signedAngleDiff θ₀ θ_f

/-- **Repaired Proposition 1 (general axis-or-exit equivalence).** When `0 < ω_bar`, `0 < v_A`,
`0 < R`, `|y₀| ≤ R`, and `x_exit := √(R² - y₀²)` maximizes
`x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (arg ⟨x, y₀⟩)` over `[-x_exit, x_exit]`,
`A₀ ∈ turretEZSet` holds iff either `A` passes through `T₀` (`y₀ = 0 ∧ x₀ ≤ 0`) or
`x₀ ≤ x_exit - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (arg ⟨x_exit, y₀⟩)`. -/
theorem turretEZSet_iff_axis_or_exit_of_exit_maximizes
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 < R)
    (hy : |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R)
    (hmax : IsMaxOn
      (fun x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A)
        (Complex.arg ⟨x, EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩))
      (Set.Icc (-Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2))
        (Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2)))
      (Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2))) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ↔
      (EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) = 0 ∧
          inner ℝ (unitVec ψ_A) (A₀ - T₀) ≤ 0) ∨
        inner ℝ (unitVec ψ_A) (A₀ - T₀) ≤
          Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2) -
            (v_A / ω_bar) * angleDist (θ₀ - ψ_A)
              (Complex.arg
                ⟨Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2),
                  EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩) := by
  rw [mem_turretEZSet_iff_exists_chord_intercept hω hv hR.le]
  set x₀ := inner ℝ (unitVec ψ_A) (A₀ - T₀)
  set y₀ := EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)
  set x_exit := Real.sqrt (R ^ 2 - y₀ ^ 2)
  have hpos_exit : 0 < x_exit ^ 2 + y₀ ^ 2 := by
    have hy_sq : y₀ ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y₀]; exact (sq_le_sq₀ (abs_nonneg y₀) hR.le).mpr hy
    linarith [Real.sq_sqrt (sub_nonneg.mpr hy_sq), sq_pos_of_pos hR]
  constructor
  · rintro ⟨-, x_f, ⟨hmin, hmax_f⟩, ⟨rfl, hy0⟩ | ⟨-, hineq⟩⟩
    · exact .inl ⟨hy0, (le_max_left _ _).trans hmin⟩
    · have hmax_le : x_f - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_f, y₀⟩) ≤
          x_exit - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩) :=
        hmax ⟨(le_max_right _ _).trans hmin, hmax_f⟩
      exact .inr (by linarith)
  · rintro (⟨hy0, hx0⟩ | hexit)
    · exact ⟨hy, 0, ⟨max_le hx0 (neg_nonpos.mpr (Real.sqrt_nonneg _)), Real.sqrt_nonneg _⟩,
        .inl ⟨rfl, hy0⟩⟩
    · have hx_le : x₀ ≤ x_exit := by
        linarith [mul_nonneg (div_pos hv hω).le
          (angleDist_nonneg (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩))]
      exact ⟨hy, x_exit, ⟨max_le hx_le (by linarith [Real.sqrt_nonneg (R ^ 2 - y₀ ^ 2)]), le_rfl⟩,
        .inr ⟨hpos_exit, by linarith⟩⟩

/-- **Repaired Proposition 1 (exit-limiting criterion).** When `0 < ω_bar`, `0 < v_A`, `0 < R`,
`|y₀| ≤ R`, `x_exit := √(R² - y₀²)` maximizes
`x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (arg ⟨x, y₀⟩)` over `[-x_exit, x_exit]`, and either
`y₀ ≠ 0` or `(v_A / ω_bar) * angleDist (θ₀ - ψ_A) 0 ≤ R`, `A₀ ∈ turretEZSet` is equivalent to
`x₀ ≤ x_exit - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (arg ⟨x_exit, y₀⟩)`. -/
theorem turretEZSet_eq_exit_iff_of_exit_maximizes
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 < R)
    (hy : |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R)
    (hmax : IsMaxOn
      (fun x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A)
        (Complex.arg ⟨x, EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩))
      (Set.Icc (-Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2))
        (Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2)))
      (Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2)))
    (hzero : EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ≠ 0 ∨
      (v_A / ω_bar) * angleDist (θ₀ - ψ_A) 0 ≤ R) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ↔
      inner ℝ (unitVec ψ_A) (A₀ - T₀) ≤
        Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2) -
          (v_A / ω_bar) * angleDist (θ₀ - ψ_A)
            (Complex.arg
              ⟨Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2),
                EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩) := by
  rw [turretEZSet_iff_axis_or_exit_of_exit_maximizes hω hv hR hy hmax]
  set x₀ := inner ℝ (unitVec ψ_A) (A₀ - T₀)
  set y₀ := EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)
  set x_exit := Real.sqrt (R ^ 2 - y₀ ^ 2)
  refine ⟨?_, .inr⟩
  rintro (⟨hy0, hx0⟩ | h)
  · rcases hzero with hyne | hR_ge
    · exact (hyne hy0).elim
    · have hx_eq : x_exit = R := by
        simp only [x_exit, hy0, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hR.le]
      rw [show Complex.arg ⟨x_exit, y₀⟩ = 0 by
        rw [hy0, hx_eq]; exact Complex.arg_ofReal_of_nonneg hR.le]
      linarith
  · exact h

/-- **Repaired Proposition 1 (explicit `±ω_bar` bang-off exit neutralization).** Under the same
exit-maximizing hypotheses as `turretEZSet_eq_exit_iff_of_exit_maximizes`, `A₀ ∈ turretEZSet` is
equivalent to `x₀ ≤ x_exit` together with neutralization at exit `t_exit := (x_exit - x₀) / v_A`
via a bang-off maximum-angular-speed (`±ω_bar`) turret trajectory. -/
theorem turretEZSet_iff_exit_bangOff_of_exit_maximizes
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 < R)
    (hy : |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R)
    (hmax : IsMaxOn
      (fun x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A)
        (Complex.arg ⟨x, EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩))
      (Set.Icc (-Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2))
        (Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2)))
      (Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2)))
    (hzero : EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ≠ 0 ∨
      (v_A / ω_bar) * angleDist (θ₀ - ψ_A) 0 ≤ R) :
    let x₀ := inner ℝ (unitVec ψ_A) (A₀ - T₀)
    let y₀ := EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)
    let x_exit := Real.sqrt (R ^ 2 - y₀ ^ 2)
    let t_exit := (x_exit - x₀) / v_A
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ↔
      x₀ ≤ x_exit ∧
        ∃ (σ t_turn : ℝ), (σ = 1 ∨ σ = -1) ∧ t_turn ∈ Set.Icc 0 t_exit ∧
          Dynamics.IsPiecewiseAdmissibleProcess turretDynamics (fun _ _ _ ↦ 0)
            (Set.Icc (-ω_bar) ω_bar) 0 t_exit θ₀
            (fun s ↦ θ₀ + (σ * ω_bar) * min s t_turn)
            (fun s ↦ if s ≤ t_turn then σ * ω_bar else 0) ∧
          (θ₀ + (σ * ω_bar) * min t_exit t_turn,
            A₀ + (v_A * t_exit) • unitVec ψ_A) ∈ turretNeutralization T₀ R := by
  intro x₀ y₀ x_exit t_exit
  constructor
  · intro hmem
    have hexit := (turretEZSet_eq_exit_iff_of_exit_maximizes hω hv hR hy hmax hzero).mp hmem
    have hx_le : x₀ ≤ x_exit := by
      linarith [mul_nonneg (div_pos hv hω).le
        (angleDist_nonneg (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩))]
    let θ_exit : ℝ := ψ_A + Complex.arg ⟨x_exit, y₀⟩
    let t_turn : ℝ := angleDist θ₀ θ_exit / ω_bar
    let σ : ℝ := if 0 ≤ signedAngleDiff θ₀ θ_exit then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
    have ht_turn_nonneg : 0 ≤ t_turn := div_nonneg (angleDist_nonneg _ _) hω.le
    have ht_turn_le : t_turn ≤ t_exit := by
      have h1 : angleDist θ₀ θ_exit ≤ ω_bar * t_exit := by
        rw [show angleDist θ₀ θ_exit = angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩) from
          (angleDist_sub_left θ₀ ψ_A _).symm]
        have hmul := mul_le_mul_of_nonneg_left (show (v_A / ω_bar) *
            angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩) ≤ x_exit - x₀ by linarith)
          (div_pos hω hv).le
        have hl : (ω_bar / v_A) * ((v_A / ω_bar) *
            angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩)) =
            angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩) := by field_simp [hω.ne', hv.ne']
        have hr : (ω_bar / v_A) * (x_exit - x₀) = ω_bar * t_exit := by
          simp only [t_exit]; field_simp [hv.ne']
        exact hl ▸ hr ▸ hmul
      exact (div_le_iff₀ hω).mpr (by simpa [mul_comm] using h1)
    have hσ_abs : σ * angleDist θ₀ θ_exit = signedAngleDiff θ₀ θ_exit := by
      dsimp only [σ]; rw [angleDist_apply, ← signedAngleDiff_apply]
      split_ifs with hs
      · rw [one_mul, abs_of_nonneg hs]
      · rw [abs_of_neg (not_le.mp hs)]; ring
    have hcoe :
        ((θ₀ + (σ * ω_bar) * min t_exit t_turn : ℝ) : Real.Angle) = (θ_exit : Real.Angle) := by
      rw [min_eq_right ht_turn_le, show (σ * ω_bar) * t_turn = signedAngleDiff θ₀ θ_exit from by
        simp only [t_turn]; field_simp [hω.ne']; exact hσ_abs]
      exact coe_angle_add_signedAngleDiff θ₀ θ_exit
    have hframe := frame_sub_agent_step (A₀ := A₀) (T₀ := T₀) (ψ_A := ψ_A)
      (v_A := v_A) (t := t_exit)
    have hxf_eq : inner ℝ (unitVec ψ_A) (A₀ - T₀) + v_A * t_exit = x_exit := by
      change x₀ + v_A * ((x_exit - x₀) / v_A) = x_exit
      rw [mul_div_cancel₀ _ hv.ne']; ring
    have hy_sq : y₀ ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y₀]; exact (sq_le_sq₀ (abs_nonneg y₀) hR.le).mpr hy
    have hdist_sq : dist (A₀ + (v_A * t_exit) • unitVec ψ_A) T₀ ^ 2 = R ^ 2 := by
      rw [dist_eq_norm, frame_norm_sq ψ_A, hframe.1, hframe.2, hxf_eq]
      change x_exit ^ 2 + y₀ ^ 2 = R ^ 2
      rw [Real.sq_sqrt (sub_nonneg.mpr hy_sq)]; ring
    have hdist_eq : dist (A₀ + (v_A * t_exit) • unitVec ψ_A) T₀ = R := by
      nlinarith [dist_nonneg (x := A₀ + (v_A * t_exit) • unitVec ψ_A) (y := T₀), hR]
    have hne : A₀ + (v_A * t_exit) • unitVec ψ_A ≠ T₀ := fun heq ↦ by
      rw [heq, dist_self] at hdist_eq; linarith
    refine ⟨hx_le, σ, t_turn, hσ, ⟨ht_turn_nonneg, ht_turn_le⟩,
      bangOff_admissible hω hσ ht_turn_nonneg ht_turn_le, ?_⟩
    rw [mem_turretNeutralization_iff]
    refine ⟨hdist_eq.le, (eq_dist_smul_unitVec_iff (ψ_A := ψ_A) hne).mpr ?_⟩
    rw [hframe.1, hframe.2, hxf_eq]; exact hcoe
  · rintro ⟨hx_le, σ, t_turn, -, -, hT, hneut⟩
    rw [mem_turretEZSet_iff, mem_turretEZ_iff, mem_engagementZone_iff]
    exact ⟨t_exit, div_nonneg (sub_nonneg.mpr hx_le) hv.le, trivial, _, _, _, hT,
      agent_const_admissible, hneut⟩

private lemma strictMono_div_sqrt_add_sq {y₀ : ℝ} (hy : y₀ ≠ 0) :
    StrictMono (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + y₀ ^ 2)) := by
  have hnonneg_div : ∀ a b : ℝ, 0 ≤ a → a < b →
      a / Real.sqrt (a ^ 2 + y₀ ^ 2) < b / Real.sqrt (b ^ 2 + y₀ ^ 2) := by
    intro a b ha hab
    have hda : 0 < Real.sqrt (a ^ 2 + y₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdb : 0 < Real.sqrt (b ^ 2 + y₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hfa : 0 ≤ a / Real.sqrt (a ^ 2 + y₀ ^ 2) := div_nonneg ha hda.le
    have hfb : 0 < b / Real.sqrt (b ^ 2 + y₀ ^ 2) := div_pos (ha.trans_lt hab) hdb
    have hsq : (a / Real.sqrt (a ^ 2 + y₀ ^ 2)) ^ 2 < (b / Real.sqrt (b ^ 2 + y₀ ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hab_sq : a ^ 2 < b ^ 2 := by nlinarith
      nlinarith [sq_pos_of_ne_zero hy, hab_sq]
    nlinarith
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hnonneg_div a b ha hab
  · rcases le_or_gt 0 b with hb | hb
    · exact (div_neg_of_neg_of_pos ha (Real.sqrt_pos.mpr (by positivity))).trans_le
        (div_nonneg hb (Real.sqrt_nonneg _))
    · simpa [neg_div] using neg_lt_neg (hnonneg_div (-b) (-a) (neg_nonneg.mpr hb.le) (by linarith))

private lemma abs_arg_of_im_ne_zero {x y₀ : ℝ} (hy : y₀ ≠ 0) :
    |Complex.arg ⟨x, y₀⟩| = Real.arccos (x / Real.sqrt (x ^ 2 + y₀ ^ 2)) := by
  have hnorm : ‖(⟨x, y₀⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y₀ ^ 2) := by
    have hsq : ‖(⟨x, y₀⟩ : ℂ)‖ ^ 2 = x ^ 2 + y₀ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rcases lt_or_gt_of_ne hy with hy_lt | hy_gt
  · rw [Complex.arg_of_im_neg hy_lt, hnorm, abs_neg, abs_of_nonneg (Real.arccos_nonneg _)]
  · rw [Complex.arg_of_im_pos hy_gt, hnorm, abs_of_nonneg (Real.arccos_nonneg _)]

private lemma div_sqrt_add_sq_mem_Ioo {x y₀ : ℝ} (hy : y₀ ≠ 0) :
    x / Real.sqrt (x ^ 2 + y₀ ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hsq : (x / Real.sqrt (x ^ 2 + y₀ ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
    linarith [sq_pos_of_ne_zero hy]
  exact abs_lt.mp (by
    nlinarith [abs_nonneg (x / Real.sqrt (x ^ 2 + y₀ ^ 2)),
      sq_abs (x / Real.sqrt (x ^ 2 + y₀ ^ 2))])

private lemma strictAnti_abs_arg_of_im_ne_zero {y₀ : ℝ} (hy : y₀ ≠ 0) :
    StrictAnti (fun x : ℝ ↦ |Complex.arg ⟨x, y₀⟩|) := fun a b hab ↦ by
  dsimp only; rw [abs_arg_of_im_ne_zero hy, abs_arg_of_im_ne_zero hy]
  exact Real.arccos_lt_arccos (div_sqrt_add_sq_mem_Ioo (x := a) hy).1.le
    (strictMono_div_sqrt_add_sq hy hab) (div_sqrt_add_sq_mem_Ioo (x := b) hy).2.le

/-- **Repaired Proposition 1 (aligned-turret exit-limiting equivalence).** When `(θ₀ : Real.Angle) =
(ψ_A : Real.Angle)`, `0 < ω_bar`, `0 < v_A`, and `0 < R`, `A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A`
holds if and only if `|y₀| ≤ R` and `x₀ ≤ √(R² - y₀²) - (v_A / ω_bar) * |arg ⟨√(R² - y₀²), y₀⟩|`. -/
theorem turretEZSet_aligned_exit_limiting
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 < R)
    (halign : (θ₀ : Real.Angle) = (ψ_A : Real.Angle)) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ↔
      |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R ∧
        inner ℝ (unitVec ψ_A) (A₀ - T₀) ≤
          Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2) -
            (v_A / ω_bar) * |Complex.arg
              ⟨Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2),
                EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩| := by
  set x₀ := inner ℝ (unitVec ψ_A) (A₀ - T₀)
  set y₀ := EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)
  set x_exit := Real.sqrt (R ^ 2 - y₀ ^ 2)
  by_cases hy : |y₀| ≤ R
  · have hzero_ang : ((θ₀ - ψ_A : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, halign, sub_self]
    have hdist_eq : ∀ α : ℝ, α ∈ Set.Ioc (-Real.pi) Real.pi →
        angleDist (θ₀ - ψ_A) α = |α| := fun α hα ↦ by
      rw [angleDist_apply, Real.Angle.coe_sub, hzero_ang, sub_zero,
        Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hα]
    have hdist0 : angleDist (θ₀ - ψ_A) 0 = 0 := by
      rw [hdist_eq 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, abs_zero]
    have hmax : IsMaxOn
        (fun x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x, y₀⟩))
        (Set.Icc (-x_exit) x_exit) x_exit := by
      intro x hx
      change x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x, y₀⟩) ≤
        x_exit - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩)
      rw [hdist_eq _ (Complex.arg_mem_Ioc _), hdist_eq _ (Complex.arg_mem_Ioc _)]
      rcases eq_or_ne y₀ 0 with hy0 | hyne
      · have hx_exit_eq : x_exit = R := by
          simp only [x_exit, hy0, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hR.le]
        rw [show |Complex.arg ⟨x_exit, y₀⟩| = 0 by
          rw [hy0, hx_exit_eq, show (⟨R, 0⟩ : ℂ) = (R : ℂ) from rfl,
            Complex.arg_ofReal_of_nonneg hR.le, abs_zero], mul_zero, sub_zero]
        linarith [hx.2, mul_nonneg (div_pos hv hω).le (abs_nonneg (Complex.arg ⟨x, y₀⟩))]
      · rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact le_rfl
        · linarith [mul_lt_mul_of_pos_left (strictAnti_abs_arg_of_im_ne_zero hyne hlt)
            (div_pos hv hω)]
    have hzero : y₀ ≠ 0 ∨ (v_A / ω_bar) * angleDist (θ₀ - ψ_A) 0 ≤ R :=
      .inr (by rw [hdist0, mul_zero]; exact hR.le)
    rw [turretEZSet_eq_exit_iff_of_exit_maximizes hω hv hR hy hmax hzero,
      hdist_eq _ (Complex.arg_mem_Ioc _)]
    exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun hmem ↦ (notMem_turretEZSet_of_past_exit_or_outside_strip hv.le hR.le
      (.inl (lt_of_not_ge hy)) hmem).elim, fun h ↦ (hy h.1).elim⟩

private lemma arg_pos_of_im_pos {x y : ℝ} (hy : 0 < y) : 0 < Complex.arg ⟨x, y⟩ := by
  have hnorm : ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    have hsq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have him : (0 : ℝ) < (⟨x, y⟩ : ℂ).im := hy
  rw [Complex.arg_of_im_pos him, hnorm, Real.arccos_pos]
  exact (div_sqrt_add_sq_mem_Ioo hy.ne').2

private lemma angleDist_oppositeSide_nonneg_eq {y₀ δ x : ℝ}
    (hy0 : y₀ ≠ 0) (hδ : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (hyδ : y₀ * δ ≤ 0)
    (hx : 0 ≤ x) :
    angleDist δ (Complex.arg ⟨x, y₀⟩) = |Complex.arg ⟨x, y₀⟩| + |δ| := by
  have habs_arg : |Complex.arg ⟨x, y₀⟩| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr hx
  rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
  · have hδ_nonneg : 0 ≤ δ := nonneg_of_mul_nonpos_right hyδ hy_neg
    have harg_neg : Complex.arg ⟨x, y₀⟩ < 0 := Complex.arg_neg_iff.mpr hy_neg
    have hmem : δ - Complex.arg ⟨x, y₀⟩ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [(abs_le.mp habs_arg).1, hδ.2]⟩
    rw [angleDist_comm, angleDist_apply, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem,
      abs_of_nonneg (by linarith), abs_of_neg harg_neg, abs_of_nonneg hδ_nonneg]
    ring
  · have hδ_nonpos : δ ≤ 0 := nonpos_of_mul_nonpos_right hyδ hy_pos
    have harg_pos : 0 < Complex.arg ⟨x, y₀⟩ := arg_pos_of_im_pos hy_pos
    have hmem : Complex.arg ⟨x, y₀⟩ - δ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [(abs_le.mp habs_arg).2, hδ.1]⟩
    rw [angleDist_apply, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem,
      abs_of_nonneg (by linarith), abs_of_pos harg_pos, abs_of_nonpos hδ_nonpos]
    ring

/-- **Strict monotonicity of the opposite-side turret exit objective on `[0, ∞)`.** When
`0 ≤ μ`, `δ ∈ [-π / 2, π / 2]`, `y₀ * δ ≤ 0`, and `y₀ ≠ 0`, the function
`x ↦ x - μ * angleDist δ (Complex.arg ⟨x, y₀⟩)` is strictly increasing on `Set.Ici 0`. -/
theorem strictMonoOn_turretExitObjective_nonneg {y₀ δ μ : ℝ}
    (hμ : 0 ≤ μ) (hδ : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hyδ : y₀ * δ ≤ 0) (hy0 : y₀ ≠ 0) :
    StrictMonoOn (fun x ↦ x - μ * angleDist δ (Complex.arg ⟨x, y₀⟩)) (Set.Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [angleDist_oppositeSide_nonneg_eq hy0 hδ hyδ ha,
    angleDist_oppositeSide_nonneg_eq hy0 hδ hyδ hb]
  have hanti := (strictAnti_abs_arg_of_im_ne_zero hy0 hab).le
  linarith [mul_le_mul_of_nonneg_left hanti hμ]

private lemma angleDist_oppositeSide_le {R y₀ δ x : ℝ} (hy0 : y₀ ≠ 0)
    (hδ : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (hyδ : y₀ * δ ≤ 0)
    (hx : x ∈ Set.Icc (-Real.sqrt (R ^ 2 - y₀ ^ 2)) (Real.sqrt (R ^ 2 - y₀ ^ 2))) :
    angleDist δ (Complex.arg ⟨Real.sqrt (R ^ 2 - y₀ ^ 2), y₀⟩) ≤
      angleDist δ (Complex.arg ⟨x, y₀⟩) := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (R ^ 2 - y₀ ^ 2)) with hx0 | _
  · rw [show x = Real.sqrt (R ^ 2 - y₀ ^ 2) by linarith [hx.1, hx.2, hx0]]
  · have hpos_case : ∀ {y₁ δ₁ : ℝ}, 0 < y₁ → δ₁ ∈ Set.Icc (-(Real.pi / 2)) 0 →
        ∀ {x₁ : ℝ}, x₁ ∈ Set.Icc (-Real.sqrt (R ^ 2 - y₁ ^ 2)) (Real.sqrt (R ^ 2 - y₁ ^ 2)) →
        angleDist δ₁ (Complex.arg ⟨Real.sqrt (R ^ 2 - y₁ ^ 2), y₁⟩) ≤
          angleDist δ₁ (Complex.arg ⟨x₁, y₁⟩) := by
      intro y₁ δ₁ hy₁ hδ₁ x₁ hx₁
      let xe := Real.sqrt (R ^ 2 - y₁ ^ 2)
      let α := Complex.arg ⟨xe, y₁⟩
      let β := Complex.arg ⟨x₁, y₁⟩
      have hα_pos : 0 < α := arg_pos_of_im_pos hy₁
      have hα_le_half : α ≤ Real.pi / 2 :=
        (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (Real.sqrt_nonneg _))).2
      have hα_eq : α = Real.arccos (xe / Real.sqrt (xe ^ 2 + y₁ ^ 2)) := by
        simpa [α, abs_of_pos hα_pos] using abs_arg_of_im_ne_zero (x := xe) hy₁.ne'
      have hβ_eq : β = Real.arccos (x₁ / Real.sqrt (x₁ ^ 2 + y₁ ^ 2)) := by
        simpa [β, abs_of_pos (arg_pos_of_im_pos hy₁)] using abs_arg_of_im_ne_zero (x := x₁) hy₁.ne'
      have hα_le_β : α ≤ β := by
        rw [hα_eq, hβ_eq]
        exact Real.arccos_le_arccos ((strictMono_div_sqrt_add_sq hy₁.ne').monotone hx₁.2)
      have hβ_le_pi_sub : β ≤ Real.pi - α := by
        rw [hα_eq, hβ_eq, ← Real.arccos_neg,
          show -(xe / Real.sqrt (xe ^ 2 + y₁ ^ 2)) = (-xe) / Real.sqrt ((-xe) ^ 2 + y₁ ^ 2) by
            rw [neg_sq, neg_div]]
        exact Real.arccos_le_arccos ((strictMono_div_sqrt_add_sq hy₁.ne').monotone hx₁.1)
      rw [angleDist_oppositeSide_nonneg_eq hy₁.ne' ⟨hδ₁.1, by linarith [hδ₁.2, Real.pi_pos]⟩
        (mul_nonpos_of_nonneg_of_nonpos hy₁.le hδ₁.2) (Real.sqrt_nonneg _),
        abs_of_pos hα_pos, abs_of_nonpos hδ₁.2]
      rcases le_or_gt (β - δ₁) Real.pi with hle_pi | hgt_pi
      · rw [angleDist_apply, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
          ⟨by linarith [hα_pos, hα_le_β, hδ₁.2, Real.pi_pos], hle_pi⟩,
          abs_of_nonneg (by linarith [hα_pos, hα_le_β, hδ₁.2])]; linarith
      · have hsub_mem : (β - δ₁) - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
          ⟨by linarith, by linarith [hβ_le_pi_sub, hα_pos, hδ₁.1]⟩
        have hcoe_eq :
            ((β - δ₁ : ℝ) : Real.Angle) = (((β - δ₁) - 2 * Real.pi : ℝ) : Real.Angle) := by
          symm; rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
        rw [angleDist_apply, hcoe_eq, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hsub_mem,
          abs_of_neg (by linarith [hβ_le_pi_sub, hα_pos, hδ₁.1])]
        linarith [hβ_le_pi_sub, hδ₁.1]
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · have hδ_nonneg : 0 ≤ δ := nonneg_of_mul_nonpos_right hyδ hy_neg
      have hconj : ∀ t : ℝ, Complex.arg ⟨t, y₀⟩ = -Complex.arg ⟨t, -y₀⟩ := fun t ↦ by
        have him : (⟨t, y₀⟩ : ℂ).im < 0 := hy_neg
        have hnorm_eq : ‖(⟨t, y₀⟩ : ℂ)‖ = ‖(⟨t, -y₀⟩ : ℂ)‖ := by
          have h1 : ‖(⟨t, y₀⟩ : ℂ)‖ ^ 2 = ‖(⟨t, -y₀⟩ : ℂ)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
          nlinarith [norm_nonneg (⟨t, y₀⟩ : ℂ), norm_nonneg (⟨t, -y₀⟩ : ℂ)]
        rw [Complex.arg_of_im_neg him, Complex.arg_of_im_pos (by linarith : (0 : ℝ) < (-y₀)),
          hnorm_eq]
      have hang_neg : ∀ α : ℝ, angleDist δ (-α) = angleDist (-δ) α := fun α ↦ by
        rw [angleDist_apply, angleDist_apply, show -α - δ = -(α - -δ) by ring,
          Real.Angle.coe_neg, Real.Angle.abs_toReal_neg]
      rw [hconj (Real.sqrt (R ^ 2 - y₀ ^ 2)), hconj x, hang_neg, hang_neg]
      simpa [neg_sq] using hpos_case (neg_pos.mpr hy_neg)
        ⟨by linarith [hδ.2], neg_nonpos.mpr hδ_nonneg⟩ (x₁ := x) (by simpa [neg_sq] using hx)
    · exact hpos_case hy_pos ⟨hδ.1, nonpos_of_mul_nonpos_right hyδ hy_pos⟩ hx

/-- **Repaired Proposition 1 (opposite-side exit-limiting equivalence).** When `0 < ω_bar`,
`0 < v_A`, `0 < R`, `θ₀ - ψ_A ∈ [-π / 2, π / 2]`, `y₀ * (θ₀ - ψ_A) ≤ 0`, and `y₀ ≠ 0`, the exit
coordinate `x_exit := √(R² - y₀²)` maximizes
`x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (arg ⟨x, y₀⟩)` over `[-x_exit, x_exit]`, so exit
neutralization is strictly equivalent to membership in `turretEZSet`. -/
theorem turretEZSet_oppositeSide_exit_limiting
    {T₀ A₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ ω_bar v_A R ψ_A : ℝ}
    (hω : 0 < ω_bar) (hv : 0 < v_A) (hR : 0 < R)
    (hδ : θ₀ - ψ_A ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hyδ : EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) * (θ₀ - ψ_A) ≤ 0)
    (hy0 : EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ≠ 0) :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ↔
      |EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)| ≤ R ∧
        inner ℝ (unitVec ψ_A) (A₀ - T₀) ≤
          Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2) -
            (v_A / ω_bar) * angleDist (θ₀ - ψ_A)
              (Complex.arg
                ⟨Real.sqrt (R ^ 2 - EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀) ^ 2),
                  EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)⟩) := by
  set x₀ := inner ℝ (unitVec ψ_A) (A₀ - T₀)
  set y₀ := EuclideanGeometry.planarCross (unitVec ψ_A) (A₀ - T₀)
  set x_exit := Real.sqrt (R ^ 2 - y₀ ^ 2)
  by_cases hy : |y₀| ≤ R
  · have hmax : IsMaxOn
        (fun x ↦ x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x, y₀⟩))
        (Set.Icc (-x_exit) x_exit) x_exit := by
      intro x hx
      change x - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x, y₀⟩) ≤
        x_exit - (v_A / ω_bar) * angleDist (θ₀ - ψ_A) (Complex.arg ⟨x_exit, y₀⟩)
      have hd := angleDist_oppositeSide_le hy0 hδ hyδ hx
      linarith [hx.2, mul_le_mul_of_nonneg_left hd (div_pos hv hω).le]
    rw [turretEZSet_eq_exit_iff_of_exit_maximizes hω hv hR hy hmax (.inl hy0)]
    exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun hmem ↦ (notMem_turretEZSet_of_past_exit_or_outside_strip hv.le hR.le
      (.inl (lt_of_not_ge hy)) hmem).elim, fun h ↦ (hy h.1).elim⟩

end RepairedProposition1

end Papers.arxiv_2311_06165
