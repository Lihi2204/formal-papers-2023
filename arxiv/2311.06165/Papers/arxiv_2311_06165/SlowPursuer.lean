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
# Slow-Pursuer Engagement Zones, Touch-and-Go Boundary, and Crossover Angle

Formal analysis of the slow-pursuer regime (`μ = v_A / v_P > 1`) from Section 2.2.2 of
Alexander Von Moll and Isaac E. Weintraub, *Basic Engagement Zones* (`arXiv:2311.06165v1`,
CC0 1.0), under standard Lean axioms:

- **Collision-course reduction**: `mem_pursuitEZSet_iff_exists_time`.
- **Usable Part & terminal separation rate (lines 314–319)**: `pursuit_usable_part_cos_le_inv_mu`,
  `pursuit_usable_part_cos_ge_inv_mu`, `pursuit_usable_part_touchAndGo_iff`, and
  `counterexample_usablePart_paper_ineq` (line 316 prints `\cos \psi_P^* \leq \cos^{-1}(1/\mu)`
  instead of `\cos \psi_P^* \leq 1/\mu`).
- **Law of Sines & touch-and-go**:
  `pursuitTravelDist_eq_of_lawOfSines`, `pursuitTravelDist_eq_of_collisionCourse`,
  `touchGoDenom_pos`, `pursuitTouchGoRho_eq_of_arccos`, and `pursuitTouchGoRho_at_pi_sub_arccos`.
- **Crossover aspect angle**: `pursuitCrossoverAngle_mem_Ioo`,
  `pursuitCrossoverAngle_gt_pi_div_two_sub_arccos`,
  `pursuitFastRho_eq_pursuitTouchGoRho_at_crossover`, and
  `counterexample_pursuitPaperCrossoverAngle` (`\label{eq:ξ_crossover}` prints `\sin(...)`
  instead of `\arccos(...)`, and `\arcsin(...)` fails when `R (μ^2 - 1) < r` because `ξ_c > π / 2`).
- **Complete piecewise slow-pursuer EZ**:
  `mem_pursuitEZSet_iff_le_pursuitSlowRho` and `pursuitSlowRho_continuousOn`.
-/

public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2311_06165

/-! ### Section 1: Simple-Motion Integration and Collision-Course Reduction -/

section KinematicReduction

private lemma simpleMotion_sub_eq_integral {v t : ℝ} (ht0 : 0 ≤ t)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
      Set.univ 0 t x₀ x u) :
    x t - x₀ = ∫ s in (0 : ℝ)..t, v • unitVec (u s) := by
  obtain ⟨hx0, hx_cont, -, hf_int, -, _, hd⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (Set.uIcc_of_le ht0 ▸ hx_cont)
    (fun s hs ↦ by
      rw [min_eq_left ht0, max_eq_right ht0] at hs
      simpa [simpleMotionRHS_apply] using hd s hs)
    (by simpa [simpleMotionRHS_apply] using hf_int), hx0]

private lemma simpleMotion_const_eq {v t : ℝ} (ht0 : 0 ≤ t)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψ : ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
      Set.univ 0 t x₀ x (fun _ ↦ ψ)) :
    x t = x₀ + (v * t) • unitVec ψ := by
  have hsub := simpleMotion_sub_eq_integral ht0 hx
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, mul_comm t v] at hsub
  exact eq_add_of_sub_eq' hsub

private lemma simpleMotion_norm_sub_le {v t : ℝ} (ht0 : 0 ≤ t) (hv : 0 < v)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
      Set.univ 0 t x₀ x u) :
    ‖x t - x₀‖ ≤ v * t := by
  rw [simpleMotion_sub_eq_integral ht0 hx]
  have hle := intervalIntegral.norm_integral_le_integral_norm
    (f := fun s ↦ v • unitVec (u s)) (μ := MeasureTheory.volume) ht0
  have hnorm : ∀ s : ℝ, ‖v • unitVec (u s)‖ = v := fun s ↦ by
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_pos hv]
  simp only [hnorm, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  linarith

private lemma isPiecewiseAdmissible_constHeading {v ψ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} :
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0) Set.univ 0 t x₀
      (fun s ↦ x₀ + (v * s) • unitVec ψ) (fun _ ↦ ψ) := by
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr ⟨by simp,
    (continuous_const.add
      ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn,
    fun _ _ ↦ trivial, by simp [simpleMotionRHS_apply, intervalIntegrable_const],
    by simp [intervalIntegrable_const], ∅, fun s _ ↦ ?_⟩
  simpa [simpleMotionRHS_apply, one_smul] using
    (((hasDerivAt_id s).const_mul v).smul_const (unitVec ψ)).const_add x₀

private lemma exists_unitVec_smul_eq (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ ψ : ℝ, w = ‖w‖ • unitVec ψ := by
  by_cases hw : w = 0
  · subst hw; exact ⟨0, by simp⟩
  · let z : ℂ := ⟨w 0, w 1⟩
    have hznorm : ‖z‖ = ‖w‖ := by
      have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp only [z, dotProduct, star_trivial, Fin.sum_univ_two]
      nlinarith [norm_nonneg z, norm_nonneg w]
    refine ⟨z.arg, ?_⟩
    ext i; fin_cases i
    · change w 0 = ‖w‖ * (unitVec z.arg) 0
      rw [unitVec_apply_zero, ← hznorm]; exact (Complex.norm_mul_cos_arg z).symm
    · change w 1 = ‖w‖ * (unitVec z.arg) 1
      rw [unitVec_apply_one, ← hznorm]; exact (Complex.norm_mul_sin_arg z).symm

private lemma unitVec_add_add_sub (ψ α : ℝ) :
    unitVec (ψ + α) + unitVec (ψ - α) = (2 * Real.cos α) • unitVec ψ := by
  ext i; fin_cases i
  · change (unitVec (ψ + α)) 0 + (unitVec (ψ - α)) 0 = (2 * Real.cos α) * (unitVec ψ) 0
    simp only [unitVec_apply_zero, Real.cos_add, Real.cos_sub]; ring
  · change (unitVec (ψ + α)) 1 + (unitVec (ψ - α)) 1 = (2 * Real.cos α) * (unitVec ψ) 1
    simp only [unitVec_apply_one, Real.sin_add, Real.sin_sub]; ring

private lemma exists_piecewise_reach {v t : ℝ} (hv : 0 < v) (ht0 : 0 ≤ t)
    (P₀ A_f : EuclideanSpace ℝ (Fin 2)) (hd : ‖A_f - P₀‖ ≤ v * t) :
    ∃ (x_P : ℝ → EuclideanSpace ℝ (Fin 2)) (u_P : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
        Set.univ 0 t P₀ x_P u_P ∧ x_P t = A_f := by
  obtain ⟨ψ_P, hdir⟩ := exists_unitVec_smul_eq (A_f - P₀)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have h0 : ‖A_f - P₀‖ = 0 := le_antisymm (by simpa using hd) (norm_nonneg _)
    have hPA : A_f = P₀ := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact ⟨fun _ ↦ P₀, fun _ ↦ 0, by simp, hPA.symm⟩
  · have hvt : 0 < v * t := mul_pos hv ht_pos
    set α := Real.arccos (‖A_f - P₀‖ / (v * t))
    have hcosα : Real.cos α = ‖A_f - P₀‖ / (v * t) :=
      Real.cos_arccos (by linarith [show (0 : ℝ) ≤ ‖A_f - P₀‖ / (v * t) by positivity])
        ((div_le_one hvt).mpr hd)
    let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ P₀ + (v * s) • unitVec (ψ_P + α)
    let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ x₁ (t / 2) + (v * (s - t / 2)) • unitVec (ψ_P - α)
    refine ⟨fun s ↦ if s ≤ t / 2 then x₁ s else x₂ s,
      fun s ↦ if s ≤ t / 2 then ψ_P + α else ψ_P - α, ?_, ?_⟩
    · refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
        ⟨by simp [x₁, show (0 : ℝ) ≤ t / 2 by linarith], ?_, fun _ _ ↦ trivial, ?_,
          intervalIntegrable_const, {t / 2}, fun s hs ↦ ?_⟩
      · refine ContinuousOn.if ?_
          (continuous_const.add
            ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn
          (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul
            continuous_const)).continuousOn
        rintro s ⟨-, hfr⟩
        change s ∈ frontier (Set.Iic (t / 2)) at hfr
        rw [frontier_Iic, Set.mem_singleton_iff] at hfr; subst hfr; simp [x₂]
      · refine IntervalIntegrable.trans (b := t / 2)
          ((intervalIntegrable_const (c := v • unitVec (ψ_P + α))).congr fun s hs ↦ ?_)
          ((intervalIntegrable_const (c := v • unitVec (ψ_P - α))).congr fun s hs ↦ ?_)
        · rw [Set.uIoc_of_le (by linarith)] at hs; simp [simpleMotionRHS_apply, hs.2]
        · rw [Set.uIoc_of_le (by linarith)] at hs; simp [simpleMotionRHS_apply, not_le.mpr hs.1]
      · rw [Set.mem_sdiff, Finset.coe_singleton, Set.mem_singleton_iff] at hs
        rcases lt_or_gt_of_ne hs.2 with hlt | hgt
        · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), simpleMotionRHS_apply]
          refine (HasDerivAt.congr_of_eventuallyEq ?_
            (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
              (fun τ hτ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hτ.le h))))
          simpa [x₁, one_smul] using
            (((hasDerivAt_id s).const_mul v).smul_const (unitVec (ψ_P + α))).const_add P₀
        · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
            simpleMotionRHS_apply]
          refine (HasDerivAt.congr_of_eventuallyEq ?_
            (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
              (fun τ hτ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ)))))
          simpa [x₂, one_smul] using
            ((((hasDerivAt_id s).sub_const (t / 2)).const_mul v).smul_const
              (unitVec (ψ_P - α))).const_add (x₁ (t / 2))
    · dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      have hx2 : x₂ t = P₀ + (v * (t / 2)) • (unitVec (ψ_P + α) + unitVec (ψ_P - α)) := by
        dsimp [x₂, x₁]; rw [show t - t / 2 = t / 2 by ring, add_assoc, ← smul_add]
      rw [hx2, unitVec_add_add_sub, smul_smul,
        show v * (t / 2) * (2 * Real.cos α) = v * t * Real.cos α by ring,
        hcosα, mul_div_cancel₀ _ hvt.ne', ← hdir]
      abel

/-- **Collision-Course Reachability Reduction (Lemma 1).** For `0 < v_P` and `0 ≤ r`, an initial
Agent position `A₀` belongs to `pursuitEZSet P₀ v_P v_A R r ψ_A` if and only if there exists
`t ∈ [0, R / v_P]` such that `dist (A₀ + (v_A * t) • unitVec ψ_A) P₀ ≤ v_P * t + r`. -/
theorem mem_pursuitEZSet_iff_exists_time {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A : ℝ} (hv_P : 0 < v_P) (hr : 0 ≤ r) :
    A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A ↔
      ∃ t : ℝ, 0 ≤ t ∧ v_P * t ≤ R ∧ dist (A₀ + (v_A * t) • unitVec ψ_A) P₀ ≤ v_P * t + r := by
  rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
  constructor
  · rintro ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
    rw [mem_pursuitNeutralization_iff] at hneut
    have hxA := simpleMotion_const_eq ht0 hA
    have hxP : dist (x_P t) P₀ ≤ v_P * t := by
      rw [dist_eq_norm]; exact simpleMotion_norm_sub_le ht0 hv_P hP
    refine ⟨t, ht0, hhor, ?_⟩
    rw [← hxA]; exact (dist_triangle (x_A t) (x_P t) P₀).trans (by dsimp only at hneut; linarith)
  · rintro ⟨t, ht0, hhor, hdist⟩
    set A_f := A₀ + (v_A * t) • unitVec ψ_A
    rw [dist_eq_norm] at hdist
    by_cases hreach : ‖A_f - P₀‖ ≤ v_P * t
    · obtain ⟨x_P, u_P, hP, hxPt⟩ := exists_piecewise_reach hv_P ht0 P₀ A_f hreach
      refine ⟨t, ht0, hhor, x_P, u_P, fun s ↦ A₀ + (v_A * s) • unitVec ψ_A,
        hP, isPiecewiseAdmissible_constHeading, ?_⟩
      rw [mem_pursuitNeutralization_iff]; dsimp only; rw [hxPt, dist_self]; exact hr
    · push Not at hreach
      obtain ⟨ψ_P, hdir⟩ := exists_unitVec_smul_eq (A_f - P₀)
      refine ⟨t, ht0, hhor, fun s ↦ P₀ + (v_P * s) • unitVec ψ_P, fun _ ↦ ψ_P,
        fun s ↦ A₀ + (v_A * s) • unitVec ψ_A,
        isPiecewiseAdmissible_constHeading, isPiecewiseAdmissible_constHeading, ?_⟩
      rw [mem_pursuitNeutralization_iff]; dsimp only
      have hdiff : A_f - (P₀ + (v_P * t) • unitVec ψ_P) =
          (‖A_f - P₀‖ - v_P * t) • unitVec ψ_P := by
        conv_lhs =>
          rw [show A_f - (P₀ + (v_P * t) • unitVec ψ_P) = (A_f - P₀) - (v_P * t) • unitVec ψ_P by
            abel, hdir, ← sub_smul]
      rw [dist_eq_norm, hdiff, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hreach)]
      linarith

end KinematicReduction

/-! ### Section 2: Usable Part and Terminal Separation-Rate Condition (Lines 314–319) -/

section UsablePart

private lemma inner_vel_unitVec_eq (v_P v_A ψ_A ψ_P : ℝ) :
    inner ℝ (v_A • unitVec ψ_A - v_P • unitVec ψ_P) (unitVec ψ_P) =
      v_A * Real.cos (ψ_P - ψ_A) - v_P := by
  rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_unitVec_eq_cos,
    inner_unitVec_eq_cos, sub_self, Real.cos_zero, Real.cos_sub, Real.cos_sub]
  simp only [starRingEnd_apply, star_trivial]; ring

private lemma inner_vel_capture {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A t ψ_P c : ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcc : IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t P ψ_P)
    (hc_eq : (A₀ + (v_A * t) • unitVec ψ_A) - P₀ = c • unitVec ψ_P) :
    (A₀ + (v_A * t) • unitVec ψ_A) - P t = (c - v_P * t) • unitVec ψ_P ∧
      inner ℝ (v_A • unitVec ψ_A - v_P • unitVec ψ_P)
        ((A₀ + (v_A * t) • unitVec ψ_A) - P t) =
        (c - v_P * t) * (v_A * Real.cos (ψ_P - ψ_A) - v_P) := by
  obtain ⟨ht0, -, hP, -, -⟩ := isCollisionCourseTraj_iff.mp hcc
  have hdiff : (A₀ + (v_A * t) • unitVec ψ_A) - P t = (c - v_P * t) • unitVec ψ_P := by
    rw [simpleMotion_const_eq ht0 hP,
      show (A₀ + (v_A * t) • unitVec ψ_A) - (P₀ + (v_P * t) • unitVec ψ_P) =
        ((A₀ + (v_A * t) • unitVec ψ_A) - P₀) - (v_P * t) • unitVec ψ_P by abel,
      hc_eq, ← sub_smul]
  exact ⟨hdiff, by rw [hdiff, inner_smul_right, inner_vel_unitVec_eq]⟩

/-- **Usable Part for Non-Overshooting Collision-Course Capture (Lines 314–319).** When `0 < v_P`,
`v_P < v_A` (`μ = v_A / v_P > 1`), `0 < r`, and a collision-course capture occurs at `t`
without overshooting the aim point (`c ≥ v_P * t`, so `A_f - P t = r • unitVec ψ_P` as in
`\label{eq:PP_f}`), the separation rate at capture is non-increasing if and only if
`Real.cos (ψ_P - ψ_A) ≤ 1 / (v_A / v_P)` (equivalently
`Real.arccos (1 / (v_A / v_P)) ≤ angleDist ψ_A ψ_P`). -/
theorem pursuit_usable_part_cos_le_inv_mu {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A t ψ_P : ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hv_P : 0 < v_P) (hv : v_P < v_A) (hr : 0 < r)
    (hcc : IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t P ψ_P)
    (hdist : dist (A₀ + (v_A * t) • unitVec ψ_A) (P t) = r)
    (hnonover : ∃ c : ℝ, v_P * t ≤ c ∧ (A₀ + (v_A * t) • unitVec ψ_A) - P₀ = c • unitVec ψ_P) :
    inner ℝ (v_A • unitVec ψ_A - v_P • unitVec ψ_P)
        ((A₀ + (v_A * t) • unitVec ψ_A) - P t) ≤ 0 ↔
      Real.cos (ψ_P - ψ_A) ≤ 1 / (v_A / v_P) := by
  have hv_A : 0 < v_A := by linarith
  obtain ⟨c, hc_ge, hc_eq⟩ := hnonover
  obtain ⟨hdiff, hinner⟩ := inner_vel_capture hcc hc_eq
  have hcr : c - v_P * t = r := by
    have hnorm : ‖(c - v_P * t) • unitVec ψ_P‖ = r := by rw [← hdiff, ← dist_eq_norm, hdist]
    rwa [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hc_ge)] at hnorm
  rw [hinner, hcr]
  constructor
  · intro hle
    have h1 := nonpos_of_mul_nonpos_right hle hr
    rw [one_div, inv_div, le_div_iff₀ hv_A]; linarith
  · intro hcos
    rw [one_div, inv_div, le_div_iff₀ hv_A] at hcos
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)

/-- **Usable Part for Overshooting Collision-Course Capture.** When the Pursuer overshoots the
aim point (`c < v_P * t`, so `A_f - P t = (-r) • unitVec ψ_P`), non-increasing separation rate
at boundary capture holds if and only if `1 / (v_A / v_P) ≤ Real.cos (ψ_P - ψ_A)` (equivalently
`angleDist ψ_A ψ_P ≤ Real.arccos (1 / (v_A / v_P))`). -/
theorem pursuit_usable_part_cos_ge_inv_mu {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A t ψ_P : ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hv_P : 0 < v_P) (hv : v_P < v_A) (hr : 0 < r)
    (hcc : IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t P ψ_P)
    (hdist : dist (A₀ + (v_A * t) • unitVec ψ_A) (P t) = r)
    (hover : ∃ c : ℝ, 0 ≤ c ∧ c < v_P * t ∧
      (A₀ + (v_A * t) • unitVec ψ_A) - P₀ = c • unitVec ψ_P) :
    inner ℝ (v_A • unitVec ψ_A - v_P • unitVec ψ_P)
        ((A₀ + (v_A * t) • unitVec ψ_A) - P t) ≤ 0 ↔
      1 / (v_A / v_P) ≤ Real.cos (ψ_P - ψ_A) := by
  have hv_A : 0 < v_A := by linarith
  obtain ⟨c, -, hc_lt, hc_eq⟩ := hover
  obtain ⟨hdiff, hinner⟩ := inner_vel_capture hcc hc_eq
  have hcr : c - v_P * t = -r := by
    have hnorm : ‖(c - v_P * t) • unitVec ψ_P‖ = r := by rw [← hdiff, ← dist_eq_norm, hdist]
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hc_lt)] at hnorm; linarith
  rw [hinner, hcr]
  constructor
  · intro hle
    have h1 : 0 ≤ v_A * Real.cos (ψ_P - ψ_A) - v_P := by nlinarith
    rw [one_div, inv_div, div_le_iff₀ hv_A]; linarith
  · intro hcos
    rw [one_div, inv_div, div_le_iff₀ hv_A] at hcos; nlinarith

/-- **Touch-and-Go Zero Separation-Rate Boundary (Fig. 3 Caption, Line 362).** In any positive-time
collision-course boundary capture (`dist A_f (P t) = r > 0`), the Pursuer-Agent separation rate is
zero at capture if and only if `Real.cos (ψ_P - ψ_A) = 1 / (v_A / v_P)` (equivalently
`angleDist ψ_A ψ_P = Real.arccos (1 / (v_A / v_P))`). -/
theorem pursuit_usable_part_touchAndGo_iff {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A t ψ_P : ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hv_P : 0 < v_P) (hv : v_P < v_A) (hr : 0 < r) (ht : 0 < t)
    (hcc : IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t P ψ_P)
    (hdist : dist (A₀ + (v_A * t) • unitVec ψ_A) (P t) = r) :
    inner ℝ (v_A • unitVec ψ_A - v_P • unitVec ψ_P)
        ((A₀ + (v_A * t) • unitVec ψ_A) - P t) = 0 ↔
      angleDist ψ_A ψ_P = Real.arccos (1 / (v_A / v_P)) := by
  have hv_A : 0 < v_A := by linarith
  obtain ⟨-, -, -, hcol, -⟩ := isCollisionCourseTraj_iff.mp hcc
  rcases hcol with rfl | ⟨c, -, hc_eq⟩
  · exact absurd ht (lt_irrefl 0)
  obtain ⟨hdiff, hinner⟩ := inner_vel_capture hcc hc_eq
  have hcne : c - v_P * t ≠ 0 := by
    intro h0; rw [dist_eq_norm, hdiff, h0, zero_smul, norm_zero] at hdist; linarith
  have hμ : 1 < v_A / v_P := (one_lt_div hv_P).mpr hv
  have hcos_ang : Real.cos (ψ_P - ψ_A) = Real.cos (angleDist ψ_A ψ_P) := by
    rw [← cos_signedAngleDiff ψ_A ψ_P, ← Real.cos_abs (signedAngleDiff ψ_A ψ_P),
      signedAngleDiff_def, angleDist_def]
  rw [hinner, mul_eq_zero]; simp only [hcne, false_or]
  constructor
  · intro h0
    have hcos : Real.cos (angleDist ψ_A ψ_P) = 1 / (v_A / v_P) := by
      rw [← hcos_ang, one_div, inv_div, eq_div_iff hv_A.ne']; linarith
    rw [← hcos, Real.arccos_cos (angleDist_nonneg ψ_A ψ_P) (angleDist_le_pi ψ_A ψ_P)]
  · intro hang
    have hcos : Real.cos (ψ_P - ψ_A) = 1 / (v_A / v_P) := by
      rw [hcos_ang, hang]
      exact Real.cos_arccos (by linarith [show (0 : ℝ) < 1 / (v_A / v_P) by positivity])
        ((div_le_one (by positivity)).mpr hμ.le)
    rw [hcos, one_div, inv_div]; field_simp [hv_A.ne']; ring

/-- **Counterexample to the Printed Usable-Part Inequality (Line 316).** At `μ = 2` and
`ψ_P^* = 0`, `Real.arccos (1 / 2) = Real.pi / 3 > 1 = Real.cos 0`, so the printed inequality
`\cos \psi_P^* \leq \cos^{-1}(1/\mu)` holds trivially for `ψ_P^* = 0` even though
`Real.cos 0 = 1 > 1 / 2 = 1 / μ` violates the non-overshoot usable-part bound. -/
theorem counterexample_usablePart_paper_ineq :
    Real.arccos ((1 : ℝ) / 2) = Real.pi / 3 ∧
      Real.cos 0 ≤ Real.arccos ((1 : ℝ) / 2) ∧
      ¬ (Real.cos 0 ≤ (1 : ℝ) / 2) := by
  have harc : Real.arccos ((1 : ℝ) / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact ⟨harc, by rw [harc, Real.cos_zero]; linarith [Real.pi_gt_three],
    by rw [Real.cos_zero]; norm_num⟩

end UsablePart

/-! ### Section 3: Law of Sines Travel Distance and Touch-and-Go Boundary -/

section LawOfSinesAndTouchAndGo

/-- **Pursuer Travel Distance from the Law of Sines (`\label{eq:PP_f}`, Lines 320–325).** In the
capture triangle where `(d_P + r) * sin(ξ + ψ_P) = (μ * d_P) * sin ξ`, solving for `d_P` yields
`pursuitTravelDist ξ ψ_P μ r` whenever `μ * sin ξ ≠ sin(ξ + ψ_P)`. -/
theorem pursuitTravelDist_eq_of_lawOfSines {ξ ψ_P μ r d_P : ℝ}
    (hsine : (d_P + r) * Real.sin (ξ + ψ_P) = μ * d_P * Real.sin ξ)
    (hdenom : μ * Real.sin ξ ≠ Real.sin (ξ + ψ_P)) :
    d_P = pursuitTravelDist ξ ψ_P μ r := by
  rw [pursuitTravelDist_apply, eq_div_iff (sub_ne_zero.mpr hdenom)]; linarith

/-- **Geometric Derivation of `pursuitTravelDist` from Planar Capture Vectors.** If `P₀` and `A₀`
have aspect angle `ξ = aspectAngle P₀ A₀ ψ_A` and a straight-line capture occurs with
`A₀ + (μ * d_P) • unitVec ψ_A - P₀ = (d_P + r) • unitVec (ψ_A - ψ_P)`, taking the planar cross
product with `unitVec (ψ_A + ξ)` gives the Law of Sines and hence
`d_P = pursuitTravelDist ξ ψ_P μ r`. -/
theorem pursuitTravelDist_eq_of_collisionCourse {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {ψ_A ψ_P μ r d_P : ℝ}
    (hcap : A₀ + (μ * d_P) • unitVec ψ_A - P₀ = (d_P + r) • unitVec (ψ_A - ψ_P))
    (hdenom : μ * Real.sin (aspectAngle P₀ A₀ ψ_A) ≠
      Real.sin (aspectAngle P₀ A₀ ψ_A + ψ_P)) :
    d_P = pursuitTravelDist (aspectAngle P₀ A₀ ψ_A) ψ_P μ r := by
  set ξ := aspectAngle P₀ A₀ ψ_A
  have hPA : P₀ - A₀ = dist P₀ A₀ • unitVec (ξ + ψ_A) := by
    rw [sub_eq_dist_smul_planarRot_aspectAngle P₀ A₀ ψ_A, planarRot_unitVec]
  have hvec : (d_P + r) • unitVec (ψ_A - ψ_P) =
      (μ * d_P) • unitVec ψ_A - dist P₀ A₀ • unitVec (ξ + ψ_A) := by rw [← hcap, ← hPA]; abel
  have hcross := congrArg (fun v ↦ EuclideanGeometry.planarCross v (unitVec (ξ + ψ_A))) hvec
  simp only [EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_sub_left,
    EuclideanGeometry.planarCross_self, mul_zero, sub_zero, planarCross_unitVec_eq_sin,
    show (ξ + ψ_A) - (ψ_A - ψ_P) = ξ + ψ_P by ring,
    show (ξ + ψ_A) - ψ_A = ξ by ring] at hcross
  exact pursuitTravelDist_eq_of_lawOfSines hcross hdenom

private lemma cos_arccos_inv_of_gt_one {μ : ℝ} (hμ : 1 < μ) :
    Real.cos (Real.arccos (1 / μ)) = 1 / μ :=
  Real.cos_arccos (by linarith [show (0 : ℝ) < 1 / μ by positivity])
    ((div_le_one (by positivity)).mpr hμ.le)

private lemma sin_arccos_inv_of_gt_one {μ : ℝ} (hμ : 1 < μ) :
    Real.sin (Real.arccos (1 / μ)) = Real.sqrt (μ ^ 2 - 1) / μ := by
  rw [Real.sin_arccos]
  have h1 : 1 - (1 / μ) ^ 2 = (μ ^ 2 - 1) / μ ^ 2 := by field_simp [show μ ≠ 0 by positivity]
  rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by positivity)]

private lemma pi_div_two_sub_arccos_inv_eq {μ : ℝ} (hμ : 1 < μ) :
    Real.pi / 2 - Real.arccos (1 / μ) = Real.arccos (Real.sqrt (μ ^ 2 - 1) / μ) := by
  rw [← Real.arcsin_eq_pi_div_two_sub_arccos,
    ← Real.arccos_cos (Real.arcsin_nonneg.mpr (by positivity))
      ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])),
    Real.cos_arcsin, ← Real.sin_arccos, sin_arccos_inv_of_gt_one hμ]

private lemma touchGoDenom_eq_neg_cos {μ : ℝ} (hμ : 1 < μ) (θ : ℝ) :
    μ * Real.sin θ - Real.sin (θ + Real.arccos (1 / μ)) =
      -Real.sqrt (μ ^ 2 - 1) * Real.cos (θ + Real.arccos (1 / μ)) := by
  rw [Real.sin_add, Real.cos_add, cos_arccos_inv_of_gt_one hμ, sin_arccos_inv_of_gt_one hμ]
  have hsq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  field_simp [show μ ≠ 0 by positivity]; linear_combination -Real.sin θ * hsq

private lemma touchGoDenom_eq_linear_comb {μ : ℝ} (hμ : 1 < μ) (θ : ℝ) :
    μ * Real.sin θ - Real.sin (θ + Real.arccos (1 / μ)) =
      (Real.sqrt (μ ^ 2 - 1) / μ) * (Real.sqrt (μ ^ 2 - 1) * Real.sin θ - Real.cos θ) := by
  rw [touchGoDenom_eq_neg_cos hμ θ, Real.cos_add, cos_arccos_inv_of_gt_one hμ,
    sin_arccos_inv_of_gt_one hμ]; ring

/-- **Positivity of the Touch-and-Go Denominator.** For `1 < μ` and
`θ ∈ (π / 2 - arccos(1 / μ), π - arccos(1 / μ)]`, both forms of the touch-and-go denominator are
strictly positive. -/
theorem touchGoDenom_pos {μ θ : ℝ} (hμ : 1 < μ)
    (hθ : θ ∈ Set.Ioc (Real.pi / 2 - Real.arccos (1 / μ)) (Real.pi - Real.arccos (1 / μ))) :
    0 < μ * Real.sin θ - Real.sin (θ + Real.arccos (1 / μ)) ∧
      0 < Real.sqrt (μ ^ 2 - 1) * Real.sin θ - Real.cos θ := by
  have hsqrt : 0 < Real.sqrt (μ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hcos : Real.cos (θ + Real.arccos (1 / μ)) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hd1 : 0 < μ * Real.sin θ - Real.sin (θ + Real.arccos (1 / μ)) := by
    rw [touchGoDenom_eq_neg_cos hμ θ]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos hsqrt) hcos
  refine ⟨hd1, ?_⟩
  rw [touchGoDenom_eq_linear_comb hμ θ] at hd1; exact pos_of_mul_pos_right hd1 (by positivity)

/-- **Simplified Touch-and-Go Boundary Formula (`\label{eq:ρ_pursuit_slow_touchandgo}`,
Lines 327–332).** For `1 < μ`, expanding `sin(|ξ| + arccos(1 / μ))` simplifies
`pursuitTouchGoRho ξ μ r` to `r * μ / (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|)`. -/
theorem pursuitTouchGoRho_eq_of_arccos {ξ μ r : ℝ} (hμ : 1 < μ) :
    pursuitTouchGoRho ξ μ r =
      r * μ / (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|) := by
  rw [pursuitTouchGoRho_apply, touchGoDenom_eq_linear_comb hμ |ξ|]
  have hsqrt : Real.sqrt (μ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  by_cases hden : Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ| = 0
  · simp only [hden, mul_zero, div_zero]
  · field_simp [hsqrt, show μ ≠ 0 by positivity, hden]

/-- **Maximum Slow-Pursuer Aspect Angle Endpoint (`ξ_max = π - arccos(1 / μ)`, Line 341).** For
`1 < μ`, evaluating `pursuitTouchGoRho` at `Real.pi - Real.arccos (1 / μ)` yields `r`. -/
theorem pursuitTouchGoRho_at_pi_sub_arccos {μ r : ℝ} (hμ : 1 < μ) :
    pursuitTouchGoRho (Real.pi - Real.arccos (1 / μ)) μ r = r := by
  have harc_lt : Real.arccos (1 / μ) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  have habs : |Real.pi - Real.arccos (1 / μ)| = Real.pi - Real.arccos (1 / μ) :=
    abs_of_pos (by linarith [Real.pi_pos])
  rw [pursuitTouchGoRho_apply, habs, touchGoDenom_eq_neg_cos hμ,
    show Real.pi - Real.arccos (1 / μ) + Real.arccos (1 / μ) = Real.pi by ring,
    Real.cos_pi, mul_neg_one, neg_neg]
  field_simp [(Real.sqrt_pos.mpr (by nlinarith : 0 < μ ^ 2 - 1)).ne']

end LawOfSinesAndTouchAndGo

/-! ### Section 4: Crossover Aspect Angle (`\label{eq:ξ_crossover}`, Lines 334–339) -/

section CrossoverAngle

private noncomputable def crossoverNum (μ R r : ℝ) : ℝ := R * (μ ^ 2 - 1) - r

private noncomputable def crossoverDen (μ R r : ℝ) : ℝ :=
  μ * R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2)

private lemma crossoverDen_pos {μ R : ℝ} (hμ : 1 < μ) (hR : 0 < R) (r : ℝ) :
    0 < crossoverDen μ R r := by
  unfold crossoverDen
  have hrad : 0 < μ ^ 2 - 1 + r ^ 2 / R ^ 2 := by
    nlinarith [div_nonneg (sq_nonneg r) (sq_nonneg R)]
  exact mul_pos (mul_pos (by positivity) hR) (Real.sqrt_pos.mpr hrad)

private lemma crossoverDen_sq {μ R : ℝ} (hμ : 1 < μ) (hR : 0 < R) (r : ℝ) :
    crossoverDen μ R r ^ 2 = μ ^ 2 * R ^ 2 * (μ ^ 2 - 1) + μ ^ 2 * r ^ 2 := by
  unfold crossoverDen
  have hrad : 0 ≤ μ ^ 2 - 1 + r ^ 2 / R ^ 2 := by nlinarith [div_nonneg (sq_nonneg r) (sq_nonneg R)]
  rw [mul_pow, Real.sq_sqrt hrad]; field_simp [hR.ne']

private lemma crossoverDen_sq_sub_num_sq {μ R : ℝ} (hμ : 1 < μ) (hR : 0 < R) (r : ℝ) :
    crossoverDen μ R r ^ 2 - crossoverNum μ R r ^ 2 = (μ ^ 2 - 1) * (R + r) ^ 2 := by
  rw [crossoverDen_sq hμ hR r]; unfold crossoverNum; ring

private lemma abs_crossoverNum_lt_den {μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r) :
    |crossoverNum μ R r| < crossoverDen μ R r := by
  have hden := crossoverDen_pos hμ hR r
  rw [← sq_lt_sq₀ (abs_nonneg _) hden.le, sq_abs]
  have hdiff := crossoverDen_sq_sub_num_sq hμ hR r
  have hpos : 0 < (μ ^ 2 - 1) * (R + r) ^ 2 := mul_pos (by nlinarith) (sq_pos_of_pos (by linarith))
  linarith

private lemma cos_pursuitCrossoverAngle {μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r) :
    Real.cos (pursuitCrossoverAngle μ R r) = crossoverNum μ R r / crossoverDen μ R r := by
  have habs := abs_lt.mp (abs_crossoverNum_lt_den hμ hR hr)
  have hden := crossoverDen_pos hμ hR r
  rw [pursuitCrossoverAngle_apply]
  change Real.cos (Real.arccos (crossoverNum μ R r / crossoverDen μ R r)) = _
  exact Real.cos_arccos (by rw [le_div_iff₀ hden]; linarith [habs.1])
    ((div_le_one hden).mpr habs.2.le)

private lemma sin_pursuitCrossoverAngle {μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r) :
    Real.sin (pursuitCrossoverAngle μ R r) =
      Real.sqrt (μ ^ 2 - 1) * (R + r) / crossoverDen μ R r := by
  have hden := crossoverDen_pos hμ hR r
  rw [pursuitCrossoverAngle_apply]
  change Real.sin (Real.arccos (crossoverNum μ R r / crossoverDen μ R r)) = _
  rw [Real.sin_arccos]
  have h1 : 1 - (crossoverNum μ R r / crossoverDen μ R r) ^ 2 =
      (Real.sqrt (μ ^ 2 - 1) * (R + r) / crossoverDen μ R r) ^ 2 := by
    rw [div_pow, one_sub_div (sq_pos_of_pos hden).ne', crossoverDen_sq_sub_num_sq hμ hR r, div_pow,
      mul_pow, Real.sq_sqrt (by nlinarith)]
  rw [h1, Real.sqrt_sq (by positivity)]

private lemma fastRho_at_crossover {μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r) :
    pursuitFastRho (pursuitCrossoverAngle μ R r) μ R r = crossoverDen μ R r / μ := by
  have hden := crossoverDen_pos hμ hR r
  rw [pursuitFastRho_eq_sqrt_sin (by positivity) hR, cos_pursuitCrossoverAngle hμ hR hr,
    sin_pursuitCrossoverAngle hμ hR hr]
  have hrad : (R + r) ^ 2 -
      (μ * R * (Real.sqrt (μ ^ 2 - 1) * (R + r) / crossoverDen μ R r)) ^ 2 =
      ((R + r) * μ * r / crossoverDen μ R r) ^ 2 := by
    have hd_sq := crossoverDen_sq hμ hR r
    have hsqrt_sq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    field_simp [hden.ne']; rw [hd_sq, hsqrt_sq]; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  have hnum_id : μ * R * crossoverNum μ R r + (R + r) * μ * r = crossoverDen μ R r ^ 2 / μ := by
    rw [crossoverDen_sq hμ hR r]; unfold crossoverNum; field_simp [show μ ≠ 0 by positivity]; ring
  rw [show μ * R * (crossoverNum μ R r / crossoverDen μ R r) +
      (R + r) * μ * r / crossoverDen μ R r =
      (μ * R * crossoverNum μ R r + (R + r) * μ * r) / crossoverDen μ R r by ring, hnum_id]
  field_simp [hden.ne']

/-- **Open-Interval Localization of the Crossover Aspect Angle.** For
`1 < μ`, `0 < R`, and `0 ≤ r`, the crossover aspect angle `pursuitCrossoverAngle μ R r` lies
strictly in `(0, π - arccos(1 / μ))`. -/
theorem pursuitCrossoverAngle_mem_Ioo {μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r) :
    pursuitCrossoverAngle μ R r ∈ Set.Ioo 0 (Real.pi - Real.arccos (1 / μ)) := by
  have habs := abs_lt.mp (abs_crossoverNum_lt_den hμ hR hr)
  have hden := crossoverDen_pos hμ hR r
  have hc_lt_one : crossoverNum μ R r / crossoverDen μ R r < 1 := (div_lt_one hden).mpr habs.2
  have hneg_inv_lt_c : -(1 / μ) < crossoverNum μ R r / crossoverDen μ R r := by
    rw [← neg_div, div_lt_div_iff₀ (by positivity) hden]
    by_cases hN : 0 ≤ crossoverNum μ R r
    · nlinarith
    · push Not at hN
      have hr_gt : R * (μ ^ 2 - 1) < r := by unfold crossoverNum at hN; linarith
      have hsq : (μ * crossoverNum μ R r) ^ 2 < crossoverDen μ R r ^ 2 := by
        rw [crossoverDen_sq hμ hR r]; unfold crossoverNum
        have hμ1 : 0 < μ ^ 2 - 1 := by nlinarith
        have hRμ : 0 < R * (μ ^ 2 - 1) := mul_pos hR hμ1
        have h1 : (R * (μ ^ 2 - 1) - r) ^ 2 < r ^ 2 := by nlinarith
        nlinarith [show 0 < μ ^ 2 * R ^ 2 * (μ ^ 2 - 1) by positivity,
          sq_pos_of_pos (show 0 < μ by positivity)]
      have hlt : |μ * crossoverNum μ R r| < crossoverDen μ R r := by
        rw [← sq_lt_sq₀ (abs_nonneg _) hden.le, sq_abs]; exact hsq
      linarith [(abs_lt.mp hlt).1]
  rw [pursuitCrossoverAngle_apply, Set.mem_Ioo, ← Real.arccos_neg (1 / μ)]
  exact ⟨Real.arccos_pos.mpr hc_lt_one, Real.arccos_lt_arccos
    (by linarith [show (1 : ℝ) / μ ≤ 1 from (div_le_one (by positivity)).mpr hμ.le])
    hneg_inv_lt_c hc_lt_one.le⟩

/-- **Strict Separation of the Crossover Angle from the Touch-and-Go Singularity.** For `1 < μ`,
`0 < R`, and `0 < r`, `Real.pi / 2 - Real.arccos (1 / μ) < pursuitCrossoverAngle μ R r`. -/
theorem pursuitCrossoverAngle_gt_pi_div_two_sub_arccos {μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 < r) :
    Real.pi / 2 - Real.arccos (1 / μ) < pursuitCrossoverAngle μ R r := by
  have hden := crossoverDen_pos hμ hR r
  have hsqrt : 0 < Real.sqrt (μ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hlt : crossoverNum μ R r / crossoverDen μ R r < Real.sqrt (μ ^ 2 - 1) / μ := by
    rw [div_lt_div_iff₀ hden (by positivity)]
    by_cases hN : crossoverNum μ R r ≤ 0
    · nlinarith [mul_pos hden hsqrt]
    · push Not at hN
      have hr_lt : r < R * (μ ^ 2 - 1) := by unfold crossoverNum at hN; linarith
      have hsq : (μ * crossoverNum μ R r) ^ 2 <
          (crossoverDen μ R r * Real.sqrt (μ ^ 2 - 1)) ^ 2 := by
        have hrhs : (crossoverDen μ R r * Real.sqrt (μ ^ 2 - 1)) ^ 2 =
            crossoverDen μ R r ^ 2 * (μ ^ 2 - 1) := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        rw [mul_pow, hrhs, crossoverDen_sq hμ hR r]; unfold crossoverNum
        have h2 : 0 < 2 * R * (μ ^ 2 - 1) + r * (μ ^ 2 - 2) := by
          by_cases hμ2 : 2 ≤ μ ^ 2
          · nlinarith
          · push Not at hμ2
            nlinarith [mul_lt_mul_of_neg_right hr_lt (show μ ^ 2 - 2 < 0 by linarith)]
        have h3 : 0 < μ ^ 2 * r * (2 * R * (μ ^ 2 - 1) + r * (μ ^ 2 - 2)) :=
          mul_pos (by positivity) h2
        linarith
      have hlt_abs : |μ * crossoverNum μ R r| < crossoverDen μ R r * Real.sqrt (μ ^ 2 - 1) := by
        rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs]; exact hsq
      linarith [(abs_lt.mp hlt_abs).2]
  rw [pi_div_two_sub_arccos_inv_eq hμ, pursuitCrossoverAngle_apply]
  change Real.arccos (Real.sqrt (μ ^ 2 - 1) / μ) <
    Real.arccos (crossoverNum μ R r / crossoverDen μ R r)
  have habs := abs_crossoverNum_lt_den hμ hR hr.le
  rw [abs_lt] at habs
  have hle_one : Real.sqrt (μ ^ 2 - 1) / μ ≤ 1 := by
    rw [div_le_one (by positivity), ← sq_le_sq₀ (by positivity) (by positivity),
      Real.sq_sqrt (by nlinarith)]
    linarith
  exact Real.arccos_lt_arccos ((le_div_iff₀ hden).mpr (by linarith [habs.1])) hlt hle_one

/-- **Exact Crossover Matching (`\label{eq:ξ_crossover}`, Line 334).** For `1 < μ`, `0 < R`, and
`0 < r`, when `|ξ| = pursuitCrossoverAngle μ R r`, `pursuitFastRho ξ μ R r` and
`pursuitTouchGoRho ξ μ r` are equal (both equaling `R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2)`). -/
theorem pursuitFastRho_eq_pursuitTouchGoRho_at_crossover {ξ μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 < r) (hξ : |ξ| = pursuitCrossoverAngle μ R r) :
    pursuitFastRho ξ μ R r = pursuitTouchGoRho ξ μ r := by
  have hden := crossoverDen_pos hμ hR r
  have heven : pursuitFastRho ξ μ R r = pursuitFastRho |ξ| μ R r := by
    rcases le_total 0 ξ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, pursuitFastRho_neg]
  have hfast : pursuitFastRho ξ μ R r = crossoverDen μ R r / μ := by
    rw [heven, hξ]; exact fastRho_at_crossover hμ hR hr.le
  have htg : pursuitTouchGoRho ξ μ r = crossoverDen μ R r / μ := by
    rw [pursuitTouchGoRho_eq_of_arccos hμ, hξ, sin_pursuitCrossoverAngle hμ hR hr.le,
      cos_pursuitCrossoverAngle hμ hR hr.le]
    have hden_id : Real.sqrt (μ ^ 2 - 1) *
        (Real.sqrt (μ ^ 2 - 1) * (R + r) / crossoverDen μ R r) -
        crossoverNum μ R r / crossoverDen μ R r = r * μ ^ 2 / crossoverDen μ R r := by
      have hsqrt_sq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      unfold crossoverNum; field_simp [hden.ne']; linear_combination (R + r) * hsqrt_sq
    rw [hden_id]
    field_simp [hden.ne', hr.ne', show μ ≠ 0 by positivity]
  rw [hfast, htg]

/-- **Counterexample to the Printed Crossover Angle Formula (`\label{eq:ξ_crossover}`, Line 338).**
At `μ = 2, R = 1, r = 0`, the true crossover angle is `pursuitCrossoverAngle 2 1 0 = Real.pi / 6`,
whereas the printed formula evaluates `Real.sin (1 / 2) ≠ Real.pi / 6` (applying `\sin` instead of
`\arcsin` to `\sin(\pi / 6) = 1 / 2`). Moreover, at `μ = 2, R = 1, r = 5` (where
`R (μ^2 - 1) < r`), `Real.pi / 2 < pursuitCrossoverAngle 2 1 5`, so even replacing `\sin` by
`\arcsin` fails. -/
theorem counterexample_pursuitPaperCrossoverAngle :
    pursuitCrossoverAngle 2 1 0 = Real.pi / 6 ∧
      pursuitPaperCrossoverAngle 2 1 0 = Real.sin (1 / 2) ∧
      pursuitPaperCrossoverAngle 2 1 0 ≠ pursuitCrossoverAngle 2 1 0 ∧
      Real.pi / 2 < pursuitCrossoverAngle 2 1 5 := by
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc0 : pursuitCrossoverAngle 2 1 0 = Real.pi / 6 := by
    rw [pursuitCrossoverAngle_apply]
    have harg0 : ((1 : ℝ) * (2 ^ 2 - 1) - 0) /
        (2 * 1 * Real.sqrt (2 ^ 2 - 1 + 0 ^ 2 / 1 ^ 2)) = Real.sqrt 3 / 2 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      norm_num; field_simp [hsqrt3]; linarith
    rw [harg0, ← Real.cos_pi_div_six,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hp0 : pursuitPaperCrossoverAngle 2 1 0 = Real.sin (1 / 2) := by
    rw [pursuitPaperCrossoverAngle_apply]
    have hargp : ((1 : ℝ) + 0) * Real.sqrt (2 ^ 2 - 1) /
        (2 * 1 * Real.sqrt (2 ^ 2 - 1 + 0 ^ 2 / 1 ^ 2)) = 1 / 2 := by
      norm_num; field_simp [hsqrt3]
    rw [hargp]
  have hne : pursuitPaperCrossoverAngle 2 1 0 ≠ pursuitCrossoverAngle 2 1 0 := by
    rw [hc0, hp0]
    linarith [Real.sin_lt (show (0 : ℝ) < 1 / 2 by norm_num), Real.pi_gt_three]
  have hc5 : Real.pi / 2 < pursuitCrossoverAngle 2 1 5 := by
    rw [pursuitCrossoverAngle_apply, Real.pi_div_two_lt_arccos]
    have hnum5 : (1 : ℝ) * (2 ^ 2 - 1) - 5 = -2 := by norm_num
    rw [hnum5]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact ⟨hc0, hp0, hne, hc5⟩

end CrossoverAngle

/-! ### Section 5: Complete Piecewise Slow-Pursuer EZ -/

section SlowPursuerEZ

private noncomputable def slowQuad (μ r ρ ξ s : ℝ) : ℝ :=
  (1 - 1 / μ ^ 2) * s ^ 2 - 2 * (ρ * Real.cos |ξ| + r / μ) * s + (ρ ^ 2 - r ^ 2)

private lemma dist_le_iff_slowQuad_le {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A r ψ_A s : ℝ} (hv_P : 0 < v_P) (hv : v_P < v_A) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (A₀ + s • unitVec ψ_A) P₀ ≤ s / (v_A / v_P) + r ↔
      slowQuad (v_A / v_P) r (dist P₀ A₀) (aspectAngle P₀ A₀ ψ_A) s ≤ 0 := by
  set μ := v_A / v_P
  set ρ := dist P₀ A₀
  set ξ := aspectAngle P₀ A₀ ψ_A
  have hμ : 1 < μ := (one_lt_div hv_P).mpr hv
  rw [← sq_le_sq₀ dist_nonneg (by positivity), dist_eq_norm]
  have hPA : P₀ - A₀ = ρ • unitVec (ξ + ψ_A) := by
    rw [sub_eq_dist_smul_planarRot_aspectAngle P₀ A₀ ψ_A, planarRot_unitVec]
  have hvec : A₀ + s • unitVec ψ_A - P₀ = s • unitVec ψ_A - ρ • unitVec (ξ + ψ_A) := by
    rw [← hPA]; abel
  have hnorm_sq :
      ‖A₀ + s • unitVec ψ_A - P₀‖ ^ 2 = ρ ^ 2 - 2 * ρ * s * Real.cos |ξ| + s ^ 2 := by
    rw [hvec, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_unitVec, norm_unitVec,
      inner_unitVec_eq_cos, inner_unitVec_eq_cos,
      show Real.cos (ψ_A - (ξ + ψ_A)) = Real.cos |ξ| by
        rw [show ψ_A - (ξ + ψ_A) = -ξ by ring, Real.cos_neg, Real.cos_abs],
      show Real.cos (ξ + ψ_A - ψ_A) = Real.cos |ξ| by rw [add_sub_cancel_right, Real.cos_abs]]
    simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]; ring
  rw [hnorm_sq]; unfold slowQuad
  constructor <;> intro h <;> linarith [show (s / μ + r) ^ 2 =
    (1 / μ ^ 2) * s ^ 2 + 2 * (r / μ) * s + r ^ 2 by ring]

private lemma slowQuad_zero (μ r ρ ξ : ℝ) :
    slowQuad μ r ρ ξ 0 = ρ ^ 2 - r ^ 2 := by unfold slowQuad; ring

private lemma one_sub_inv_sq_pos {μ : ℝ} (hμ : 1 < μ) : 0 < 1 - 1 / μ ^ 2 := by
  have : 1 / μ ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  linarith

private lemma slowQuad_mul_R_eq_mul {μ R r ρ ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hrad : 0 ≤ (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2) :
    slowQuad μ r ρ ξ (μ * R) =
      (ρ - pursuitFastRho ξ μ R r) *
        (ρ - (μ * R * Real.cos ξ - Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2))) := by
  unfold slowQuad
  rw [pursuitFastRho_eq_sqrt_sin (by positivity) hR, Real.cos_abs]
  have hrad' : 0 ≤ (R + r) ^ 2 - μ ^ 2 * R ^ 2 * Real.sin ξ ^ 2 := by convert hrad using 2; ring
  have hsq : Real.sqrt ((R + r) ^ 2 - μ ^ 2 * R ^ 2 * Real.sin ξ ^ 2) ^ 2 =
      (R + r) ^ 2 - μ ^ 2 * R ^ 2 * Real.sin ξ ^ 2 := Real.sq_sqrt hrad'
  have htrig : Real.cos ξ ^ 2 + Real.sin ξ ^ 2 = 1 := Real.cos_sq_add_sin_sq ξ
  rw [show (μ * R * Real.sin ξ) ^ 2 = μ ^ 2 * R ^ 2 * Real.sin ξ ^ 2 by ring]
  field_simp [show μ ≠ 0 by positivity]
  rw [show (ρ - (μ * R * Real.cos ξ +
      Real.sqrt ((R + r) ^ 2 - μ ^ 2 * R ^ 2 * Real.sin ξ ^ 2))) *
      (ρ - (μ * R * Real.cos ξ -
      Real.sqrt ((R + r) ^ 2 - μ ^ 2 * R ^ 2 * Real.sin ξ ^ 2))) =
      (ρ - μ * R * Real.cos ξ) ^ 2 -
        Real.sqrt ((R + r) ^ 2 - μ ^ 2 * R ^ 2 * Real.sin ξ ^ 2) ^ 2 by ring,
    hsq, show Real.sin ξ ^ 2 = 1 - Real.cos ξ ^ 2 by linear_combination htrig]
  ring

private lemma slowQuad_vertex {μ r ρ ξ : ℝ} (hμ : 1 < μ) :
    slowQuad μ r ρ ξ ((ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2)) =
      (ρ ^ 2 - r ^ 2) - (ρ * Real.cos |ξ| + r / μ) ^ 2 / (1 - 1 / μ ^ 2) := by
  unfold slowQuad; field_simp [(one_sub_inv_sq_pos hμ).ne']; ring

private lemma slowQuad_ge_vertex {μ r ρ ξ s : ℝ} (hμ : 1 < μ) :
    slowQuad μ r ρ ξ ((ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2)) ≤ slowQuad μ r ρ ξ s := by
  rw [slowQuad_vertex hμ]
  have ha_pos := one_sub_inv_sq_pos hμ
  set a := 1 - 1 / μ ^ 2
  set b := ρ * Real.cos |ξ| + r / μ
  have hsq : 0 ≤ a * (s - b / a) ^ 2 := mul_nonneg ha_pos.le (sq_nonneg _)
  unfold slowQuad
  have hid : a * s ^ 2 - 2 * b * s + (ρ ^ 2 - r ^ 2) - ((ρ ^ 2 - r ^ 2) - b ^ 2 / a) =
      a * (s - b / a) ^ 2 := by field_simp [ha_pos.ne']; ring
  linarith

private lemma slowQuad_vertex_le_iff {μ r ρ ξ : ℝ} (hμ : 1 < μ) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hξ : |ξ| ≤ Real.pi) (hb : 0 < ρ * Real.cos |ξ| + r / μ) :
    slowQuad μ r ρ ξ ((ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2)) ≤ 0 ↔
      (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|) * ρ ≤ μ * r := by
  rw [slowQuad_vertex hμ, sub_nonpos, le_div_iff₀ (one_sub_inv_sq_pos hμ)]
  have hsin_nonneg : 0 ≤ Real.sin |ξ| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg ξ) hξ
  have hpos_fac : 0 < (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| + Real.cos |ξ|) * ρ + μ * r := by
    have h1 : r ≤ μ * r := by nlinarith
    have hr_le : r / μ ≤ μ * r := (div_le_iff₀ (by positivity)).mpr (h1.trans (by nlinarith))
    rw [show (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| + Real.cos |ξ|) * ρ + μ * r =
      Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| * ρ + (ρ * Real.cos |ξ| + μ * r) by ring]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsin_nonneg) hρ) (by linarith)
  have hident : μ ^ 2 * ((ρ ^ 2 - r ^ 2) * (1 - 1 / μ ^ 2) - (ρ * Real.cos |ξ| + r / μ) ^ 2) =
      ((Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|) * ρ - μ * r) *
        ((Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| + Real.cos |ξ|) * ρ + μ * r) := by
    have hsq1 : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have htrig : Real.cos |ξ| ^ 2 + Real.sin |ξ| ^ 2 = 1 := Real.cos_sq_add_sin_sq |ξ|
    have h1 : μ ^ 2 * ((ρ ^ 2 - r ^ 2) * (1 - 1 / μ ^ 2) - (ρ * Real.cos |ξ| + r / μ) ^ 2) =
        (ρ ^ 2 - r ^ 2) * (μ ^ 2 - 1) - (μ * ρ * Real.cos |ξ| + r) ^ 2 := by
      field_simp [show μ ≠ 0 by positivity]
    rw [h1]; linear_combination -ρ ^ 2 * (μ ^ 2 - 1) * htrig - ρ ^ 2 * Real.sin |ξ| ^ 2 * hsq1
  constructor
  · intro hle
    have hmul : ((Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|) * ρ - μ * r) *
        ((Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| + Real.cos |ξ|) * ρ + μ * r) ≤ 0 := by
      rw [← hident]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) (sub_nonpos.mpr hle)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul hpos_fac)
  · intro hfac
    have hmul :
        μ ^ 2 * ((ρ ^ 2 - r ^ 2) * (1 - 1 / μ ^ 2) - (ρ * Real.cos |ξ| + r / μ) ^ 2) ≤ 0 := by
      rw [hident]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfac) hpos_fac.le
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul (sq_pos_of_pos (by positivity)))

private lemma touchGo_crossover_cross_identity {μ R r θ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) :
    (Real.sqrt (μ ^ 2 - 1) * Real.sin θ - Real.cos θ) * (R * (μ ^ 2 - 1) - r) -
      μ ^ 2 * r * Real.cos θ =
      Real.sqrt (μ ^ 2 - 1) * crossoverDen μ R r *
        Real.sin (θ - pursuitCrossoverAngle μ R r) := by
  rw [Real.sin_sub, cos_pursuitCrossoverAngle hμ hR hr, sin_pursuitCrossoverAngle hμ hR hr]
  have hden := crossoverDen_pos hμ hR r
  have hsqrt_sq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  unfold crossoverNum; field_simp [hden.ne']; linear_combination (R + r) * Real.cos θ * hsqrt_sq

private lemma touchGo_crossover_cross_le {μ R r ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r)
    (hξ : |ξ| ≤ pursuitCrossoverAngle μ R r) :
    (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|) *
      (R * (μ ^ 2 - 1) - r) - μ ^ 2 * r * Real.cos |ξ| ≤ 0 := by
  rw [touchGo_crossover_cross_identity hμ hR hr]
  have hmem_c := pursuitCrossoverAngle_mem_Ioo hμ hR hr
  have harc_pos : 0 < Real.arccos (1 / μ) :=
    Real.arccos_pos.mpr ((div_lt_one (by positivity)).mpr hμ)
  have hsin_np : Real.sin (|ξ| - pursuitCrossoverAngle μ R r) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
      (by linarith [abs_nonneg ξ, hmem_c.2, harc_pos, Real.pi_pos])
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.sqrt_nonneg _) (crossoverDen_pos hμ hR r).le) hsin_np

private lemma cos_pos_of_touchGoFactor_nonpos {μ ξ : ℝ} (hμ : 1 < μ) (hξ_pi : |ξ| ≤ Real.pi)
    (hM : Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ| ≤ 0) :
    0 < Real.cos |ξ| := by
  have hnn : 0 ≤ Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg ξ) hξ_pi)
  by_contra hc0; push Not at hc0
  have heq0 : Real.cos |ξ| = 0 := le_antisymm hc0 (by linarith)
  have hsin0 : Real.sin |ξ| = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith) (Real.sqrt_pos.mpr (by nlinarith)))
    (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg ξ) hξ_pi)
  have htrig := Real.cos_sq_add_sin_sq |ξ|
  rw [heq0, hsin0] at htrig; norm_num at htrig

private lemma b_lt_aR_iff {μ R r ρ ξ : ℝ} (hμ : 1 < μ) :
    ρ * Real.cos |ξ| + r / μ < μ * R * (1 - 1 / μ ^ 2) ↔
      μ * ρ * Real.cos |ξ| + r < R * (μ ^ 2 - 1) := by
  have h1 : ρ * Real.cos |ξ| + r / μ = (μ * ρ * Real.cos |ξ| + r) / μ := by
    field_simp [show μ ≠ 0 by positivity]
  have h2 : μ * R * (1 - 1 / μ ^ 2) = (R * (μ ^ 2 - 1)) / μ := by
    field_simp [show μ ≠ 0 by positivity]
  rw [h1, h2, div_lt_div_iff_of_pos_right (by positivity)]

private lemma fastRho_radicand_nonneg_of_le_crossover {μ R r ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hξ : |ξ| ≤ pursuitCrossoverAngle μ R r) :
    0 ≤ (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 := by
  rw [sub_nonneg]
  by_cases hr_ge : R * (μ ^ 2 - 1) ≤ r
  · have hμR : μ * R ≤ R + r := by nlinarith [show μ - 1 < μ ^ 2 - 1 by nlinarith]
    have hsin_sq : Real.sin ξ ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_sin_le_one ξ)]
    have h1 : (μ * R * Real.sin ξ) ^ 2 ≤ (μ * R) ^ 2 := by
      nlinarith [show (μ * R * Real.sin ξ) ^ 2 = (μ * R) ^ 2 * Real.sin ξ ^ 2 by ring,
        sq_nonneg (μ * R)]
    exact h1.trans ((sq_le_sq₀ (by positivity) (by linarith)).mpr hμR)
  · push Not at hr_ge
    set ξ_c := pursuitCrossoverAngle μ R r
    have hmem := pursuitCrossoverAngle_mem_Ioo hμ hR hr
    have harc_pos : 0 < Real.arccos (1 / μ) :=
      Real.arccos_pos.mpr ((div_lt_one (by positivity)).mpr hμ)
    have hcos_c_pos : 0 < Real.cos ξ_c := by
      rw [cos_pursuitCrossoverAngle hμ hR hr]
      exact div_pos (by unfold crossoverNum; linarith) (crossoverDen_pos hμ hR r)
    have hξc_lt_half : ξ_c < Real.pi / 2 := by
      by_contra hge; push Not at hge
      have := (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [hmem.2, harc_pos, Real.pi_pos]) hge).trans Real.cos_pi_div_two.le
      linarith
    have hsin_le : Real.sin |ξ| ≤ Real.sin ξ_c :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ξ]) hξc_lt_half.le hξ
    have hsin_sq : Real.sin ξ ^ 2 ≤ Real.sin ξ_c ^ 2 := by
      have hsq_abs : Real.sin |ξ| ^ 2 ≤ Real.sin ξ_c ^ 2 :=
        (sq_le_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg ξ) (by linarith [Real.pi_pos]))
          (Real.sin_nonneg_of_nonneg_of_le_pi hmem.1.le (by linarith [Real.pi_pos]))).mpr hsin_le
      rcases le_total 0 ξ with h0 | h0
      · rwa [abs_of_nonneg h0] at hsq_abs
      · rw [abs_of_nonpos h0, Real.sin_neg, neg_sq] at hsq_abs; exact hsq_abs
    have hsin_c_sq : (μ * R * Real.sin ξ_c) ^ 2 ≤ (R + r) ^ 2 := by
      rw [sin_pursuitCrossoverAngle hμ hR hr, mul_div_assoc', div_pow]
      have hsq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      rw [show (μ * R * (Real.sqrt (μ ^ 2 - 1) * (R + r))) ^ 2 =
          (μ * R) ^ 2 * ((μ ^ 2 - 1) * (R + r) ^ 2) by
        linear_combination (μ * R) ^ 2 * (R + r) ^ 2 * hsq, crossoverDen_sq hμ hR r,
        div_le_iff₀ (add_pos_of_pos_of_nonneg (mul_pos (by positivity) (by nlinarith))
          (by positivity))]
      nlinarith [show (0 : ℝ) ≤ (R + r) ^ 2 * μ ^ 2 * r ^ 2 by positivity]
    nlinarith [show (μ * R * Real.sin ξ) ^ 2 = (μ * R) ^ 2 * Real.sin ξ ^ 2 by ring,
      show (μ * R * Real.sin ξ_c) ^ 2 = (μ * R) ^ 2 * Real.sin ξ_c ^ 2 by ring,
      sq_nonneg (μ * R)]

private lemma neg_mul_cos_le_sqrt {μ R r θ : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r)
    (hrad : 0 ≤ (R + r) ^ 2 - (μ * R * Real.sin θ) ^ 2)
    (hneg : μ * R * Real.cos θ < 0 → μ * R < R + r) :
    -(μ * R * Real.cos θ) ≤ Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin θ) ^ 2) := by
  by_cases h0 : -(μ * R * Real.cos θ) ≤ 0
  · exact h0.trans (Real.sqrt_nonneg _)
  · push Not at h0
    have hμR_lt := hneg (by linarith)
    rw [← sq_le_sq₀ h0.le (Real.sqrt_nonneg _), Real.sq_sqrt hrad]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsq_lt : (μ * R) ^ 2 ≤ (R + r) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr hμR_lt.le
    nlinarith [sq_nonneg (μ * R)]

private lemma fastRho_at_crossover_le_fastRho {μ R r ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hξ : |ξ| ≤ pursuitCrossoverAngle μ R r) :
    pursuitFastRho (pursuitCrossoverAngle μ R r) μ R r ≤ pursuitFastRho ξ μ R r := by
  set ξ_c := pursuitCrossoverAngle μ R r
  have hmem := pursuitCrossoverAngle_mem_Ioo hμ hR hr
  have harc_pos : 0 < Real.arccos (1 / μ) :=
    Real.arccos_pos.mpr ((div_lt_one (by positivity)).mpr hμ)
  have hrad_ξ := fastRho_radicand_nonneg_of_le_crossover hμ hR hr hξ
  have hrad_c := fastRho_radicand_nonneg_of_le_crossover hμ hR hr (by rw [abs_of_pos hmem.1])
  rw [pursuitFastRho_eq_sqrt_sin (by positivity) hR, pursuitFastRho_eq_sqrt_sin (by positivity) hR]
  set u₁ := μ * R * Real.cos ξ_c
  set u₂ := μ * R * Real.cos ξ
  set s₁ := Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ_c) ^ 2)
  set s₂ := Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2)
  have hcos_le : Real.cos ξ_c ≤ Real.cos ξ := by
    rw [← Real.cos_abs ξ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ξ) (by linarith [hmem.2, harc_pos]) hξ
  have hu : u₁ ≤ u₂ := mul_le_mul_of_nonneg_left hcos_le (by positivity)
  have hμR_of_u1_neg : u₁ < 0 → μ * R < R + r := by
    intro hu1
    have hcos_neg : Real.cos ξ_c < 0 := neg_of_mul_neg_right hu1 (by positivity)
    rw [cos_pursuitCrossoverAngle hμ hR hr] at hcos_neg
    have hN_neg : crossoverNum μ R r < 0 :=
      ((div_neg_iff.mp hcos_neg).resolve_left (fun h ↦ by linarith [crossoverDen_pos hμ hR r])).1
    unfold crossoverNum at hN_neg; nlinarith [show μ - 1 < μ ^ 2 - 1 by nlinarith]
  have hs₁_ge : -u₁ ≤ s₁ := neg_mul_cos_le_sqrt hμ hR hr hrad_c hμR_of_u1_neg
  have hs₂_ge : -u₂ ≤ s₂ :=
    neg_mul_cos_le_sqrt hμ hR hr hrad_ξ (fun hu2 ↦ hμR_of_u1_neg (by linarith))
  have hdiff_sq : s₂ ^ 2 - s₁ ^ 2 = u₂ ^ 2 - u₁ ^ 2 := by
    have h1 : s₁ ^ 2 = (R + r) ^ 2 - (μ * R * Real.sin ξ_c) ^ 2 := Real.sq_sqrt hrad_c
    have h2 : s₂ ^ 2 = (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 := Real.sq_sqrt hrad_ξ
    have ht1 : Real.cos ξ_c ^ 2 + Real.sin ξ_c ^ 2 = 1 := Real.cos_sq_add_sin_sq ξ_c
    have ht2 : Real.cos ξ ^ 2 + Real.sin ξ ^ 2 = 1 := Real.cos_sq_add_sin_sq ξ
    dsimp [u₁, u₂]; linear_combination h2 - h1 - (μ * R) ^ 2 * (ht2 - ht1)
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg _
  by_cases hsum0 : s₂ + s₁ = 0
  · linarith
  · have hsum_pos : 0 < s₂ + s₁ := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
    have hprod : (s₂ + s₁) * (u₂ + s₂ - (u₁ + s₁)) =
        (u₂ - u₁) * (s₂ + s₁ + u₂ + u₁) := by linear_combination hdiff_sq
    have hmul_nn : 0 ≤ (s₂ + s₁) * (u₂ + s₂ - (u₁ + s₁)) := by
      rw [hprod]; exact mul_nonneg (by linarith) (by linarith)
    linarith [nonneg_of_mul_nonneg_right hmul_nn hsum_pos]

private lemma r_le_pursuitFastRho_of_le_crossover {μ R r ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hξ : |ξ| ≤ pursuitCrossoverAngle μ R r) :
    r ≤ pursuitFastRho ξ μ R r := by
  have hr_le_c : r ≤ pursuitFastRho (pursuitCrossoverAngle μ R r) μ R r := by
    rw [fastRho_at_crossover hμ hR hr, le_div_iff₀ (by positivity)]
    have hden := crossoverDen_pos hμ hR r
    rw [← sq_le_sq₀ (by positivity) hden.le, crossoverDen_sq hμ hR r]
    have hμ1 : 0 < μ ^ 2 - 1 := by nlinarith
    have hpos : 0 < μ ^ 2 * R ^ 2 * (μ ^ 2 - 1) := by positivity
    linarith [show (r * μ) ^ 2 = μ ^ 2 * r ^ 2 by ring]
  exact hr_le_c.trans (fastRho_at_crossover_le_fastRho hμ hR hr hξ)

private lemma rho_zero_radicand_le {μ R r ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r)
    (hcase1 : |ξ| ≤ pursuitCrossoverAngle μ R r) (hcos_pos : 0 < Real.cos |ξ|)
    (hN_pos : 0 < R * (μ ^ 2 - 1) - r) :
    (μ * R * Real.cos |ξ| - (R * (μ ^ 2 - 1) - r) / (μ * Real.cos |ξ|)) ^ 2 ≤
      (R + r) ^ 2 - (μ * R * Real.sin |ξ|) ^ 2 := by
  set ξ_c := pursuitCrossoverAngle μ R r
  have hmem_c := pursuitCrossoverAngle_mem_Ioo hμ hR hr
  have harc_pos : 0 < Real.arccos (1 / μ) :=
    Real.arccos_pos.mpr ((div_lt_one (by positivity)).mpr hμ)
  have hcos_c_pos : 0 < Real.cos ξ_c := by
    rw [cos_pursuitCrossoverAngle hμ hR hr]
    exact div_pos (by unfold crossoverNum; linarith) (crossoverDen_pos hμ hR r)
  have hξc_le_half : ξ_c ≤ Real.pi / 2 := by
    by_contra hgt; push Not at hgt
    have hnp := Real.cos_neg_of_pi_div_two_lt_of_lt hgt
      (by linarith [hmem_c.2, harc_pos, Real.pi_pos])
    linarith
  have hsin_le : Real.sin |ξ| ≤ Real.sin ξ_c :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ξ]) hξc_le_half hcase1
  have hsin_sq : Real.sin |ξ| ^ 2 ≤ Real.sin ξ_c ^ 2 :=
    (sq_le_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg ξ)
      (by linarith [hξc_le_half, Real.pi_pos]))
      (Real.sin_nonneg_of_nonneg_of_le_pi hmem_c.1.le
        (by linarith [hξc_le_half, Real.pi_pos]))).mpr hsin_le
  have hident :
      (μ * R * Real.cos |ξ| - (R * (μ ^ 2 - 1) - r) / (μ * Real.cos |ξ|)) ^ 2 -
        ((R + r) ^ 2 - (μ * R * Real.sin |ξ|) ^ 2) =
        (crossoverDen μ R r ^ 2 * Real.sin |ξ| ^ 2 - (μ ^ 2 - 1) * (R + r) ^ 2) /
          (μ * Real.cos |ξ|) ^ 2 := by
    rw [crossoverDen_sq hμ hR r]
    have htrig : Real.cos |ξ| ^ 2 + Real.sin |ξ| ^ 2 = 1 := Real.cos_sq_add_sin_sq |ξ|
    have hlin_c : μ ^ 2 * R * Real.cos |ξ| ^ 2 - (R * (μ ^ 2 - 1) - r) =
        R + r - μ ^ 2 * R * Real.sin |ξ| ^ 2 := by linear_combination μ ^ 2 * R * htrig
    have hcos_c : Real.cos |ξ| ^ 2 = 1 - Real.sin |ξ| ^ 2 := by linear_combination htrig
    field_simp [show μ ≠ 0 by positivity, hcos_pos.ne']
    rw [hlin_c, hcos_c]; ring
  have hnum_le : crossoverDen μ R r ^ 2 * Real.sin |ξ| ^ 2 -
      (μ ^ 2 - 1) * (R + r) ^ 2 ≤ 0 := by
    have hsin_c : crossoverDen μ R r ^ 2 * Real.sin ξ_c ^ 2 =
        (μ ^ 2 - 1) * (R + r) ^ 2 := by
      rw [sin_pursuitCrossoverAngle hμ hR hr, div_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
      field_simp [(crossoverDen_pos hμ hR r).ne']
    nlinarith only [hsin_sq, hsin_c, sq_nonneg (crossoverDen μ R r)]
  have hdiv_le := div_nonpos_of_nonpos_of_nonneg hnum_le (sq_nonneg (μ * Real.cos |ξ|))
  linarith only [hident, hdiv_le]

private lemma radicand_lt_sub_cos_sq {μ R r ρ ξ : ℝ}
    (hrad : 0 ≤ (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2)
    (hlt : Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2) < |μ * R * Real.cos |ξ| - ρ|) :
    (R + r) ^ 2 - (μ * R * Real.sin |ξ|) ^ 2 < (μ * R * Real.cos |ξ| - ρ) ^ 2 := by
  have hsq_lt := (sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mpr hlt
  rw [Real.sq_sqrt hrad, sq_abs] at hsq_lt
  have hsin_abs : Real.sin |ξ| ^ 2 = Real.sin ξ ^ 2 := by
    rcases le_total 0 ξ with h0 | h0 <;> simp [abs_of_nonneg, abs_of_nonpos, h0]
  linarith only [hsq_lt, show (μ * R * Real.sin |ξ|) ^ 2 = (μ * R * Real.sin ξ) ^ 2 by
    linear_combination (μ * R) ^ 2 * hsin_abs]

private lemma slowQuad_le_fastRho_of_exists {μ R r ρ ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hξ_pi : |ξ| ≤ Real.pi)
    (hcase1 : |ξ| ≤ pursuitCrossoverAngle μ R r)
    (hex : ∃ s : ℝ, 0 ≤ s ∧ s ≤ μ * R ∧ slowQuad μ r ρ ξ s ≤ 0) :
    ρ ≤ pursuitFastRho ξ μ R r := by
  obtain ⟨s, hs0, hsR, hq⟩ := hex
  set ξ_c := pursuitCrossoverAngle μ R r
  have ha_pos := one_sub_inv_sq_pos hμ
  have hmem_c := pursuitCrossoverAngle_mem_Ioo hμ hR hr
  have harc_pos : 0 < Real.arccos (1 / μ) :=
    Real.arccos_pos.mpr ((div_lt_one (by positivity)).mpr hμ)
  have hrad := fastRho_radicand_nonneg_of_le_crossover hμ hR hr hcase1
  set D_rad := Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2)
  have hD_nn : 0 ≤ D_rad := Real.sqrt_nonneg _
  have hfast_eq : pursuitFastRho ξ μ R r = μ * R * Real.cos ξ + D_rad :=
    pursuitFastRho_eq_sqrt_sin (by positivity) hR
  set ρ_minus := μ * R * Real.cos ξ - D_rad
  have hq_mul : slowQuad μ r ρ ξ (μ * R) = (ρ - pursuitFastRho ξ μ R r) * (ρ - ρ_minus) :=
    slowQuad_mul_R_eq_mul hμ hR hrad
  by_cases hρr : ρ ≤ r
  · exact hρr.trans (r_le_pursuitFastRho_of_le_crossover hμ hR hr hcase1)
  · push Not at hρr
    have hc0_pos : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
    have hb_pos : 0 < ρ * Real.cos |ξ| + r / μ := by
      by_contra hb_le; push Not at hb_le; unfold slowQuad at hq; nlinarith [sq_nonneg s]
    by_contra hρ_gt; push Not at hρ_gt
    have hqR_pos : 0 < slowQuad μ r ρ ξ (μ * R) := by
      rw [hq_mul]
      have h2 : 0 < ρ - ρ_minus := by dsimp [ρ_minus]; rw [hfast_eq] at hρ_gt; linarith
      exact mul_pos (by linarith) h2
    have hMρ : (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|) * ρ ≤ μ * r :=
      (slowQuad_vertex_le_iff hμ hρ hr hξ_pi hb_pos).mp ((slowQuad_ge_vertex hμ).trans hq)
    have hcross_le := touchGo_crossover_cross_le hμ hR hr hcase1
    have hs_lt_R : (ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2) < μ * R := by
      by_contra hs_ge; push Not at hs_ge
      have hb_ge : μ * R * (1 - 1 / μ ^ 2) ≤ ρ * Real.cos |ξ| + r / μ :=
        (le_div_iff₀ ha_pos).mp hs_ge
      have hdec : slowQuad μ r ρ ξ (μ * R) ≤ slowQuad μ r ρ ξ s := by
        unfold slowQuad
        have hdiff_s : 0 ≤ μ * R - s := by linarith
        have hsum_s : (1 - 1 / μ ^ 2) * (μ * R + s) ≤ 2 * (ρ * Real.cos |ξ| + r / μ) := by
          nlinarith
        nlinarith
      linarith
    have hb_lt : μ * ρ * Real.cos |ξ| + r < R * (μ ^ 2 - 1) :=
      (b_lt_aR_iff hμ).mp ((div_lt_iff₀ ha_pos).mp hs_lt_R)
    set M := Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|
    by_cases hM_le : M ≤ 0
    · have hcos_pos : 0 < Real.cos |ξ| := cos_pos_of_touchGoFactor_nonpos hμ hξ_pi hM_le
      have hN_pos : 0 < R * (μ ^ 2 - 1) - r := by
        have : 0 < μ * ρ * Real.cos |ξ| := mul_pos (mul_pos (by positivity) (by linarith)) hcos_pos
        linarith
      have hsub1 : 0 ≤ ρ - μ * R * Real.cos |ξ| := by
        rw [Real.cos_abs]; rw [hfast_eq] at hρ_gt; linarith
      have hf_ρ := radicand_lt_sub_cos_sq (ρ := ρ) hrad
        (by rw [abs_of_nonpos (by linarith), neg_sub]; rw [Real.cos_abs]; rw [hfast_eq] at hρ_gt
            linarith)
      have hf_ρ₀ := rho_zero_radicand_le hμ hR hr hcase1 hcos_pos hN_pos
      have hρ_lt_ρ₀ : ρ < (R * (μ ^ 2 - 1) - r) / (μ * Real.cos |ξ|) := by
        rw [lt_div_iff₀ (mul_pos (by positivity) hcos_pos)]; linarith
      have hsq_le := (sq_le_sq₀ hsub1 (by linarith)).mpr
        (by linarith : ρ - μ * R * Real.cos |ξ| ≤
          (R * (μ ^ 2 - 1) - r) / (μ * Real.cos |ξ|) - μ * R * Real.cos |ξ|)
      linarith only [hf_ρ, hf_ρ₀, hsq_le]
    · push Not at hM_le
      by_cases hc : Real.cos |ξ| ≤ 0
      · have hprod_lt : M * (μ * ρ * Real.cos |ξ| + r) < M * (R * (μ ^ 2 - 1)) :=
          mul_lt_mul_of_pos_left hb_lt hM_le
        have hnonpos : (M * ρ - μ * r) * (μ * Real.cos |ξ|) ≥ 0 :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hMρ)
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc)
        have hid : M * (μ * ρ * Real.cos |ξ| + r) - M * (R * (μ ^ 2 - 1)) =
            (M * ρ - μ * r) * (μ * Real.cos |ξ|) -
              (M * (R * (μ ^ 2 - 1) - r) - μ ^ 2 * r * Real.cos |ξ|) := by dsimp [M]; ring
        linarith [hprod_lt, hcross_le, hnonpos, hid]
      · push Not at hc
        have hN_pos : 0 < R * (μ ^ 2 - 1) - r := by
          have : 0 < μ * ρ * Real.cos |ξ| := mul_pos (mul_pos (by positivity) (by linarith)) hc
          linarith
        have hcos_c_pos : 0 < Real.cos ξ_c := by
          rw [cos_pursuitCrossoverAngle hμ hR hr]
          exact div_pos (by unfold crossoverNum; linarith) (crossoverDen_pos hμ hR r)
        have hcos_le : Real.cos ξ_c ≤ Real.cos |ξ| := Real.cos_le_cos_of_nonneg_of_le_pi
          (abs_nonneg ξ) (by linarith [hmem_c.2, harc_pos]) hcase1
        have hρ_gt_c : crossoverDen μ R r / μ < ρ := by
          have h1 := fastRho_at_crossover_le_fastRho hμ hR hr hcase1
          rw [fastRho_at_crossover hμ hR hr] at h1; linarith
        have hmul_gt : μ * (crossoverDen μ R r / μ) * Real.cos ξ_c < μ * ρ * Real.cos |ξ| :=
          (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hρ_gt_c (by positivity))
            hcos_c_pos).trans_le (mul_le_mul_of_nonneg_left hcos_le (by positivity))
        rw [cos_pursuitCrossoverAngle hμ hR hr] at hmul_gt
        have hden := crossoverDen_pos hμ hR r
        have hid : μ * (crossoverDen μ R r / μ) * (crossoverNum μ R r / crossoverDen μ R r) =
            R * (μ ^ 2 - 1) - r := by
          unfold crossoverNum; field_simp [show μ ≠ 0 by positivity, hden.ne']
        linarith

private lemma slowQuad_exists_of_le_fastRho {μ R r ρ ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hξ_pi : |ξ| ≤ Real.pi)
    (hcase1 : |ξ| ≤ pursuitCrossoverAngle μ R r)
    (hρ_le : ρ ≤ pursuitFastRho ξ μ R r) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ μ * R ∧ slowQuad μ r ρ ξ s ≤ 0 := by
  have ha_pos := one_sub_inv_sq_pos hμ
  have hrad := fastRho_radicand_nonneg_of_le_crossover hμ hR hr hcase1
  set D_rad := Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2)
  have hD_nn : 0 ≤ D_rad := Real.sqrt_nonneg _
  set ρ_minus := μ * R * Real.cos ξ - D_rad
  have hq_mul : slowQuad μ r ρ ξ (μ * R) = (ρ - pursuitFastRho ξ μ R r) * (ρ - ρ_minus) :=
    slowQuad_mul_R_eq_mul hμ hR hrad
  by_cases hρr : ρ ≤ r
  · refine ⟨0, le_rfl, by positivity, ?_⟩; rw [slowQuad_zero]; nlinarith
  · push Not at hρr
    by_cases hqR : slowQuad μ r ρ ξ (μ * R) ≤ 0
    · exact ⟨μ * R, by positivity, le_rfl, hqR⟩
    · push Not at hqR
      rw [hq_mul] at hqR
      have hρ_lt_minus : ρ < ρ_minus := by by_contra hge; push Not at hge; nlinarith
      have hcos_pos : 0 < Real.cos |ξ| := by
        rw [Real.cos_abs]
        have : 0 < μ * R * Real.cos ξ := by dsimp [ρ_minus] at hρ_lt_minus; linarith
        exact pos_of_mul_pos_right this (by positivity)
      have hN_pos : 0 < R * (μ ^ 2 - 1) - r := by
        by_contra hN_le; push Not at hN_le
        have hμR_lt : μ * R < R + r := by nlinarith [show μ - 1 < μ ^ 2 - 1 by nlinarith]
        have hμR_sq : (μ * R) ^ 2 < (R + r) ^ 2 :=
          (sq_lt_sq₀ (by positivity) (by linarith)).mpr hμR_lt
        have hdsq := Real.sq_sqrt hrad
        have htrig := Real.cos_sq_add_sin_sq ξ
        have hlt_rad : μ * R * Real.cos ξ < D_rad := by
          rw [← sq_lt_sq₀ (by rw [← Real.cos_abs]; positivity) hD_nn]
          nlinarith only [hdsq, htrig, hμR_sq, sq_nonneg (μ * R)]
        dsimp [ρ_minus] at hρ_lt_minus; linarith
      have hb_pos : 0 < ρ * Real.cos |ξ| + r / μ :=
        add_pos_of_pos_of_nonneg (mul_pos (by linarith) hcos_pos) (by positivity)
      have hs_pos : 0 < (ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2) := div_pos hb_pos ha_pos
      set ρ₀ := (R * (μ ^ 2 - 1) - r) / (μ * Real.cos |ξ|)
      have hf_ρ₀ := rho_zero_radicand_le hμ hR hr hcase1 hcos_pos hN_pos
      have hsub2 : 0 ≤ μ * R * Real.cos |ξ| - ρ := by
        rw [Real.cos_abs]; dsimp [ρ_minus] at hρ_lt_minus; linarith
      have hf_ρ := radicand_lt_sub_cos_sq hrad
        (by rw [abs_of_nonneg hsub2, Real.cos_abs]; dsimp [ρ_minus] at hρ_lt_minus; linarith)
      have hρ_lt_ρ₀ : ρ < ρ₀ := by
        by_contra hge; push Not at hge
        have hsq_le := (sq_le_sq₀ hsub2 (by linarith)).mpr
          (by linarith : μ * R * Real.cos |ξ| - ρ ≤ μ * R * Real.cos |ξ| - ρ₀)
        linarith only [hf_ρ, hf_ρ₀, hsq_le]
      have hlin : μ * ρ * Real.cos |ξ| + r < R * (μ ^ 2 - 1) := by
        dsimp [ρ₀] at hρ_lt_ρ₀; rw [lt_div_iff₀ (mul_pos (by positivity) hcos_pos)] at hρ_lt_ρ₀
        linarith
      have hs_lt_R : (ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2) < μ * R :=
        (div_lt_iff₀ ha_pos).mpr ((b_lt_aR_iff hμ).mpr hlin)
      refine ⟨(ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2), hs_pos.le, hs_lt_R.le, ?_⟩
      rw [slowQuad_vertex_le_iff hμ hρ hr hξ_pi hb_pos]
      have hcross_le := touchGo_crossover_cross_le hμ hR hr hcase1
      set M := Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|
      by_cases hM_nn : M ≤ 0
      · nlinarith only [hM_nn, hρ, hr, hμ]
      · push Not at hM_nn
        have hprod_lt : M * (μ * ρ * Real.cos |ξ| + r) < M * (R * (μ ^ 2 - 1)) :=
          mul_lt_mul_of_pos_left hlin hM_nn
        have hid : M * (R * (μ ^ 2 - 1)) - M * (μ * ρ * Real.cos |ξ| + r) =
            (M * (R * (μ ^ 2 - 1) - r) - μ ^ 2 * r * Real.cos |ξ|) -
              (M * ρ - μ * r) * (μ * Real.cos |ξ|) := by dsimp [M]; ring
        dsimp [M] at hcross_le
        have hneg : (M * ρ - μ * r) * (μ * Real.cos |ξ|) < 0 := by
          linarith [hprod_lt, hcross_le, hid]
        have hle0 := (neg_of_mul_neg_left hneg (mul_pos (by positivity) hcos_pos).le).le
        linarith

private lemma slowQuad_exists_iff_le_fastRho {μ R r ρ ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hξ_pi : |ξ| ≤ Real.pi)
    (hcase1 : |ξ| ≤ pursuitCrossoverAngle μ R r) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ μ * R ∧ slowQuad μ r ρ ξ s ≤ 0) ↔
      ρ ≤ pursuitFastRho ξ μ R r :=
  ⟨slowQuad_le_fastRho_of_exists hμ hR hr hρ hξ_pi hcase1,
    slowQuad_exists_of_le_fastRho hμ hR hr hρ hξ_pi hcase1⟩

private lemma touchGoFactor_diff_eq {μ : ℝ} (hμ : 1 < μ) (θ₁ θ₂ : ℝ) :
    (Real.sqrt (μ ^ 2 - 1) * Real.sin θ₁ - Real.cos θ₁) -
      (Real.sqrt (μ ^ 2 - 1) * Real.sin θ₂ - Real.cos θ₂) =
      2 * μ * Real.sin ((θ₁ - θ₂) / 2) *
        Real.sin ((θ₁ + θ₂) / 2 + Real.arccos (1 / μ)) := by
  have h1 : θ₁ = (θ₁ + θ₂) / 2 + (θ₁ - θ₂) / 2 := by ring
  have h2 : θ₂ = (θ₁ + θ₂) / 2 - (θ₁ - θ₂) / 2 := by ring
  conv_lhs => rw [h1, h2]
  rw [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sin_add,
    cos_arccos_inv_of_gt_one hμ, sin_arccos_inv_of_gt_one hμ]
  field_simp [show μ ≠ 0 by positivity]; ring

private lemma touchGoFactor_bounds {μ R r ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 ≤ r)
    (hcase1 : pursuitCrossoverAngle μ R r < |ξ|)
    (hcase2 : |ξ| ≤ Real.pi - Real.arccos (1 / μ)) :
    0 < Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ| ∧
      Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ| ≤ μ := by
  set ξ_c := pursuitCrossoverAngle μ R r
  have hmem_c := pursuitCrossoverAngle_mem_Ioo hμ hR hr
  have harc_pos : 0 < Real.arccos (1 / μ) :=
    Real.arccos_pos.mpr ((div_lt_one (by positivity)).mpr hμ)
  have hsum_gt : Real.pi / 2 < |ξ| + Real.arccos (1 / μ) := by
    by_cases hξ_half : Real.pi / 2 < |ξ|
    · linarith
    · push Not at hξ_half
      have : Real.pi / 2 - Real.arccos (1 / μ) < |ξ| := by
        by_cases hr0 : r = 0
        · have hc_eq : ξ_c = Real.pi / 2 - Real.arccos (1 / μ) := by
            have hcos_c : Real.cos ξ_c = Real.sqrt (μ ^ 2 - 1) / μ := by
              rw [cos_pursuitCrossoverAngle hμ hR hr]; unfold crossoverNum crossoverDen
              simp only [hr0, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
              have hsqrt : Real.sqrt (μ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
              have hsq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
              field_simp [hR.ne', hsqrt, show μ ≠ 0 by positivity]; linarith
            rw [pi_div_two_sub_arccos_inv_eq hμ, ← hcos_c,
              Real.arccos_cos hmem_c.1.le (by linarith [hmem_c.2, Real.pi_pos])]
          linarith
        · exact (pursuitCrossoverAngle_gt_pi_div_two_sub_arccos hμ hR
            (lt_of_le_of_ne hr (Ne.symm hr0))).trans hcase1
      linarith
  have hcos_neg : Real.cos (|ξ| + Real.arccos (1 / μ)) < 0 := by
    rcases eq_or_lt_of_le (by linarith : |ξ| + Real.arccos (1 / μ) ≤ Real.pi) with heq | hlt
    · rw [heq, Real.cos_pi]; norm_num
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt hsum_gt (by linarith [Real.pi_pos])
  have hsqrt_pos : 0 < Real.sqrt (μ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hd1 : 0 < μ * Real.sin |ξ| - Real.sin (|ξ| + Real.arccos (1 / μ)) := by
    rw [touchGoDenom_eq_neg_cos hμ |ξ|]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hsqrt_pos) hcos_neg
  rw [touchGoDenom_eq_linear_comb hμ |ξ|] at hd1
  refine ⟨pos_of_mul_pos_right hd1 (by positivity), ?_⟩
  have hsq1 : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have htrig : Real.cos |ξ| ^ 2 + Real.sin |ξ| ^ 2 = 1 := Real.cos_sq_add_sin_sq |ξ|
  have hcs : (Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|) ^ 2 ≤ μ ^ 2 := by
    nlinarith [sq_nonneg (Real.sin |ξ| + Real.sqrt (μ ^ 2 - 1) * Real.cos |ξ|)]
  nlinarith [show 0 < μ by positivity]

private lemma slowQuad_exists_iff_le_touchGoRho {μ R r ρ ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hξ_pi : |ξ| ≤ Real.pi)
    (hcase1 : pursuitCrossoverAngle μ R r < |ξ|)
    (hcase2 : |ξ| ≤ Real.pi - Real.arccos (1 / μ)) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ μ * R ∧ slowQuad μ r ρ ξ s ≤ 0) ↔
      ρ ≤ pursuitTouchGoRho ξ μ r := by
  set ξ_c := pursuitCrossoverAngle μ R r
  set ξ_m := Real.pi - Real.arccos (1 / μ)
  have ha_pos := one_sub_inv_sq_pos hμ
  have hmem_c := pursuitCrossoverAngle_mem_Ioo hμ hR hr
  have harc_pos : 0 < Real.arccos (1 / μ) :=
    Real.arccos_pos.mpr ((div_lt_one (by positivity)).mpr hμ)
  rw [pursuitTouchGoRho_eq_of_arccos hμ]
  set M := Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| - Real.cos |ξ|
  obtain ⟨hM_pos, hM_le_μ⟩ := touchGoFactor_bounds hμ hR hr hcase1 hcase2
  rw [le_div_iff₀ hM_pos]
  constructor
  · rintro ⟨s, hs0, -, hq⟩
    by_cases hρr : ρ ≤ r
    · nlinarith
    · push Not at hρr
      have hc0_pos : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
      have hb_pos : 0 < ρ * Real.cos |ξ| + r / μ := by
        by_contra hb_le; push Not at hb_le; unfold slowQuad at hq; nlinarith [sq_nonneg s]
      have hMρ :=
        (slowQuad_vertex_le_iff hμ hρ hr hξ_pi hb_pos).mp ((slowQuad_ge_vertex hμ).trans hq)
      linarith [mul_comm ρ M, mul_comm r μ]
  · intro hMρ
    by_cases hρr : ρ ≤ r
    · refine ⟨0, le_rfl, by positivity, ?_⟩; rw [slowQuad_zero]; nlinarith
    · push Not at hρr
      have hr_pos : 0 < r := by
        have h1 : 0 < (ρ - r) * M := mul_pos (by linarith) hM_pos
        have h2 : 0 < r * (μ - M) := by nlinarith [mul_comm ρ M, mul_comm r μ]
        exact pos_of_mul_pos_left h2 (by linarith)
      have hcos_ge : -(1 / μ) ≤ Real.cos |ξ| := by
        have hcos_ant : Real.cos ξ_m ≤ Real.cos |ξ| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ξ) (by linarith) hcase2
        have hcos_m : Real.cos ξ_m = -(1 / μ) := by
          dsimp [ξ_m]; rw [Real.cos_pi_sub, cos_arccos_inv_of_gt_one hμ]
        linarith
      have hb_pos : 0 < ρ * Real.cos |ξ| + r / μ := by
        by_cases hc0 : 0 ≤ Real.cos |ξ|
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hρ hc0) (by positivity)
        · push Not at hc0
          by_contra hb_le; push Not at hb_le
          have hnc_le : -Real.cos |ξ| ≤ 1 / μ := by linarith
          have hsin_sq : (μ ^ 2 - 1) / μ ^ 2 ≤ Real.sin |ξ| ^ 2 := by
            have htrig : Real.cos |ξ| ^ 2 + Real.sin |ξ| ^ 2 = 1 := Real.cos_sq_add_sin_sq |ξ|
            have hcsq : Real.cos |ξ| ^ 2 ≤ (1 / μ) ^ 2 := by
              rw [← sq_abs (Real.cos |ξ|), ← sq_abs (1 / μ)]
              exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
                (by rw [abs_of_neg hc0, abs_of_pos (show 0 < 1 / μ by positivity)]; exact hnc_le)
            have h1 : 1 - (1 / μ) ^ 2 = (μ ^ 2 - 1) / μ ^ 2 := by
              field_simp [show μ ≠ 0 by positivity]
            linarith
          have hsin_ge : Real.sqrt (μ ^ 2 - 1) / μ ≤ Real.sin |ξ| := by
            rw [← sq_le_sq₀ (by positivity)
              (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg ξ) hξ_pi),
              div_pow, Real.sq_sqrt (by nlinarith)]
            exact hsin_sq
          have hsqrt_sin : (μ ^ 2 - 1) / μ ≤ Real.sqrt (μ ^ 2 - 1) * Real.sin |ξ| := by
            have hmul := mul_le_mul_of_nonneg_left hsin_ge (Real.sqrt_nonneg (μ ^ 2 - 1))
            have hsq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
            rw [show Real.sqrt (μ ^ 2 - 1) * (Real.sqrt (μ ^ 2 - 1) / μ) =
              Real.sqrt (μ ^ 2 - 1) ^ 2 / μ by ring, hsq] at hmul
            exact hmul
          have hM_ge : (μ ^ 2 - 1) / μ + (-Real.cos |ξ|) ≤ M := by dsimp [M]; linarith
          have hlt1 : r * ((μ ^ 2 - 1) / μ) < ρ * ((μ ^ 2 - 1) / μ) :=
            mul_lt_mul_of_pos_right hρr (div_pos (by nlinarith) (by positivity))
          have hle2 : r / μ ≤ ρ * (-Real.cos |ξ|) := by linarith
          have hle3 : ρ * ((μ ^ 2 - 1) / μ) + ρ * (-Real.cos |ξ|) ≤ ρ * M := by
            nlinarith [show ρ * ((μ ^ 2 - 1) / μ + (-Real.cos |ξ|)) =
              ρ * ((μ ^ 2 - 1) / μ) + ρ * (-Real.cos |ξ|) by ring]
          have hid_r : r * ((μ ^ 2 - 1) / μ) + r / μ = r * μ := by
            field_simp [show μ ≠ 0 by positivity]; ring
          change ρ * M ≤ r * μ at hMρ
          linarith
      have hs_pos : 0 < (ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2) := div_pos hb_pos ha_pos
      by_cases hlin : μ * ρ * Real.cos |ξ| + r < R * (μ ^ 2 - 1)
      · have hs_lt_R : (ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2) < μ * R :=
          (div_lt_iff₀ ha_pos).mpr ((b_lt_aR_iff hμ).mpr hlin)
        refine ⟨(ρ * Real.cos |ξ| + r / μ) / (1 - 1 / μ ^ 2), hs_pos.le, hs_lt_R.le, ?_⟩
        exact (slowQuad_vertex_le_iff hμ hρ hr hξ_pi hb_pos).mpr
          (by linarith [mul_comm ρ M, mul_comm r μ])
      · push Not at hlin
        have hden := crossoverDen_pos hμ hR r
        have hMc_gt : r * μ ^ 2 / crossoverDen μ R r < M := by
          have hMc_eq : Real.sqrt (μ ^ 2 - 1) * Real.sin ξ_c - Real.cos ξ_c =
              r * μ ^ 2 / crossoverDen μ R r := by
            rw [sin_pursuitCrossoverAngle hμ hR hr, cos_pursuitCrossoverAngle hμ hR hr]
            have hsqrt_sq : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
            unfold crossoverNum; field_simp [hden.ne']; linear_combination (R + r) * hsqrt_sq
          have hdiff := touchGoFactor_diff_eq hμ |ξ| ξ_c
          have hs1 : 0 < Real.sin ((|ξ| - ξ_c) / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem_c.1, hξ_pi, Real.pi_pos])
          have hs2 : 0 < Real.sin ((|ξ| + ξ_c) / 2 + Real.arccos (1 / μ)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem_c.1])
              (by linarith [hcase2, harc_pos, Real.pi_pos])
          have hpos_diff : 0 < 2 * μ * Real.sin ((|ξ| - ξ_c) / 2) *
              Real.sin ((|ξ| + ξ_c) / 2 + Real.arccos (1 / μ)) := by positivity
          dsimp [M]; linarith
        have hρ_lt_den : ρ < crossoverDen μ R r / μ := by
          have hmul : ρ * (r * μ ^ 2 / crossoverDen μ R r) < ρ * M :=
            mul_lt_mul_of_pos_left hMc_gt (by linarith)
          change ρ * M ≤ r * μ at hMρ
          have h1 : ρ * (r * μ ^ 2 / crossoverDen μ R r) < r * μ := lt_of_lt_of_le hmul hMρ
          rw [mul_div_assoc', div_lt_iff₀ hden] at h1
          rw [lt_div_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) < μ * r by positivity]
        have hρ_sq : ρ ^ 2 < R ^ 2 * (μ ^ 2 - 1) + r ^ 2 := by
          have hsq := (sq_lt_sq₀ hρ (by positivity)).mpr hρ_lt_den
          rw [div_pow, crossoverDen_sq hμ hR r, lt_div_iff₀ (by positivity)] at hsq
          nlinarith [show (0 : ℝ) < μ ^ 2 by positivity]
        refine ⟨μ * R, by positivity, le_rfl, ?_⟩
        have hqR_eq : slowQuad μ r ρ ξ (μ * R) =
            R ^ 2 * (μ ^ 2 - 1) - 2 * R * (μ * ρ * Real.cos |ξ| + r) + (ρ ^ 2 - r ^ 2) := by
          unfold slowQuad; field_simp [show μ ≠ 0 by positivity]
        rw [hqR_eq]
        nlinarith
          [show 2 * R ^ 2 * (μ ^ 2 - 1) ≤ 2 * R * (μ * ρ * Real.cos |ξ| + r) by nlinarith]

private lemma slowQuad_exists_iff_le_r {μ R r ρ ξ : ℝ} (hμ : 1 < μ) (hR : 0 < R)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hξ_pi : |ξ| ≤ Real.pi)
    (hcase2 : Real.pi - Real.arccos (1 / μ) < |ξ|) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ μ * R ∧ slowQuad μ r ρ ξ s ≤ 0) ↔ ρ ≤ r := by
  have harc_lt_half : Real.arccos (1 / μ) < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr (by positivity)
  have hneg_inv : -(1 / μ) < 0 := neg_neg_of_pos (div_pos zero_lt_one (by positivity))
  constructor
  · rintro ⟨s, hs0, -, hq⟩
    by_contra hρr; push Not at hρr
    have hcos_lt : Real.cos |ξ| < -(1 / μ) := by
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi
        (by linarith [harc_lt_half, Real.pi_pos]) hξ_pi hcase2
      rwa [Real.cos_pi_sub, cos_arccos_inv_of_gt_one hμ] at h1
    have hb_neg : ρ * Real.cos |ξ| + r / μ < 0 := by
      have h1 : ρ * (-(1 / μ)) < r * (-(1 / μ)) := mul_lt_mul_of_neg_right hρr hneg_inv
      nlinarith [show r * (-(1 / μ)) + r / μ = 0 by ring]
    have ha_pos := one_sub_inv_sq_pos hμ
    unfold slowQuad at hq; nlinarith [sq_nonneg s]
  · intro hρr; refine ⟨0, le_rfl, by positivity, ?_⟩; rw [slowQuad_zero]; nlinarith

/-- **Complete Piecewise Slow-Pursuer EZ Characterization (`\label{eq:ρ_pursuit_slow}`,
Lines 342–353).** For `0 < v_P`, `v_P < v_A` (`μ = v_A / v_P > 1`), `0 < R`, and `0 ≤ r`, an
initial Agent state `A₀` belongs to `pursuitEZSet P₀ v_P v_A R r ψ_A` if and only if
`dist P₀ A₀ ≤ pursuitSlowRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r`. -/
theorem mem_pursuitEZSet_iff_le_pursuitSlowRho {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A : ℝ} (hv_P : 0 < v_P) (hv : v_P < v_A) (hR : 0 < R) (hr : 0 ≤ r) :
    A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A ↔
      dist P₀ A₀ ≤ pursuitSlowRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r := by
  have hμ : 1 < v_A / v_P := (one_lt_div hv_P).mpr hv
  have hv_A : 0 < v_A := by linarith
  have hξ_pi : |aspectAngle P₀ A₀ ψ_A| ≤ Real.pi := abs_le.mpr (aspectAngle_mem_Icc P₀ A₀ ψ_A)
  have hez_quad : A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A ↔
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ (v_A / v_P) * R ∧
        slowQuad (v_A / v_P) r (dist P₀ A₀) (aspectAngle P₀ A₀ ψ_A) s ≤ 0 := by
    rw [mem_pursuitEZSet_iff_exists_time hv_P hr]
    constructor
    · rintro ⟨t, ht0, hhor, hdist⟩
      have htime : v_P * t = (v_A * t) / (v_A / v_P) := by field_simp [hv_P.ne', hv_A.ne']
      rw [htime] at hdist
      refine ⟨v_A * t, mul_nonneg hv_A.le ht0, ?_,
        (dist_le_iff_slowQuad_le hv_P hv hr (mul_nonneg hv_A.le ht0)).mp hdist⟩
      rw [show v_A * t = (v_A / v_P) * (v_P * t) by field_simp [hv_P.ne']]
      exact mul_le_mul_of_nonneg_left hhor (by positivity)
    · rintro ⟨s, hs0, hsR, hq⟩
      have htime : v_P * (s / v_A) = s / (v_A / v_P) := by field_simp [hv_P.ne', hv_A.ne']
      refine ⟨s / v_A, div_nonneg hs0 hv_A.le, ?_, ?_⟩
      · rw [htime, div_le_iff₀ (by positivity)]; linarith
      · rw [mul_div_cancel₀ s hv_A.ne', htime]
        exact (dist_le_iff_slowQuad_le hv_P hv hr hs0).mpr hq
  rw [hez_quad, pursuitSlowRho_apply]
  split_ifs with hcase1 hcase2
  · exact slowQuad_exists_iff_le_fastRho hμ hR hr dist_nonneg hξ_pi hcase1
  · exact slowQuad_exists_iff_le_touchGoRho hμ hR hr dist_nonneg hξ_pi (not_le.mp hcase1) hcase2
  · exact slowQuad_exists_iff_le_r hμ hR hr dist_nonneg hξ_pi (not_le.mp hcase2)

private lemma continuousOn_if_Iic {f₁ f₂ : ℝ → ℝ} {a b c : ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc a c)) (hf₂ : ContinuousOn f₂ (Set.Icc c b))
    (heq : f₁ c = f₂ c) :
    ContinuousOn (fun θ ↦ if θ ≤ c then f₁ θ else f₂ θ) (Set.Icc a b) := by
  refine ContinuousOn.if ?_
    (hf₁.mono fun θ ⟨h1, h2⟩ ↦ by
      change θ ∈ closure (Set.Iic c) at h2; rw [closure_Iic] at h2; exact ⟨h1.1, h2⟩)
    (hf₂.mono fun θ ⟨h1, h2⟩ ↦ ?_)
  · rintro θ ⟨-, hfr⟩; change θ ∈ frontier (Set.Iic c) at hfr
    rw [frontier_Iic, Set.mem_singleton_iff] at hfr; exact hfr ▸ heq
  · have hcl : closure {x : ℝ | ¬x ≤ c} = Set.Ici c := by
      rw [show {x : ℝ | ¬x ≤ c} = Set.Ioi c by ext x; simp, closure_Ioi]
    rw [hcl] at h2; exact ⟨h2, h1.2⟩

/-- **Continuity of the Slow-Pursuer Boundary Radius.** For `1 < μ`,
`0 < R`, and `0 < r`, the piecewise function `ξ ↦ pursuitSlowRho ξ μ R r` is continuous on
`Set.Icc (-Real.pi) Real.pi`. -/
theorem pursuitSlowRho_continuousOn {μ R r : ℝ} (hμ : 1 < μ) (hR : 0 < R) (hr : 0 < r) :
    ContinuousOn (fun ξ ↦ pursuitSlowRho ξ μ R r) (Set.Icc (-Real.pi) Real.pi) := by
  set ξ_c := pursuitCrossoverAngle μ R r
  set ξ_m := Real.pi - Real.arccos (1 / μ)
  have hmem_c := pursuitCrossoverAngle_mem_Ioo hμ hR hr.le
  have hgt_sing := pursuitCrossoverAngle_gt_pi_div_two_sub_arccos hμ hR hr
  let g1 : ℝ → ℝ := fun θ ↦ if θ ≤ ξ_c then pursuitFastRho θ μ R r else pursuitTouchGoRho θ μ r
  let g : ℝ → ℝ := fun θ ↦ if θ ≤ ξ_m then g1 θ else r
  have hcomp : (fun ξ ↦ pursuitSlowRho ξ μ R r) = g ∘ abs := by
    ext ξ; dsimp [g, g1]; rw [pursuitSlowRho_apply]
    have hfast_abs : pursuitFastRho |ξ| μ R r = pursuitFastRho ξ μ R r := by
      rcases le_total 0 ξ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, pursuitFastRho_neg]
    have htg_abs : pursuitTouchGoRho |ξ| μ r = pursuitTouchGoRho ξ μ r := by
      rcases le_total 0 ξ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, pursuitTouchGoRho_neg]
    rw [← hfast_abs, ← htg_abs]
    split_ifs <;> first
      | rfl
      | exact absurd (‹|ξ| ≤ pursuitCrossoverAngle μ R r›.trans hmem_c.2.le) ‹¬ |ξ| ≤ ξ_m›
  have hcont_fast : ContinuousOn (fun θ ↦ pursuitFastRho θ μ R r) (Set.Icc 0 ξ_c) := by
    rw [show (fun θ ↦ pursuitFastRho θ μ R r) =
      fun θ ↦ μ * R * Real.cos θ + Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin θ) ^ 2) from
      funext fun θ ↦ pursuitFastRho_eq_sqrt_sin (by positivity) hR]
    exact ((continuous_const.mul Real.continuous_cos).add
      ((continuous_const.sub ((continuous_const.mul Real.continuous_sin).pow 2)).sqrt)).continuousOn
  have hcont_tg : ContinuousOn (fun θ ↦ pursuitTouchGoRho θ μ r) (Set.Icc ξ_c ξ_m) := by
    rw [show (fun θ ↦ pursuitTouchGoRho θ μ r) = fun θ ↦ r * Real.sqrt (μ ^ 2 - 1) /
      (μ * Real.sin |θ| - Real.sin (|θ| + Real.arccos (1 / μ))) from
      funext fun θ ↦ pursuitTouchGoRho_apply θ μ r]
    refine ContinuousOn.div continuousOn_const
      (((continuous_const.mul (Real.continuous_sin.comp continuous_abs)).sub
        (Real.continuous_sin.comp (continuous_abs.add continuous_const))).continuousOn)
      fun θ hθ ↦ ?_
    rw [abs_of_nonneg (hmem_c.1.le.trans hθ.1)]
    exact (touchGoDenom_pos hμ ⟨lt_of_lt_of_le hgt_sing hθ.1, hθ.2⟩).1.ne'
  have hcont_g1 : ContinuousOn g1 (Set.Icc 0 ξ_m) := continuousOn_if_Iic hcont_fast hcont_tg
    (pursuitFastRho_eq_pursuitTouchGoRho_at_crossover hμ hR hr (abs_of_pos hmem_c.1))
  have hcont_g : ContinuousOn g (Set.Icc 0 Real.pi) :=
    continuousOn_if_Iic hcont_g1 continuousOn_const
      (by dsimp [g1]; rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hmem_c.2))]
          exact pursuitTouchGoRho_at_pi_sub_arccos hμ)
  rw [hcomp]
  exact hcont_g.comp continuous_abs.continuousOn (fun ξ hξ ↦ ⟨abs_nonneg ξ, abs_le.mpr hξ⟩)

end SlowPursuerEZ

end Papers.arxiv_2311_06165
