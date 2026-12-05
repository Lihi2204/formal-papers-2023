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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pursuit-Evasion Engagement Zone, Collision-Course Optimality, and Fast Pursuer

Formalization of the basic simple-motion pursuit-evasion engagement zone, collision-course
optimality, topological boundary characterization, fast-pursuer critical capture radius, and
cardioid comparison from Alexander Von Moll and Isaac E. Weintraub, *Basic Engagement Zones*
(`arXiv:2311.06165v1`, Section 2.1 and Section 2.2 through Fast Pursuer, CC0 1.0).

## Main declarations

- **Simple-motion kinematics & reachability**:
  `Papers.arxiv_2311_06165.simpleMotion_const_admissible`,
  `Papers.arxiv_2311_06165.simpleMotion_eq_of_const_heading`,
  `Papers.arxiv_2311_06165.simpleMotion_dist_le_of_admissible`,
  `Papers.arxiv_2311_06165.mem_pursuitReachSet_of_admissible`.
- **Conservativeness under restricted Pursuer dynamics (`Remark 1`)**:
  `Papers.arxiv_2311_06165.pursuitEZ_mono_controlSet`,
  `Papers.arxiv_2311_06165.pursuitEZ_subset_of_restricted_pursuer`,
  `Papers.arxiv_2311_06165.pursuitEZSet_subset_of_restricted_pursuer`.
- **Collision-course optimality (`Lemma 1`)**:
  `Papers.arxiv_2311_06165.exists_collisionCourseTraj_of_mem_pursuitEZ`,
  `Papers.arxiv_2311_06165.lemma1_notMem_pursuitEZSet_of_no_collisionCourse`.
- **Fast-pursuer Law of Cosines & Engagement Zone**:
  `Papers.arxiv_2311_06165.dist_agent_pursuer_sq_eq_lawOfCosines`,
  `Papers.arxiv_2311_06165.r_le_pursuitFastRho`,
  `Papers.arxiv_2311_06165.mem_pursuitEZSet_iff_le_pursuitFastRho`.
- **Boundary characterization (`Corollary 1`)**:
  `Papers.arxiv_2311_06165.exists_collisionCourse_length_R_of_eq_pursuitFastRho`,
  `Papers.arxiv_2311_06165.exists_collisionCourse_length_R_iff_eq_pursuitFastRho`,
  `Papers.arxiv_2311_06165.frontier_pursuitEZSet_fast_sdiff_singleton`,
  `Papers.arxiv_2311_06165.frontier_pursuitEZSet_fast`.
- **Cardioid comparison & fixed-aspect-angle disk**:
  `Papers.arxiv_2311_06165.pursuitFastRho_zero_eq`,
  `Papers.arxiv_2311_06165.pursuitFastRho_pi_eq`,
  `Papers.arxiv_2311_06165.pursuitFastRho_bounds`,
  `Papers.arxiv_2311_06165.pursuitFastRho_le_pursuitOldRho`,
  `Papers.arxiv_2311_06165.pursuitFastRho_lt_pursuitOldRho_of_sin_ne_zero`,
  `Papers.arxiv_2311_06165.pursuitEZSet_fixed_aspect_is_closedBall`,
  `Papers.arxiv_2311_06165.mem_pursuitEZSet_iff_mem_closedBall_aspectAngle`,
  `Papers.arxiv_2311_06165.mem_frontier_pursuitEZSet_iff_mem_sphere_aspectAngle`.

## Source correspondence

* `main.tex` (`arXiv:2311.06165v1`, Section 2.1–2.2.1):
  - `\label{eq:f_pursuit_evasion}` & `\label{eq:P_reachability}`:
    `simpleMotion_const_admissible`, `simpleMotion_eq_of_const_heading`,
    `simpleMotion_dist_le_of_admissible`, `mem_pursuitReachSet_of_admissible`.
  - Section 2.1 Remark 1: `pursuitEZ_mono_controlSet`,
    `pursuitEZ_subset_of_restricted_pursuer`, `pursuitEZSet_subset_of_restricted_pursuer`.
  - Section 2.2 Lemma 1: `exists_collisionCourseTraj_of_mem_pursuitEZ`,
    `lemma1_notMem_pursuitEZSet_of_no_collisionCourse`.
  - Section 2.2 Corollary 1: `exists_collisionCourse_length_R_of_eq_pursuitFastRho`,
    `exists_collisionCourse_length_R_iff_eq_pursuitFastRho`,
    `frontier_pursuitEZSet_fast_sdiff_singleton`, `frontier_pursuitEZSet_fast`.
  - Section 2.2.1:
    `dist_agent_pursuer_sq_eq_lawOfCosines`, `r_le_pursuitFastRho`,
    `mem_pursuitEZSet_iff_le_pursuitFastRho`, `pursuitFastRho_zero_eq`, `pursuitFastRho_pi_eq`,
    `pursuitFastRho_bounds`, `pursuitFastRho_le_pursuitOldRho`,
    `pursuitFastRho_lt_pursuitOldRho_of_sin_ne_zero`, `pursuitEZSet_fixed_aspect_is_closedBall`,
    `mem_pursuitEZSet_iff_mem_closedBall_aspectAngle`,
    `mem_frontier_pursuitEZSet_iff_mem_sphere_aspectAngle`.

## Formalization Notes

* `\label{eq:ρ_pursuit_fast}` prints `\xi \in \{ -\pi, \pi \}` instead of `[-\pi, \pi]`;
  `mem_pursuitEZSet_iff_le_pursuitFastRho` and `pursuitFastRho_bounds` hold for all `ξ : ℝ`.
* In Corollary 1, when `r = 0` and `v_A = v_P` (`μ = 1`), `A₀ = P₀` lies on the boundary of
  `pursuitEZSet` (`pursuitFastRho π 1 R 0 = 0`) and is neutralized at `t = R / v_P` by a
  collision-course trajectory of length `R` (`ψ_P = ψ_A`), whereas `aspectAngle P₀ P₀ ψ_A = 0`
  gives `pursuitFastRho 0 1 R 0 = 2 * R`; accordingly `frontier_pursuitEZSet_fast` assumes
  `0 < r ∨ v_A < v_P` while `frontier_pursuitEZSet_fast_sdiff_singleton` holds unconditionally.
-/

public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2311_06165

/-! ### Private Planar Polar Decomposition Helpers -/

private lemma exists_unitVec_eq (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ ψ : ℝ, w = ‖w‖ • unitVec ψ := by
  by_cases hw : w = 0
  · refine ⟨0, ?_⟩
    simp [hw]
  · let z : ℂ := ⟨w 0, w 1⟩
    have hz_norm : ‖z‖ = ‖w‖ := by
      have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Fin.sum_univ_two, z]
      nlinarith [norm_nonneg z, norm_nonneg w]
    refine ⟨Complex.arg z, ?_⟩
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change w 0 = ‖w‖ * unitVec z.arg 0
      rw [unitVec_apply_zero, ← hz_norm]
      exact (Complex.norm_mul_cos_arg z).symm
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change w 1 = ‖w‖ * unitVec z.arg 1
      rw [unitVec_apply_one, ← hz_norm]
      exact (Complex.norm_mul_sin_arg z).symm

private lemma dist_sub_const_smul_unitVec_of_eq {P₀ X : EuclideanSpace ℝ (Fin 2)} {ψ_P d : ℝ}
    (hdir : X - P₀ = dist X P₀ • unitVec ψ_P) :
    dist X (P₀ + d • unitVec ψ_P) = |dist X P₀ - d| := by
  have hdiff : X - (P₀ + d • unitVec ψ_P) = (dist X P₀ - d) • unitVec ψ_P := by
    calc
      X - (P₀ + d • unitVec ψ_P) = (X - P₀) - d • unitVec ψ_P := by abel
      _ = dist X P₀ • unitVec ψ_P - d • unitVec ψ_P := by rw [hdir]
      _ = (dist X P₀ - d) • unitVec ψ_P := by rw [sub_smul]
  rw [dist_eq_norm, hdiff, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]

/-! ### Simple-Motion Kinematics and Reachability -/

section SimpleMotionKinematics

/-- Constant heading `ψ` produces a piecewise admissible simple-motion process
`s ↦ x₀ + (v * s) • unitVec ψ` on `[0, t]`. -/
theorem simpleMotion_const_admissible (v ψ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0) Set.univ 0 t
      x₀ (fun s ↦ x₀ + (v * s) • unitVec ψ) (fun _ ↦ ψ) := by
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨by simp, ?_, fun _ _ ↦ trivial, ?_, ?_, ∅, fun s _ ↦ ?_⟩
  · exact (continuous_const.add
      ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn
  · simp [simpleMotionRHS_apply, intervalIntegrable_const]
  · simp [intervalIntegrable_const]
  · have hs : HasDerivAt (fun τ ↦ x₀ + (v * τ) • unitVec ψ) (v • unitVec ψ) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ v * τ) v s := by
        simpa using (hasDerivAt_id s).const_mul v
      simpa [one_smul] using (hlin.smul_const (unitVec ψ)).const_add x₀
    simp [simpleMotionRHS_apply, hs]

/-- Any piecewise admissible simple-motion process on `[0, t]` (`0 ≤ t`) with constant heading `ψ`
satisfies `x t = x₀ + (v * t) • unitVec ψ`. -/
theorem simpleMotion_eq_of_const_heading {v ψ t : ℝ} (ht : 0 ≤ t)
    {Ω : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0) Ω 0 t
      x₀ x (fun _ ↦ ψ)) :
    x t = x₀ + (v * t) • unitVec ψ := by
  obtain ⟨hx0, hx_cont, -, hf_int, -, F, hd⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (Set.uIcc_of_le ht ▸ hx_cont)
    (fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs
      simpa [simpleMotionRHS_apply] using hd s hs)
    (by simp)
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, hx0, mul_comm t v] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Along any piecewise admissible simple-motion process on `[0, t]` (`0 ≤ t`, `0 ≤ v`), the
Euclidean displacement from `x₀` is at most `v * t`. -/
theorem simpleMotion_dist_le_of_admissible {v t : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    {Ω : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0) Ω 0 t
      x₀ x u) :
    dist (x t) x₀ ≤ v * t := by
  obtain ⟨hx0, hx_cont, -, hf_int, -, F, hd⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (Set.uIcc_of_le ht ▸ hx_cont)
    (fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs
      simpa [simpleMotionRHS_apply] using hd s hs)
    (by simpa [simpleMotionRHS_apply] using hf_int)
  rw [dist_eq_norm, ← hx0, ← hftc]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (f := fun s ↦ v • unitVec (u s)) (μ := MeasureTheory.volume) ht
  have hconst : (∫ s in (0 : ℝ)..t, ‖v • unitVec (u s)‖) = v * t := by
    have hpt : (fun s ↦ ‖v • unitVec (u s)‖) = fun _ ↦ v := by
      ext s
      rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hv]
    rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  exact hnorm_le.trans_eq hconst

/-- Any terminal position `x_P t` of a range-limited simple-motion Pursuer (`0 ≤ t`, `0 ≤ v_P`,
`v_P * t ≤ R`) lies in `pursuitReachSet P₀ R`. -/
theorem mem_pursuitReachSet_of_admissible {v_P R t : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v_P)
    (hR : v_P * t ≤ R) {Ω : Set ℝ} {P₀ : EuclideanSpace ℝ (Fin 2)}
    {x_P : ℝ → EuclideanSpace ℝ (Fin 2)} {u_P : ℝ → ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_P) (fun _ _ _ ↦ 0) Ω 0 t
      P₀ x_P u_P) :
    x_P t ∈ pursuitReachSet P₀ R := by
  have hR_nonneg : 0 ≤ R := (mul_nonneg hv ht).trans hR
  rw [mem_pursuitReachSet_iff_dist_le hR_nonneg]
  exact (simpleMotion_dist_le_of_admissible ht hv hx).trans hR

end SimpleMotionKinematics

/-! ### Conservativeness Under Restricted Pursuer Dynamics -/

section RestrictedPursuer

/-- Enlarging the Pursuer's admissible control set enlarges the engagement zone monotonically. -/
theorem pursuitEZ_mono_controlSet {v_P v_A R r ψ_A : ℝ} {Ω₁ Ω₂ : Set ℝ} (hΩ : Ω₁ ⊆ Ω₂) :
    engagementZone (simpleMotionRHS v_P) Ω₁ (fun t ↦ v_P * t ≤ R)
      (simpleMotionRHS v_A) Set.univ (pursuitNeutralization r) (fun _ ↦ ψ_A) ⊆
    engagementZone (simpleMotionRHS v_P) Ω₂ (fun t ↦ v_P * t ≤ R)
      (simpleMotionRHS v_A) Set.univ (pursuitNeutralization r) (fun _ ↦ ψ_A) := by
  intro p hp
  rw [mem_engagementZone_iff] at hp ⊢
  obtain ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩ := hp
  obtain ⟨hP0, hP_cont, hu_mem, hPf_int, hPL_int, hP_deriv⟩ :=
    Dynamics.isPiecewiseAdmissibleProcess_iff.mp hP
  refine ⟨t, ht0, hhor, x_P, u_P, x_A, ?_, hA, hneut⟩
  exact Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨hP0, hP_cont, fun s hs ↦ hΩ (hu_mem s hs), hPf_int, hPL_int, hP_deriv⟩

/-- Restricting the Pursuer's control set `Ω_P' ⊆ Set.univ` yields a subset of the unconstrained
simple-motion engagement zone `pursuitEZ`, certifying conservativeness. -/
theorem pursuitEZ_subset_of_restricted_pursuer (v_P v_A R r ψ_A : ℝ) (Ω_P' : Set ℝ) :
    engagementZone (simpleMotionRHS v_P) Ω_P' (fun t ↦ v_P * t ≤ R)
      (simpleMotionRHS v_A) Set.univ (pursuitNeutralization r) (fun _ ↦ ψ_A) ⊆
    pursuitEZ v_P v_A R r ψ_A := by
  rw [pursuitEZ_def]
  exact pursuitEZ_mono_controlSet (Set.subset_univ Ω_P')

/-- Pointwise slice version of `pursuitEZ_subset_of_restricted_pursuer` for fixed initial Pursuer
position `P₀`. -/
theorem pursuitEZSet_subset_of_restricted_pursuer (P₀ : EuclideanSpace ℝ (Fin 2))
    (v_P v_A R r ψ_A : ℝ) (Ω_P' : Set ℝ) :
    {A₀ | (P₀, A₀) ∈ engagementZone (simpleMotionRHS v_P) Ω_P' (fun t ↦ v_P * t ≤ R)
      (simpleMotionRHS v_A) Set.univ (pursuitNeutralization r) (fun _ ↦ ψ_A)} ⊆
    pursuitEZSet P₀ v_P v_A R r ψ_A := by
  intro A₀ hA₀
  rw [mem_pursuitEZSet_iff]
  exact pursuitEZ_subset_of_restricted_pursuer v_P v_A R r ψ_A Ω_P' hA₀

end RestrictedPursuer

/-! ### Collision-Course Optimality -/

section CollisionCourseOptimality

/-- **Collision-course sufficiency for membership in `pursuitEZSet`.** If the Pursuer captures the
Mobile Agent under straight-line collision-course guidance on `[0, t]` (`0 ≤ t`, `v_P * t ≤ R`),
then `A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A`. -/
theorem mem_pursuitEZSet_of_isCollisionCourseTraj {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A t ψ_P : ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcc : IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t P ψ_P) :
    A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A := by
  obtain ⟨ht, hhor, hP, -, hneut⟩ := isCollisionCourseTraj_iff.mp hcc
  rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
  refine ⟨t, ht, hhor, P, fun _ ↦ ψ_P, fun s ↦ A₀ + (v_A * s) • unitVec ψ_A, hP,
    simpleMotion_const_admissible v_A ψ_A A₀ t, ?_⟩
  rw [mem_pursuitNeutralization_iff]
  exact hneut

private lemma exists_collisionCourseTraj_of_dist_le_add_r
    {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A t₁ : ℝ}
    (hv_P : 0 ≤ v_P) (hr : 0 ≤ r) (ht₁ : 0 ≤ t₁) (hhor₁ : v_P * t₁ ≤ R)
    (hbound : dist (A₀ + (v_A * t₁) • unitVec ψ_A) P₀ ≤ v_P * t₁ + r) :
    ∃ (t : ℝ) (ψ_P : ℝ),
      IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t
        (fun s ↦ P₀ + (v_P * s) • unitVec ψ_P) ψ_P := by
  let A_traj : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ A₀ + (v_A * s) • unitVec ψ_A
  by_cases hcase : v_P * t₁ ≤ dist (A_traj t₁) P₀ + r
  · obtain ⟨ψ_P, hdir⟩ := exists_unitVec_eq (A_traj t₁ - P₀)
    rw [← dist_eq_norm] at hdir
    refine ⟨t₁, ψ_P, isCollisionCourseTraj_iff.mpr
      ⟨ht₁, hhor₁, simpleMotion_const_admissible v_P ψ_P P₀ t₁,
        .inr ⟨dist (A_traj t₁) P₀, dist_nonneg, hdir⟩, ?_⟩⟩
    have hdist_end := dist_sub_const_smul_unitVec_of_eq (d := v_P * t₁) hdir
    rw [hdist_end, abs_le]
    constructor <;> linarith
  · push Not at hcase
    let g : ℝ → ℝ := fun s ↦ dist (A_traj s) P₀ + r - v_P * s
    have hg_cont : Continuous g := by
      have hA_cont : Continuous A_traj :=
        continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
      exact ((hA_cont.dist continuous_const).add continuous_const).sub
        (continuous_const.mul continuous_id)
    have hg0 : 0 ≤ g 0 := by
      simp only [g, mul_zero, sub_zero]
      linarith [dist_nonneg (x := A_traj 0) (y := P₀)]
    have hgt₁ : g t₁ ≤ 0 := by
      simp only [g]
      linarith
    obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc' ht₁ hg_cont.continuousOn ⟨hgt₁, hg0⟩
    have hdist_t : dist (A_traj t) P₀ = v_P * t - r := by
      simp only [g] at hgt
      linarith
    have hhor_t : v_P * t ≤ R := (mul_le_mul_of_nonneg_left ht_mem.2 hv_P).trans hhor₁
    obtain ⟨ψ_P, hdir⟩ := exists_unitVec_eq (A_traj t - P₀)
    rw [← dist_eq_norm] at hdir
    refine ⟨t, ψ_P, isCollisionCourseTraj_iff.mpr
      ⟨ht_mem.1, hhor_t, simpleMotion_const_admissible v_P ψ_P P₀ t,
        .inr ⟨dist (A_traj t) P₀, dist_nonneg, hdir⟩, ?_⟩⟩
    have hdist_end := dist_sub_const_smul_unitVec_of_eq (d := v_P * t) hdir
    rw [hdist_end, hdist_t]
    have hsub : v_P * t - r - v_P * t = -r := by ring
    rw [hsub, abs_neg, abs_of_nonneg hr]

/-- **Collision-course optimality.** Every initial Mobile Agent position `A₀` in
`pursuitEZSet P₀ v_P v_A R r ψ_A` (`0 ≤ v_P`, `0 ≤ r`) can be neutralized on some horizon
`t ≥ 0` with `v_P * t ≤ R` by a straight-line constant-heading collision-course trajectory. -/
theorem exists_collisionCourseTraj_of_mem_pursuitEZ {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A : ℝ} (hv_P : 0 ≤ v_P) (hr : 0 ≤ r)
    (hmem : A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A) :
    ∃ (t : ℝ) (ψ_P : ℝ),
      IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t
        (fun s ↦ P₀ + (v_P * s) • unitVec ψ_P) ψ_P := by
  rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff] at hmem
  obtain ⟨t₁, ht₁, hhor₁, x_P, u_P, x_A, hP, hA, hneut₁⟩ := hmem
  rw [mem_pursuitNeutralization_iff] at hneut₁
  dsimp only at hneut₁
  have hxA_eq : x_A t₁ = A₀ + (v_A * t₁) • unitVec ψ_A :=
    simpleMotion_eq_of_const_heading ht₁ hA
  have hP_dist : dist (x_P t₁) P₀ ≤ v_P * t₁ := simpleMotion_dist_le_of_admissible ht₁ hv_P hP
  have hA_dist₁ : dist (A₀ + (v_A * t₁) • unitVec ψ_A) P₀ ≤ v_P * t₁ + r := by
    have htri : dist (x_A t₁) P₀ ≤ dist (x_A t₁) (x_P t₁) + dist (x_P t₁) P₀ :=
      dist_triangle _ _ _
    rw [hxA_eq] at htri hneut₁
    linarith
  exact exists_collisionCourseTraj_of_dist_le_add_r hv_P hr ht₁ hhor₁ hA_dist₁

/-- Contrapositive collision-course optimality: if `A₀` cannot be neutralized by `P` under any
range-limited straight-line collision-course trajectory, then
`A₀ ∉ pursuitEZSet P₀ v_P v_A R r ψ_A`. -/
theorem lemma1_notMem_pursuitEZSet_of_no_collisionCourse
    {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 ≤ v_P) (hr : 0 ≤ r)
    (hno : ∀ (t ψ_P : ℝ),
      ¬ IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t
          (fun s ↦ P₀ + (v_P * s) • unitVec ψ_P) ψ_P) :
    A₀ ∉ pursuitEZSet P₀ v_P v_A R r ψ_A := by
  intro hmem
  obtain ⟨t, ψ_P, hcc⟩ := exists_collisionCourseTraj_of_mem_pursuitEZ hv_P hr hmem
  exact hno t ψ_P hcc

end CollisionCourseOptimality

/-! ### Fast Pursuer Law of Cosines and Engagement Zone Characterization -/

section FastPursuerEZ

/-- Law of Cosines on the engagement triangle `△ P₀ A₀ A(t)` for constant Mobile Agent heading
`ψ_A`: `dist (A₀ + (v_A * t) • unitVec ψ_A) P₀ ^ 2 = ρ ^ 2 + (v_A * t) ^ 2 - 2 * ρ * (v_A * t) *
cos ξ`, where `ρ = dist P₀ A₀` and `ξ = aspectAngle P₀ A₀ ψ_A`. -/
theorem dist_agent_pursuer_sq_eq_lawOfCosines (P₀ A₀ : EuclideanSpace ℝ (Fin 2))
    (ψ_A v_A t : ℝ) :
    dist (A₀ + (v_A * t) • unitVec ψ_A) P₀ ^ 2 =
      dist P₀ A₀ ^ 2 + (v_A * t) ^ 2 -
        2 * dist P₀ A₀ * (v_A * t) * Real.cos (aspectAngle P₀ A₀ ψ_A) := by
  have hdiff : A₀ + (v_A * t) • unitVec ψ_A - P₀ = (v_A * t) • unitVec ψ_A - (P₀ - A₀) := by abel
  have hinner_los : inner ℝ (unitVec ψ_A) (P₀ - A₀) =
      dist P₀ A₀ * Real.cos (aspectAngle P₀ A₀ ψ_A) := by
    by_cases hAP : A₀ = P₀
    · simp [hAP]
    · rw [cos_aspectAngle_of_ne hAP ψ_A, mul_div_cancel₀ _ (dist_ne_zero.mpr (Ne.symm hAP))]
  rw [dist_eq_norm, hdiff, norm_sub_sq_real, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
    sq_abs, inner_smul_left, RCLike.conj_to_real, hinner_los, ← dist_eq_norm]
  ring

/-- For a fast Pursuer (`0 < μ`, `μ ≤ 1`, `0 < R`, `0 ≤ r`), the critical capture range
`pursuitFastRho ξ μ R r` is at least the capture radius `r`. -/
theorem r_le_pursuitFastRho {ξ μ R r : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hR : 0 < R) (hr : 0 ≤ r) :
    r ≤ pursuitFastRho ξ μ R r := by
  rw [pursuitFastRho_eq_sqrt_sin hμ0 hR]
  have hid :
      (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 - (r - μ * R * Real.cos ξ) ^ 2 =
        (1 - μ ^ 2) * R ^ 2 + 2 * R * r * (1 + μ * Real.cos ξ) := by
    have htrig : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
    linear_combination -(μ ^ 2 * R ^ 2) * htrig
  have h1 : 0 ≤ (1 - μ ^ 2) * R ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg R)
  have h2 : 0 ≤ 2 * R * r * (1 + μ * Real.cos ξ) := by
    have hcos : -1 ≤ Real.cos ξ := Real.neg_one_le_cos ξ
    have h1cos : 0 ≤ 1 + μ * Real.cos ξ := by nlinarith
    positivity
  have hsq : (r - μ * R * Real.cos ξ) ^ 2 ≤ (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 := by
    linarith
  linarith [Real.le_sqrt_of_sq_le hsq]

private lemma fastRho_radicand_nonneg {ξ μ R r : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hR : 0 < R) (hr : 0 ≤ r) :
    0 ≤ (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 := by
  have hid :
      (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 =
        (r - μ * R * Real.cos ξ) ^ 2 + (1 - μ ^ 2) * R ^ 2 +
          2 * R * r * (1 + μ * Real.cos ξ) := by
    have htrig : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
    linear_combination -(μ ^ 2 * R ^ 2) * htrig
  have hcos : -1 ≤ Real.cos ξ := Real.neg_one_le_cos ξ
  have h1cos : 0 ≤ 1 + μ * Real.cos ξ := by nlinarith
  have h1 : 0 ≤ (1 - μ ^ 2) * R ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg R)
  have h2 : 0 ≤ 2 * R * r * (1 + μ * Real.cos ξ) := by positivity
  linarith [sq_nonneg (r - μ * R * Real.cos ξ)]

private lemma le_pursuitFastRho_iff_sq_le {ρ ξ μ R r : ℝ} (hρ : 0 ≤ ρ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hR : 0 < R) (hr : 0 ≤ r) :
    ρ ≤ pursuitFastRho ξ μ R r ↔
      ρ ^ 2 + (μ * R) ^ 2 - 2 * ρ * (μ * R) * Real.cos ξ ≤ (R + r) ^ 2 := by
  let b := μ * R * Real.cos ξ
  let D := (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2
  have hD : 0 ≤ D := fastRho_radicand_nonneg hμ0 hμ1 hR hr
  have hrew :
      ρ ^ 2 + (μ * R) ^ 2 - 2 * ρ * (μ * R) * Real.cos ξ - (R + r) ^ 2 = (ρ - b) ^ 2 - D := by
    dsimp [b, D]
    have htrig : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
    linear_combination -(μ ^ 2 * R ^ 2) * htrig
  rw [pursuitFastRho_eq_sqrt_sin hμ0 hR]
  change ρ ≤ b + Real.sqrt D ↔ _
  constructor
  · intro hle
    have hupper : ρ - b ≤ Real.sqrt D := by linarith
    have hb_sq : b ^ 2 ≤ D := by
      have hsub : D - b ^ 2 = (R + r) ^ 2 - (μ * R) ^ 2 := by
        dsimp [b, D]
        have htrig : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
        linear_combination -(μ ^ 2 * R ^ 2) * htrig
      have hRr : μ * R ≤ R + r := by nlinarith
      nlinarith [mul_pos hμ0 hR]
    have hlower : -Real.sqrt D ≤ ρ - b := by
      have hle_b : b ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hb_sq
      linarith
    have habs : |ρ - b| ≤ Real.sqrt D := abs_le.mpr ⟨hlower, hupper⟩
    have hsq : (ρ - b) ^ 2 ≤ D := by
      calc
        (ρ - b) ^ 2 = |ρ - b| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt D ^ 2 := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr habs
        _ = D := Real.sq_sqrt hD
    linarith
  · intro hsq
    have hsub_sq : (ρ - b) ^ 2 ≤ D := by linarith
    linarith [Real.le_sqrt_of_sq_le hsub_sq]

/-- **Fast-pursuer Engagement Zone characterization.** For `0 < v_P`, `0 < v_A`, `v_A ≤ v_P` (`μ
= v_A / v_P ≤ 1`),
`0 < R`, and `0 ≤ r`, `A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A` holds if and only if
`dist P₀ A₀ ≤ pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r`. -/
theorem mem_pursuitEZSet_iff_le_pursuitFastRho {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A : ℝ} (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hfast : v_A ≤ v_P)
    (hR : 0 < R) (hr : 0 ≤ r) :
    A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A ↔
      dist P₀ A₀ ≤ pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r := by
  let μ := v_A / v_P
  let ρ := dist P₀ A₀
  let ξ := aspectAngle P₀ A₀ ψ_A
  have hμ0 : 0 < μ := div_pos hv_A hv_P
  have hμ1 : μ ≤ 1 := (div_le_one hv_P).mpr hfast
  rw [le_pursuitFastRho_iff_sq_le dist_nonneg hμ0 hμ1 hR hr]
  constructor
  · intro hmem
    obtain ⟨t, ψ_P, hcc⟩ :=
      exists_collisionCourseTraj_of_mem_pursuitEZ hv_P.le hr hmem
    obtain ⟨ht, hhor, -, -, hneut⟩ := isCollisionCourseTraj_iff.mp hcc
    let A_t := A₀ + (v_A * t) • unitVec ψ_A
    let P_t := P₀ + (v_P * t) • unitVec ψ_P
    have hP_dist : dist P_t P₀ = v_P * t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hv_P.le ht)]
    have hA_dist : dist A_t P₀ ≤ v_P * t + r := by
      have htri : dist A_t P₀ ≤ dist A_t P_t + dist P_t P₀ := dist_triangle _ _ _
      linarith
    have hA_sq : ρ ^ 2 + (v_A * t) ^ 2 - 2 * ρ * (v_A * t) * Real.cos ξ ≤ (v_P * t + r) ^ 2 := by
      rw [← dist_agent_pursuer_sq_eq_lawOfCosines]
      exact (sq_le_sq₀ dist_nonneg (by positivity)).mpr hA_dist
    by_cases hρr : ρ ≤ r
    · have hρ_le_fast : ρ ≤ pursuitFastRho ξ μ R r :=
        hρr.trans (r_le_pursuitFastRho hμ0 hμ1 hR hr)
      exact (le_pursuitFastRho_iff_sq_le dist_nonneg hμ0 hμ1 hR hr).mp hρ_le_fast
    · push Not at hρr
      let θ := (v_P * t) / R
      have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hv_P.le ht) hR.le
      have hθ1 : θ ≤ 1 := (div_le_one hR).mpr hhor
      have hv_At : v_A * t = μ * (θ * R) := by
        change v_A * t = (v_A / v_P) * ((v_P * t) / R * R)
        field_simp [hv_P.ne', hR.ne']
      have hv_Pt : v_P * t = θ * R := (div_mul_cancel₀ _ hR.ne').symm
      have hθ_ne : θ ≠ 0 := by
        intro hθz
        rw [hv_At, hv_Pt, hθz, zero_mul, mul_zero] at hA_sq
        nlinarith [dist_nonneg (x := P₀) (y := A₀)]
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_ne)
      rw [hv_At, hv_Pt] at hA_sq
      let f : ℝ → ℝ := fun d ↦ (d + r) ^ 2 - (ρ ^ 2 + (μ * d) ^ 2 - 2 * ρ * (μ * d) * Real.cos ξ)
      have hf_diff :
          θ * f R - f (θ * R) =
            θ * (1 - θ) * (1 - μ ^ 2) * R ^ 2 + (1 - θ) * (ρ ^ 2 - r ^ 2) := by
        dsimp [f]
        ring
      have hquad_nonneg : 0 ≤ θ * (1 - θ) * (1 - μ ^ 2) * R ^ 2 + (1 - θ) * (ρ ^ 2 - r ^ 2) := by
        have h1 : 0 ≤ θ * (1 - θ) * (1 - μ ^ 2) * R ^ 2 := by
          have hμsq : 0 ≤ 1 - μ ^ 2 := by nlinarith
          have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
          positivity
        have h2 : 0 ≤ (1 - θ) * (ρ ^ 2 - r ^ 2) := mul_nonneg (sub_nonneg.mpr hθ1) (by nlinarith)
        linarith
      have hfθ : 0 ≤ f (θ * R) := by dsimp [f]; linarith
      have hfR : 0 ≤ f R := by
        have hmul : 0 ≤ θ * f R := by linarith
        exact nonneg_of_mul_nonneg_right hmul hθ_pos
      dsimp [f] at hfR
      linarith
  · intro hsq
    let T := R / v_P
    have hT0 : 0 ≤ T := div_nonneg hR.le hv_P.le
    have hv_PT : v_P * T = R := mul_div_cancel₀ R hv_P.ne'
    have hv_AT : v_A * T = μ * R := by
      change v_A * (R / v_P) = (v_A / v_P) * R
      ring
    have hA_sq : dist (A₀ + (v_A * T) • unitVec ψ_A) P₀ ^ 2 ≤ (R + r) ^ 2 := by
      rw [dist_agent_pursuer_sq_eq_lawOfCosines, hv_AT]
      exact hsq
    have hA_le : dist (A₀ + (v_A * T) • unitVec ψ_A) P₀ ≤ v_P * T + r := by
      rw [hv_PT]
      exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hA_sq
    obtain ⟨t, ψ_P, hcc⟩ :=
      exists_collisionCourseTraj_of_dist_le_add_r hv_P.le hr hT0 hv_PT.le hA_le
    exact mem_pursuitEZSet_of_isCollisionCourseTraj hcc

end FastPursuerEZ

/-! ### Boundary Characterization (Corollary 1) -/

section BoundaryCharacterization

private lemma eq_pursuitFastRho_iff_sq_eq {ρ ξ μ R r : ℝ} (hρ : 0 ≤ ρ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hR : 0 < R) (hr : 0 ≤ r) (hnot : 0 < r ∨ μ < 1) :
    ρ = pursuitFastRho ξ μ R r ↔
      ρ ^ 2 + (μ * R) ^ 2 - 2 * ρ * (μ * R) * Real.cos ξ = (R + r) ^ 2 := by
  let b := μ * R * Real.cos ξ
  let D := (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2
  have hD : 0 ≤ D := fastRho_radicand_nonneg hμ0 hμ1 hR hr
  have hrew :
      ρ ^ 2 + (μ * R) ^ 2 - 2 * ρ * (μ * R) * Real.cos ξ - (R + r) ^ 2 = (ρ - b) ^ 2 - D := by
    dsimp [b, D]
    have htrig : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
    linear_combination -(μ ^ 2 * R ^ 2) * htrig
  rw [pursuitFastRho_eq_sqrt_sin hμ0 hR]
  change ρ = b + Real.sqrt D ↔ _
  constructor
  · intro heq
    have hsub : (ρ - b) ^ 2 = D := by
      rw [heq, add_sub_cancel_left, Real.sq_sqrt hD]
    linarith
  · intro hsq
    have hsub : (ρ - b) ^ 2 = D := by linarith
    have hsqrt : |ρ - b| = Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs, hsub]
    have hb_lt_D : b ^ 2 < D := by
      have hdiff : D - b ^ 2 = (R + r) ^ 2 - (μ * R) ^ 2 := by
        dsimp [b, D]
        have htrig : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
        linear_combination -(μ ^ 2 * R ^ 2) * htrig
      rcases hnot with hr_pos | hμ_lt
      · have h1 : μ * R ≤ R := mul_le_of_le_one_left hR.le hμ1
        nlinarith [mul_pos hμ0 hR]
      · have h1 : μ * R < R := mul_lt_of_lt_one_left hR hμ_lt
        nlinarith [mul_pos hμ0 hR]
    have hb_lt_sqrt : b < Real.sqrt D := by
      have habs_b : |b| < Real.sqrt D := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg b) hb_lt_D
      exact lt_of_le_of_lt (le_abs_self b) habs_b
    rcases abs_cases (ρ - b) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · linarith
    · exfalso; linarith

/-- Every initial position `A₀` on the fast-pursuer boundary curve
`dist P₀ A₀ = pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r` is neutralized at time
`t = R / v_P` by a straight-line collision-course trajectory of length `R` achieving terminal
separation `r` and target range `R + r`. -/
theorem exists_collisionCourse_length_R_of_eq_pursuitFastRho
    {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hfast : v_A ≤ v_P) (hR : 0 < R) (hr : 0 ≤ r)
    (heq : dist P₀ A₀ = pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r) :
    ∃ ψ_P : ℝ,
      IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A (R / v_P)
        (fun s ↦ P₀ + (v_P * s) • unitVec ψ_P) ψ_P ∧
      dist (A₀ + (v_A * (R / v_P)) • unitVec ψ_A) P₀ = R + r ∧
      dist (A₀ + (v_A * (R / v_P)) • unitVec ψ_A)
        (P₀ + (v_P * (R / v_P)) • unitVec ψ_P) = r := by
  let μ := v_A / v_P
  let T := R / v_P
  have hμ0 : 0 < μ := div_pos hv_A hv_P
  have hμ1 : μ ≤ 1 := (div_le_one hv_P).mpr hfast
  have hT0 : 0 ≤ T := div_nonneg hR.le hv_P.le
  have hv_PT : v_P * T = R := mul_div_cancel₀ R hv_P.ne'
  have hv_AT : v_A * T = μ * R := by
    change v_A * (R / v_P) = (v_A / v_P) * R
    ring
  let A_T := A₀ + (v_A * T) • unitVec ψ_A
  have hA_sq : dist A_T P₀ ^ 2 = (R + r) ^ 2 := by
    rw [dist_agent_pursuer_sq_eq_lawOfCosines, hv_AT]
    let b := μ * R * Real.cos (aspectAngle P₀ A₀ ψ_A)
    let D := (R + r) ^ 2 - (μ * R * Real.sin (aspectAngle P₀ A₀ ψ_A)) ^ 2
    have hD : 0 ≤ D := fastRho_radicand_nonneg hμ0 hμ1 hR hr
    have hrew :
        dist P₀ A₀ ^ 2 + (μ * R) ^ 2 -
          2 * dist P₀ A₀ * (μ * R) * Real.cos (aspectAngle P₀ A₀ ψ_A) - (R + r) ^ 2 =
          (dist P₀ A₀ - b) ^ 2 - D := by
      dsimp [b, D]
      have htrig : Real.sin (aspectAngle P₀ A₀ ψ_A) ^ 2 +
          Real.cos (aspectAngle P₀ A₀ ψ_A) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      linear_combination -(μ ^ 2 * R ^ 2) * htrig
    have heq_sin : dist P₀ A₀ = b + Real.sqrt D := by
      rw [heq, pursuitFastRho_eq_sqrt_sin hμ0 hR]
    have hsub : (dist P₀ A₀ - b) ^ 2 = D := by
      rw [heq_sin, add_sub_cancel_left, Real.sq_sqrt hD]
    linarith
  have hA_eq : dist A_T P₀ = R + r := by nlinarith [dist_nonneg (x := A_T) (y := P₀)]
  obtain ⟨ψ_P, hdir⟩ := exists_unitVec_eq (A_T - P₀)
  rw [← dist_eq_norm] at hdir
  have hdist_end : dist A_T (P₀ + (v_P * T) • unitVec ψ_P) = r := by
    rw [dist_sub_const_smul_unitVec_of_eq (d := v_P * T) hdir, hv_PT, hA_eq,
      add_sub_cancel_left, abs_of_nonneg hr]
  refine ⟨ψ_P, isCollisionCourseTraj_iff.mpr
    ⟨hT0, hv_PT.le, simpleMotion_const_admissible v_P ψ_P P₀ T,
      .inr ⟨dist A_T P₀, dist_nonneg, hdir⟩, hdist_end.le⟩, hA_eq, hdist_end⟩

/-- Boundary-capture characterization (**Corollary 1**): under `0 < r ∨ v_A < v_P`,
`dist P₀ A₀ = pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r` holds if and only if
`A₀` is neutralized at `t = R / v_P` by a collision-course trajectory of length `R` at maximum
terminal range `dist (A₀ + (v_A * (R / v_P)) • unitVec ψ_A) P₀ = R + r`. -/
theorem exists_collisionCourse_length_R_iff_eq_pursuitFastRho
    {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hfast : v_A ≤ v_P) (hR : 0 < R) (hr : 0 ≤ r)
    (hnot : 0 < r ∨ v_A < v_P) :
    dist P₀ A₀ = pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r ↔
      ∃ ψ_P : ℝ,
        IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A (R / v_P)
          (fun s ↦ P₀ + (v_P * s) • unitVec ψ_P) ψ_P ∧
        dist (A₀ + (v_A * (R / v_P)) • unitVec ψ_A) P₀ = R + r := by
  let μ := v_A / v_P
  let T := R / v_P
  have hμ0 : 0 < μ := div_pos hv_A hv_P
  have hμ1 : μ ≤ 1 := (div_le_one hv_P).mpr hfast
  have hμ_not : 0 < r ∨ μ < 1 := hnot.imp id (div_lt_one hv_P).mpr
  have hv_AT : v_A * T = μ * R := by
    change v_A * (R / v_P) = (v_A / v_P) * R
    ring
  constructor
  · intro heq
    obtain ⟨ψ_P, hcc, hdist_R, -⟩ :=
      exists_collisionCourse_length_R_of_eq_pursuitFastRho hv_P hv_A hfast hR hr heq
    exact ⟨ψ_P, hcc, hdist_R⟩
  · rintro ⟨ψ_P, -, hdist_R⟩
    rw [eq_pursuitFastRho_iff_sq_eq dist_nonneg hμ0 hμ1 hR hr hμ_not, ← hv_AT,
      ← dist_agent_pursuer_sq_eq_lawOfCosines, hdist_R]

private noncomputable def radialFastRho (P₀ : EuclideanSpace ℝ (Fin 2)) (μ R r ψ_A : ℝ)
    (A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let c := inner ℝ (unitVec ψ_A) (P₀ - A) / dist P₀ A
  μ * R * (c + Real.sqrt (c ^ 2 - 1 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2)))

private lemma radialFastRho_eq_of_ne {P₀ A : EuclideanSpace ℝ (Fin 2)} (hAP : A ≠ P₀)
    (μ R r ψ_A : ℝ) :
    radialFastRho P₀ μ R r ψ_A A = pursuitFastRho (aspectAngle P₀ A ψ_A) μ R r := by
  simp only [radialFastRho, pursuitFastRho_apply, cos_aspectAngle_of_ne hAP ψ_A]

private lemma continuousOn_radialFastRho (P₀ : EuclideanSpace ℝ (Fin 2)) (μ R r ψ_A : ℝ) :
    ContinuousOn (radialFastRho P₀ μ R r ψ_A) {A | A ≠ P₀} := by
  have hc : ContinuousOn (fun A ↦ inner ℝ (unitVec ψ_A) (P₀ - A) / dist P₀ A) {A | A ≠ P₀} := by
    refine ContinuousOn.div ?_ ?_ (fun A hA ↦ dist_ne_zero.mpr (Ne.symm hA))
    · exact (continuous_const.inner (continuous_const.sub continuous_id)).continuousOn
    · exact (continuous_const.dist continuous_id).continuousOn
  exact continuousOn_const.mul
    (hc.add (((hc.pow 2).sub continuousOn_const).add continuousOn_const).sqrt)

/-- Away from `P₀`, the topological boundary `frontier (pursuitEZSet P₀ v_P v_A R r ψ_A)` coincides
with the critical-range locus `{A₀ | A₀ ≠ P₀ ∧ dist P₀ A₀ = pursuitFastRho (aspectAngle P₀ A₀ ψ_A)
(v_A / v_P) R r}` (**Corollary 1**). -/
theorem frontier_pursuitEZSet_fast_sdiff_singleton
    (P₀ : EuclideanSpace ℝ (Fin 2)) {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hfast : v_A ≤ v_P) (hR : 0 < R) (hr : 0 ≤ r) :
    frontier (pursuitEZSet P₀ v_P v_A R r ψ_A) \ {P₀} =
      {A₀ | A₀ ≠ P₀ ∧
        dist P₀ A₀ = pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r} := by
  let Z := pursuitEZSet P₀ v_P v_A R r ψ_A
  let μ := v_A / v_P
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun A ↦ dist P₀ A - radialFastRho P₀ μ R r ψ_A A
  have hφ_cont : ContinuousOn φ {A | A ≠ P₀} :=
    (continuous_const.dist continuous_id).continuousOn.sub
      (continuousOn_radialFastRho P₀ μ R r ψ_A)
  have hopen_ne : IsOpen {A : EuclideanSpace ℝ (Fin 2) | A ≠ P₀} := isOpen_ne
  ext A₀
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hfront, hne⟩
    refine ⟨hne, ?_⟩
    rcases lt_trichotomy (dist P₀ A₀)
      (pursuitFastRho (aspectAngle P₀ A₀ ψ_A) μ R r) with hlt | heq | hgt
    · exfalso
      have hU_open : IsOpen ({A | A ≠ P₀} ∩ {A | φ A < 0}) :=
        hφ_cont.isOpen_inter_preimage hopen_ne isOpen_Iio
      have hA₀_U : A₀ ∈ {A | A ≠ P₀} ∩ {A | φ A < 0} := by
        refine ⟨hne, ?_⟩
        simp only [Set.mem_ofPred_eq, φ, radialFastRho_eq_of_ne hne]
        linarith
      have hU_sub : {A | A ≠ P₀} ∩ {A | φ A < 0} ⊆ Z := by
        rintro A ⟨hAne, hφA⟩
        simp only [Set.mem_ofPred_eq, φ, radialFastRho_eq_of_ne hAne] at hφA
        exact (mem_pursuitEZSet_iff_le_pursuitFastRho hv_P hv_A hfast hR hr).mpr (by linarith)
      exact hfront.2 (mem_interior.mpr ⟨_, hU_sub, hU_open, hA₀_U⟩)
    · exact heq
    · exfalso
      have hU_open : IsOpen ({A | A ≠ P₀} ∩ {A | 0 < φ A}) :=
        hφ_cont.isOpen_inter_preimage hopen_ne isOpen_Ioi
      have hA₀_U : A₀ ∈ {A | A ≠ P₀} ∩ {A | 0 < φ A} := by
        refine ⟨hne, ?_⟩
        simp only [Set.mem_ofPred_eq, φ, radialFastRho_eq_of_ne hne]
        linarith
      have hU_disj : Disjoint ({A | A ≠ P₀} ∩ {A | 0 < φ A}) Z := by
        rw [Set.disjoint_left]
        rintro A ⟨hAne, hφA⟩ hAZ
        simp only [Set.mem_ofPred_eq, φ, radialFastRho_eq_of_ne hAne] at hφA
        have hle := (mem_pursuitEZSet_iff_le_pursuitFastRho hv_P hv_A hfast hR hr).mp hAZ
        linarith
      have hnot_cl : A₀ ∉ closure Z := by
        intro hcl
        obtain ⟨x, hxU, hxZ⟩ := mem_closure_iff_nhds.mp hcl _ (hU_open.mem_nhds hA₀_U)
        exact Set.disjoint_left.mp hU_disj hxU hxZ
      exact hnot_cl hfront.1
  · rintro ⟨hne, heq⟩
    refine ⟨⟨subset_closure
      ((mem_pursuitEZSet_iff_le_pursuitFastRho hv_P hv_A hfast hR hr).mpr heq.le), ?_⟩, hne⟩
    rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_ball.mem_iff]
    rintro ⟨ε, hε, hball⟩
    let d₀ := dist P₀ A₀
    have hd₀_pos : 0 < d₀ := dist_pos.mpr (Ne.symm hne)
    let scale := (d₀ + ε / 2) / d₀
    have hscale_pos : 0 < scale := div_pos (by linarith) hd₀_pos
    let A_ε := P₀ + scale • (A₀ - P₀)
    have hdist_Aε_A₀ : dist A_ε A₀ < ε := by
      have hdiff : A_ε - A₀ = ((ε / 2) / d₀) • (A₀ - P₀) := by
        have hsc : scale - 1 = (ε / 2) / d₀ := by
          dsimp [scale]
          field_simp [hd₀_pos.ne']
          ring
        calc
          A_ε - A₀ = (scale - 1) • (A₀ - P₀) := by
            dsimp [A_ε]
            rw [sub_smul, one_smul]
            abel
          _ = ((ε / 2) / d₀) • (A₀ - P₀) := by rw [hsc]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith) hd₀_pos.le), ← dist_eq_norm, dist_comm A₀ P₀]
      change (ε / 2) / d₀ * d₀ < ε
      rw [div_mul_cancel₀ _ hd₀_pos.ne']
      linarith
    have hdist_P₀_Aε : dist P₀ A_ε = d₀ + ε / 2 := by
      rw [dist_comm, dist_eq_norm]
      have hdiff : A_ε - P₀ = scale • (A₀ - P₀) := by dsimp [A_ε]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos, ← dist_eq_norm,
        dist_comm A₀ P₀]
      change scale * d₀ = d₀ + ε / 2
      dsimp [scale]
      exact div_mul_cancel₀ _ hd₀_pos.ne'
    have hang_eq : aspectAngle P₀ A_ε ψ_A = aspectAngle P₀ A₀ ψ_A := by
      have hlos : P₀ - A_ε = scale • (P₀ - A₀) := by
        calc
          P₀ - (P₀ + scale • (A₀ - P₀)) = -(scale • (A₀ - P₀)) := sub_add_cancel_left _ _
          _ = scale • (P₀ - A₀) := by rw [← smul_neg, neg_sub]
      simp only [aspectAngle_def, hlos, inner_smul_right, EuclideanGeometry.planarCross_smul_right]
      have hcx :
          (⟨scale * inner ℝ (unitVec ψ_A) (P₀ - A₀),
              scale * EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩ : ℂ) =
            (scale : ℂ) *
              ⟨inner ℝ (unitVec ψ_A) (P₀ - A₀),
                EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩ := by
        apply Complex.ext <;> simp
      rw [hcx, Complex.arg_real_mul _ hscale_pos]
    have hnot_mem : A_ε ∉ Z := by
      rw [mem_pursuitEZSet_iff_le_pursuitFastRho hv_P hv_A hfast hR hr, hdist_P₀_Aε, hang_eq]
      dsimp [d₀]
      linarith
    exact hnot_mem (hball (Metric.mem_ball.mpr hdist_Aε_A₀))

/-- **Topological boundary of the fast-pursuer Engagement Zone (`Corollary 1`).** When
`0 < r ∨ v_A < v_P` (so `P₀` lies strictly in the interior of `pursuitEZSet`),
`frontier (pursuitEZSet P₀ v_P v_A R r ψ_A) = {A₀ | dist P₀ A₀ = pursuitFastRho
(aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r}`. -/
theorem frontier_pursuitEZSet_fast
    (P₀ : EuclideanSpace ℝ (Fin 2)) {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hfast : v_A ≤ v_P) (hR : 0 < R) (hr : 0 ≤ r)
    (hnot : 0 < r ∨ v_A < v_P) :
    frontier (pursuitEZSet P₀ v_P v_A R r ψ_A) =
      {A₀ | dist P₀ A₀ = pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r} := by
  let μ := v_A / v_P
  have hμ0 : 0 < μ := div_pos hv_A hv_P
  have hμ1 : μ ≤ 1 := (div_le_one hv_P).mpr hfast
  have hmin_pos : 0 < (1 - μ) * R + r := by
    rcases hnot with hr_pos | hlt
    · have : 0 ≤ (1 - μ) * R := mul_nonneg (sub_nonneg.mpr hμ1) hR.le
      linarith
    · have hμ_lt : μ < 1 := (div_lt_one hv_P).mpr hlt
      have : 0 < (1 - μ) * R := mul_pos (sub_pos.mpr hμ_lt) hR
      linarith
  have hP₀_int : P₀ ∈ interior (pursuitEZSet P₀ v_P v_A R r ψ_A) := by
    rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_ball.mem_iff]
    refine ⟨(1 - μ) * R + r, hmin_pos, fun A hA ↦ ?_⟩
    rw [mem_pursuitEZSet_iff_le_pursuitFastRho hv_P hv_A hfast hR hr]
    have hdist : dist P₀ A < (1 - μ) * R + r := by
      rw [dist_comm]; exact Metric.mem_ball.mp hA
    have hlow : (1 - μ) * R + r ≤ pursuitFastRho (aspectAngle P₀ A ψ_A) μ R r := by
      have htrig :
          (R + r) ^ 2 - (μ * R * Real.sin (aspectAngle P₀ A ψ_A)) ^ 2 -
            ((1 - μ) * R + r - μ * R * Real.cos (aspectAngle P₀ A ψ_A)) ^ 2 =
            2 * μ * R * (1 + Real.cos (aspectAngle P₀ A ψ_A)) * ((1 - μ) * R + r) := by
        have hs : Real.sin (aspectAngle P₀ A ψ_A) ^ 2 +
            Real.cos (aspectAngle P₀ A ψ_A) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        linear_combination -(μ ^ 2 * R ^ 2) * hs
      have hcos : -1 ≤ Real.cos (aspectAngle P₀ A ψ_A) := Real.neg_one_le_cos _
      have hprod : 0 ≤ 2 * μ * R * (1 + Real.cos (aspectAngle P₀ A ψ_A)) * ((1 - μ) * R + r) := by
        have h1c : 0 ≤ 1 + Real.cos (aspectAngle P₀ A ψ_A) := by linarith
        positivity
      have hsq : ((1 - μ) * R + r - μ * R * Real.cos (aspectAngle P₀ A ψ_A)) ^ 2 ≤
          (R + r) ^ 2 - (μ * R * Real.sin (aspectAngle P₀ A ψ_A)) ^ 2 := by linarith
      rw [pursuitFastRho_eq_sqrt_sin hμ0 hR]
      linarith [Real.le_sqrt_of_sq_le hsq]
    exact hdist.le.trans hlow
  have hP₀_not_front : P₀ ∉ frontier (pursuitEZSet P₀ v_P v_A R r ψ_A) := fun h ↦ h.2 hP₀_int
  have hP₀_not_eq : dist P₀ P₀ ≠ pursuitFastRho (aspectAngle P₀ P₀ ψ_A) μ R r := by
    rw [dist_self]
    have hle := r_le_pursuitFastRho (ξ := aspectAngle P₀ P₀ ψ_A) hμ0 hμ1 hR hr
    rcases hnot with hr_pos | hlt
    · linarith
    · have hμ_lt : μ < 1 := (div_lt_one hv_P).mpr hlt
      have hlow : (1 - μ) * R + r ≤ pursuitFastRho (aspectAngle P₀ P₀ ψ_A) μ R r := by
        have htrig :
            (R + r) ^ 2 - (μ * R * Real.sin (aspectAngle P₀ P₀ ψ_A)) ^ 2 -
              ((1 - μ) * R + r - μ * R * Real.cos (aspectAngle P₀ P₀ ψ_A)) ^ 2 =
              2 * μ * R * (1 + Real.cos (aspectAngle P₀ P₀ ψ_A)) * ((1 - μ) * R + r) := by
          have hs : Real.sin (aspectAngle P₀ P₀ ψ_A) ^ 2 +
              Real.cos (aspectAngle P₀ P₀ ψ_A) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
          linear_combination -(μ ^ 2 * R ^ 2) * hs
        have hcos : -1 ≤ Real.cos (aspectAngle P₀ P₀ ψ_A) := Real.neg_one_le_cos _
        have hprod :
            0 ≤ 2 * μ * R * (1 + Real.cos (aspectAngle P₀ P₀ ψ_A)) * ((1 - μ) * R + r) := by
          have h1c : 0 ≤ 1 + Real.cos (aspectAngle P₀ P₀ ψ_A) := by linarith
          positivity
        have hsq : ((1 - μ) * R + r - μ * R * Real.cos (aspectAngle P₀ P₀ ψ_A)) ^ 2 ≤
            (R + r) ^ 2 - (μ * R * Real.sin (aspectAngle P₀ P₀ ψ_A)) ^ 2 := by linarith
        rw [pursuitFastRho_eq_sqrt_sin hμ0 hR]
        linarith [Real.le_sqrt_of_sq_le hsq]
      linarith
  have hsdiff := frontier_pursuitEZSet_fast_sdiff_singleton P₀ (ψ_A := ψ_A) hv_P hv_A hfast hR hr
  ext A₀
  simp only [Set.mem_ofPred_eq]
  by_cases hA₀ : A₀ = P₀
  · rw [hA₀]
    exact ⟨fun h ↦ False.elim (hP₀_not_front h), fun h ↦ False.elim (hP₀_not_eq h)⟩
  · have hmem_iff := Set.ext_iff.mp hsdiff A₀
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, hA₀,
      not_false_eq_true, and_true] at hmem_iff
    exact hmem_iff.trans (and_iff_right hA₀)

end BoundaryCharacterization

/-! ### Comparison with Cardioid EZ and Fixed-Aspect-Angle Interpretation -/

section CardioidComparisonAndFixedAspect

/-- At head-on aspect angle `ξ = 0`, `pursuitFastRho 0 μ R r = (1 + μ) * R + r`. -/
theorem pursuitFastRho_zero_eq {μ R r : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hr : 0 ≤ r) :
    pursuitFastRho 0 μ R r = (1 + μ) * R + r := by
  rw [pursuitFastRho_eq_sqrt_sin hμ hR, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    zero_pow (by decide), sub_zero, Real.sqrt_sq (by linarith)]
  ring

/-- At tail-chase aspect angle `ξ = π`, `pursuitFastRho Real.pi μ R r = (1 - μ) * R + r`
(`0 < μ`, `0 < R`, `0 ≤ r`). -/
theorem pursuitFastRho_pi_eq {μ R r : ℝ} (hμ0 : 0 < μ) (hR : 0 < R) (hr : 0 ≤ r) :
    pursuitFastRho Real.pi μ R r = (1 - μ) * R + r := by
  rw [pursuitFastRho_eq_sqrt_sin hμ0 hR, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero,
    zero_pow (by decide), sub_zero, Real.sqrt_sq (by linarith)]
  ring

/-- Global sharp radial envelope for the fast-pursuer critical capture radius (`0 < μ`, `μ ≤ 1`,
`0 < R`, `0 ≤ r`): `(1 - μ) * R + r ≤ pursuitFastRho ξ μ R r ≤ (1 + μ) * R + r`. -/
theorem pursuitFastRho_bounds {ξ μ R r : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hR : 0 < R) (hr : 0 ≤ r) :
    (1 - μ) * R + r ≤ pursuitFastRho ξ μ R r ∧ pursuitFastRho ξ μ R r ≤ (1 + μ) * R + r := by
  rw [pursuitFastRho_eq_sqrt_sin hμ0 hR]
  have hμR : 0 < μ * R := mul_pos hμ0 hR
  constructor
  · have htrig :
        (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 -
          ((1 - μ) * R + r - μ * R * Real.cos ξ) ^ 2 =
          2 * μ * R * (1 + Real.cos ξ) * ((1 - μ) * R + r) := by
      have hs : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
      linear_combination -(μ ^ 2 * R ^ 2) * hs
    have hcos : -1 ≤ Real.cos ξ := Real.neg_one_le_cos ξ
    have h1cos : 0 ≤ 1 + Real.cos ξ := by linarith
    have hmin : 0 ≤ (1 - μ) * R + r := by nlinarith
    have hprod : 0 ≤ 2 * μ * R * (1 + Real.cos ξ) * ((1 - μ) * R + r) := by positivity
    have hsq : ((1 - μ) * R + r - μ * R * Real.cos ξ) ^ 2 ≤
        (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 := by linarith
    linarith [Real.le_sqrt_of_sq_le hsq]
  · have hcos : Real.cos ξ ≤ 1 := Real.cos_le_one ξ
    have hrhs_nonneg : 0 ≤ (1 + μ) * R + r - μ * R * Real.cos ξ := by nlinarith
    have hrad_le : (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 ≤
        ((1 + μ) * R + r - μ * R * Real.cos ξ) ^ 2 := by
      have hle1 : R + r ≤ (1 + μ) * R + r - μ * R * Real.cos ξ := by nlinarith
      nlinarith [sq_nonneg (μ * R * Real.sin ξ)]
    have hsqrt_le : Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2) ≤
        (1 + μ) * R + r - μ * R * Real.cos ξ :=
      Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, hrad_le⟩
    linarith

/-- Comparison with the cardioid Engagement Zone approximation:
for `0 < μ`, `0 < R`, `0 ≤ r`, `pursuitFastRho ξ μ R r ≤ pursuitOldRho ξ μ R r`. -/
theorem pursuitFastRho_le_pursuitOldRho {ξ μ R r : ℝ} (hμ0 : 0 < μ)
    (hR : 0 < R) (hr : 0 ≤ r) :
    pursuitFastRho ξ μ R r ≤ pursuitOldRho ξ μ R r := by
  rw [pursuitFastRho_eq_sqrt_sin hμ0 hR, pursuitOldRho_eq_cos_add]
  have hsqrt_le : Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2) ≤ R + r := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    linarith [sq_nonneg (μ * R * Real.sin ξ)]
  linarith

/-- Strict inequality `pursuitFastRho ξ μ R r < pursuitOldRho ξ μ R r` whenever `Real.sin ξ ≠ 0`
(`0 < μ`, `0 < R`, `0 ≤ r`), showing that the cardioid approximation strictly overestimates the
exact fast-pursuer Engagement Zone away from `ξ ∈ {0, ±π}`. -/
theorem pursuitFastRho_lt_pursuitOldRho_of_sin_ne_zero {ξ μ R r : ℝ}
    (hμ0 : 0 < μ) (hR : 0 < R) (hr : 0 ≤ r) (hsin : Real.sin ξ ≠ 0) :
    pursuitFastRho ξ μ R r < pursuitOldRho ξ μ R r := by
  rw [pursuitFastRho_eq_sqrt_sin hμ0 hR, pursuitOldRho_eq_cos_add]
  have hpos_term : 0 < (μ * R * Real.sin ξ) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hμ0.ne' hR.ne') hsin)
  have hsqrt_lt : Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2) < R + r := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  linarith

/-- Fixed-aspect-angle interpretation: holding the aspect angle `ξ₀` constant yields the closed
Euclidean disk `Metric.closedBall P₀ (pursuitFastRho ξ₀ μ R r)` centered at `P₀`. -/
theorem pursuitEZSet_fixed_aspect_is_closedBall (P₀ : EuclideanSpace ℝ (Fin 2))
    (ξ₀ μ R r : ℝ) :
    {A₀ | dist P₀ A₀ ≤ pursuitFastRho ξ₀ μ R r} =
      Metric.closedBall P₀ (pursuitFastRho ξ₀ μ R r) := by
  ext A₀
  simp [Metric.mem_closedBall, dist_comm]

/-- Equivalence between the fixed-`ψ_A` Engagement Zone `pursuitEZSet` and the fixed-aspect-angle
disk `Metric.closedBall P₀ (pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r)`. -/
theorem mem_pursuitEZSet_iff_mem_closedBall_aspectAngle
    {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hfast : v_A ≤ v_P) (hR : 0 < R) (hr : 0 ≤ r) :
    A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A ↔
      A₀ ∈ Metric.closedBall P₀
        (pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r) := by
  rw [mem_pursuitEZSet_iff_le_pursuitFastRho hv_P hv_A hfast hR hr, Metric.mem_closedBall,
    dist_comm]

/-- Boundary correspondence between the fixed-`ψ_A` Engagement Zone frontier and the
fixed-aspect-angle circle
`Metric.sphere P₀ (pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r)`. -/
theorem mem_frontier_pursuitEZSet_iff_mem_sphere_aspectAngle
    {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hfast : v_A ≤ v_P) (hR : 0 < R) (hr : 0 ≤ r)
    (hnot : 0 < r ∨ v_A < v_P) :
    A₀ ∈ frontier (pursuitEZSet P₀ v_P v_A R r ψ_A) ↔
      A₀ ∈ Metric.sphere P₀
        (pursuitFastRho (aspectAngle P₀ A₀ ψ_A) (v_A / v_P) R r) := by
  rw [frontier_pursuitEZSet_fast P₀ hv_P hv_A hfast hR hr hnot, Set.mem_ofPred_eq,
    Metric.mem_sphere, dist_comm]

end CardioidComparisonAndFixedAspect

end Papers.arxiv_2311_06165
