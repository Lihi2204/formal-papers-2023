module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Ruikun Zhou, Haocheng
   Chang, Jun Liu, "Harmonic Control Lyapunov Barrier Functions for Constrained Optimal Control
   with Reach-Avoid Specifications", arXiv:2310.02869 (v2), https://arxiv.org/abs/2310.02869.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2310_02869.HarmonicCLBF

import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Numerical Benchmark Domains, Dynamical Systems, and Joint Non-Vacuity Witness

Section 4 (`root.tex` lines 378--585) and Appendix I (`root.tex` lines 611--683), together with
an explicit 2D concentric annulus joint non-vacuity witness, for Amartya Mukherjee, Ruikun Zhou,
Haocheng Chang, and Jun Liu, *Harmonic Control Lyapunov Barrier Functions for Constrained Optimal
Control with Reach-Avoid Specifications* (`arXiv:2310.02869v2`).

## Main declarations

* `Papers.arxiv_2310_02869.annulusState`, `Papers.arxiv_2310_02869.annulusGoal`,
  `Papers.arxiv_2310_02869.annulusUnsafe`, `Papers.arxiv_2310_02869.annulusHarmonicV`:
  radial logarithmic harmonic CLBF $V(x) = \log\|x\| / \log 2$ on the 2D annulus
  $1 < \|x\| < 2$.
* `Papers.arxiv_2310_02869.isHarmonicCLBFWith_annulus`,
  `Papers.arxiv_2310_02869.isCLBFWith_annulus`,
  `Papers.arxiv_2310_02869.not_differentiableAt_annulusHarmonicV_unit`: joint verification that
  `annulusHarmonicV` is both a harmonic CLBF (`c = 1`) and a CLBF (`lam = 1 / (2 * Real.log 2)`)
  for unit-ball velocity control, while failing differentiability along the unit circle
  `sphere 0 1 ⊆ frontier (safeInterior annulusState annulusGoal annulusUnsafe)`.
* `Papers.arxiv_2310_02869.isReachAvoidPartition_problem1`,
  `Papers.arxiv_2310_02869.isReachAvoidPartition_problem2`,
  `Papers.arxiv_2310_02869.isReachAvoidPartition_quad2d`: reach-avoid domain verification for
  the open goal interiors (`problem1GoalOpen`, `problem2GoalOpen`, `quad2dGoalOpen`) of the
  Problem I, Problem II, and 2D Quadrotor benchmarks in Section 4.
* `Papers.arxiv_2310_02869.roomba_isMinOn_inner`,
  `Papers.arxiv_2310_02869.diffDrive_isMinOn_inner`,
  `Papers.arxiv_2310_02869.carRobot_isMinOn_inner`,
  `Papers.arxiv_2310_02869.quad2dNormGrad_sq_sum_eq_one`: Appendix I dynamics, admissible
  control sets, optimal controllers minimizing $\langle \nabla V(x), f(x, u) \rangle$, and unit
  normalization of the 2D Quadrotor gradient direction.

## Source correspondence

- `root.tex` Section 4.1 (lines 385--400): `problem1State`, `problem1Goal`, `problem1GoalOpen`,
  `problem1Unsafe`.
- `root.tex` Section 4.2 (lines 474--487): `problem2State`, `problem2Goal`, `problem2GoalOpen`,
  `problem2Unsafe`.
- `root.tex` Section 4.3 (lines 533--567): `quad2dState`, `quad2dGoal`, `quad2dGoalOpen`,
  `quad2dUnsafe`, `quad2dNormGrad`, `quad2dPIDController`.
- `root.tex` Appendix I (lines 611--683): `roombaDynamics`, `roombaOptControl`,
  `diffDriveDynamics`, `diffDriveOptControl`, `carRobotDynamics`, `carRobotOptControl`,
  `quad2dParams`, `quad2dDynamics`, `quad2dControlSet`.
-/

public section

namespace Papers.arxiv_2310_02869

open InnerProductSpace Metric Set Filter Topology
open scoped RealInnerProductSpace

section AnnulusWitness

/-- Admissible state disk $\mathcal{S} = \overline{B_2(0)} \subset \mathbb{R}^2$. -/
@[expose] noncomputable def annulusState : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2

/-- Open inner goal disk $\mathcal{S}_{\mathrm{goal}} = B_1(0) \subset \mathbb{R}^2$. -/
@[expose] noncomputable def annulusGoal : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Outer boundary unsafe circle $\mathcal{S}_{\mathrm{unsafe}} = \partial B_2(0)$. -/
@[expose] noncomputable def annulusUnsafe : Set (EuclideanSpace ℝ (Fin 2)) :=
  sphere (0 : EuclideanSpace ℝ (Fin 2)) 2

/-- Radial harmonic CLBF on the 2D annulus $1 < \|x\| < 2$, extended continuously by $0$ on
$\overline{B_1(0)}$ and by $1$ outside $B_2(0)$. -/
@[expose] noncomputable def annulusHarmonicV (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x‖ ≤ 1 then 0 else if ‖x‖ ≤ 2 then Real.log ‖x‖ / Real.log 2 else 1

/-- Defining equality for `annulusState`. -/
lemma annulusState_def :
    annulusState = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := rfl

/-- Defining equality for `annulusGoal`. -/
lemma annulusGoal_def :
    annulusGoal = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Defining equality for `annulusUnsafe`. -/
lemma annulusUnsafe_def :
    annulusUnsafe = sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := rfl

/-- Defining equality for `annulusHarmonicV`. -/
lemma annulusHarmonicV_def (x : EuclideanSpace ℝ (Fin 2)) :
    annulusHarmonicV x =
      if ‖x‖ ≤ 1 then 0 else if ‖x‖ ≤ 2 then Real.log ‖x‖ / Real.log 2 else 1 := rfl

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log 2 ≠ 0 :=
  log_two_pos.ne'

private lemma annulusHarmonicV_of_norm_le_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    annulusHarmonicV x = 0 := by
  simp [annulusHarmonicV_def, hx]

private lemma annulusHarmonicV_of_norm_between {x : EuclideanSpace ℝ (Fin 2)}
    (hx1 : 1 < ‖x‖) (hx2 : ‖x‖ ≤ 2) :
    annulusHarmonicV x = Real.log ‖x‖ / Real.log 2 := by
  have hnot1 : ¬ ‖x‖ ≤ 1 := not_le.mpr hx1
  simp [annulusHarmonicV_def, hnot1, hx2]

private lemma annulusHarmonicV_eq_log_max_min (x : EuclideanSpace ℝ (Fin 2)) :
    annulusHarmonicV x = Real.log (max 1 (min 2 ‖x‖)) / Real.log 2 := by
  by_cases hx1 : ‖x‖ ≤ 1
  · have hmin : min 2 ‖x‖ = ‖x‖ := min_eq_right (by linarith)
    have hmax : max 1 ‖x‖ = 1 := max_eq_left hx1
    simp [annulusHarmonicV_of_norm_le_one hx1, hmin, hmax]
  · push Not at hx1
    by_cases hx2 : ‖x‖ ≤ 2
    · have hmin : min 2 ‖x‖ = ‖x‖ := min_eq_right hx2
      have hmax : max 1 ‖x‖ = ‖x‖ := max_eq_right hx1.le
      rw [annulusHarmonicV_of_norm_between hx1 hx2, hmin, hmax]
    · push Not at hx2
      have hmin : min 2 ‖x‖ = 2 := min_eq_left hx2.le
      have hnot1 : ¬ ‖x‖ ≤ 1 := not_le.mpr hx1
      have hnot2 : ¬ ‖x‖ ≤ 2 := not_le.mpr hx2
      simp [annulusHarmonicV_def, hnot1, hnot2, hmin, div_self log_two_ne_zero]

/-- The 2D concentric annulus triple `(annulusState, annulusGoal, annulusUnsafe)` forms a valid
reach-avoid partition. -/
theorem isReachAvoidPartition_annulus :
    IsReachAvoidPartition annulusState annulusGoal annulusUnsafe where
  isCompact_state := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  goal_subset := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  isOpen_goal := isOpen_ball
  unsafe_subset := sphere_subset_closedBall
  isCompact_unsafe := isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 2

/-- The topological frontier of `annulusState` is contained in `annulusUnsafe`. -/
theorem frontier_annulusState_subset : frontier annulusState ⊆ annulusUnsafe :=
  Metric.frontier_closedBall_subset_sphere

/-- The closure of `annulusGoal` is disjoint from `frontier annulusState ∪ annulusUnsafe`. -/
theorem disjoint_closure_annulusGoal :
    Disjoint (closure annulusGoal) (frontier annulusState ∪ annulusUnsafe) := by
  refine Set.disjoint_left.mpr fun x hxG hxFU ↦ ?_
  have hx1 : ‖x‖ ≤ 1 := by
    have hxcl : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      closure_ball_subset_closedBall hxG
    simpa [dist_zero_right] using hxcl
  have hxsph : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rcases hxFU with hxF | hxU
    · exact frontier_annulusState_subset hxF
    · exact hxU
  have hx2 : ‖x‖ = 2 := by simpa [dist_zero_right] using hxsph
  linarith

/-- On `safeInterior annulusState annulusGoal annulusUnsafe`, membership is equivalent to
`1 < ‖x‖ ∧ ‖x‖ < 2`. -/
theorem safeInterior_annulus_eq :
    safeInterior annulusState annulusGoal annulusUnsafe =
      {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖ ∧ ‖x‖ < 2} := by
  ext x
  rw [mem_safeInterior, annulusState_def, annulusGoal_def, annulusUnsafe_def,
    interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0),
    closure_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 : ℝ) ≠ 0)]
  simp only [mem_ball, mem_closedBall, mem_sphere, dist_zero_right, mem_ofPred_eq, not_le]
  constructor
  · rintro ⟨hx2, hx1, _⟩
    exact ⟨hx1, hx2⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨hx2, hx1, hx2.ne⟩

private lemma continuous_annulusHarmonicV : Continuous annulusHarmonicV := by
  have heq : annulusHarmonicV = fun x ↦ Real.log (max 1 (min 2 ‖x‖)) / Real.log 2 :=
    funext annulusHarmonicV_eq_log_max_min
  rw [heq]
  refine Continuous.div_const ?_ _
  refine Continuous.log (continuous_const.max (continuous_const.min continuous_norm)) fun x ↦ ?_
  linarith [le_max_left (1 : ℝ) (min 2 ‖x‖)]

private lemma harmonicOnNhd_annulusHarmonicV :
    HarmonicOnNhd annulusHarmonicV (safeInterior annulusState annulusGoal annulusUnsafe) := by
  have hlog : HarmonicOnNhd
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((Real.log 2)⁻¹ : ℝ) • Real.log ‖y‖)
      ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) := by
    have hbase := TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)
      (0 : EuclideanSpace ℝ (Fin 2))
    exact HarmonicOnNhd.const_smul (c := ((Real.log 2)⁻¹ : ℝ))
      (by simpa only [sub_zero] using hbase)
  intro x hx
  have hx' : 1 < ‖x‖ ∧ ‖x‖ < 2 := by
    rwa [safeInterior_annulus_eq] at hx
  have hxne : x ∈ ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h0
    rw [h0, norm_zero] at hx'
    linarith
  have hev : annulusHarmonicV =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ ((Real.log 2)⁻¹ : ℝ) • Real.log ‖y‖ := by
    have hmem : safeInterior annulusState annulusGoal annulusUnsafe ∈ 𝓝 x :=
      isReachAvoidPartition_annulus.isOpen_safeInterior.mem_nhds hx
    filter_upwards [hmem] with y hy
    rw [safeInterior_annulus_eq] at hy
    rw [annulusHarmonicV_of_norm_between hy.1 hy.2.le, smul_eq_mul, div_eq_inv_mul]
  exact (harmonicAt_congr_nhds hev).mpr (hlog x hxne)

/-- `annulusHarmonicV` is a harmonic CLBF (`def:harmonicclbf`) with barrier level `c = 1` on
`(annulusState, annulusGoal, annulusUnsafe)`. -/
theorem isHarmonicCLBFWith_annulus :
    IsHarmonicCLBFWith annulusState annulusGoal annulusUnsafe annulusHarmonicV 1 where
  c_pos := zero_lt_one
  continuousOn_state := continuous_annulusHarmonicV.continuousOn
  harmonicOnNhd_safeInterior := harmonicOnNhd_annulusHarmonicV
  eq_zero_closure_goal := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by
      have hxcl : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        closure_ball_subset_closedBall hx
      simpa [dist_zero_right] using hxcl
    exact annulusHarmonicV_of_norm_le_one hx1
  eq_c_frontier_union_unsafe := by
    intro x hx
    have hxsph : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rcases hx with hxF | hxU
      · exact frontier_annulusState_subset hxF
      · exact hxU
    have hx2 : ‖x‖ = 2 := by simpa [dist_zero_right] using hxsph
    rw [annulusHarmonicV_of_norm_between (by linarith) (by linarith), hx2,
      div_self log_two_ne_zero]
    rfl

private lemma hasGradientAt_annulusHarmonicV_of_between {x : EuclideanSpace ℝ (Fin 2)}
    (hx1 : 1 < ‖x‖) (hx2 : ‖x‖ < 2) :
    HasGradientAt annulusHarmonicV (((Real.log 2)⁻¹ * (‖x‖ ^ 2)⁻¹) • x) x := by
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx1
    linarith
  have hfderiv_log : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖)
      ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_log_norm_of_ne hxne
  have hfderiv_scaled : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.log 2)⁻¹ * Real.log ‖y‖)
      (((Real.log 2)⁻¹ * (‖x‖ ^ 2)⁻¹) • innerSL ℝ x) x := by
    simpa [mul_smul] using hfderiv_log.const_mul (Real.log 2)⁻¹
  have hdual : toDual ℝ (EuclideanSpace ℝ (Fin 2)) (((Real.log 2)⁻¹ * (‖x‖ ^ 2)⁻¹) • x) =
      ((Real.log 2)⁻¹ * (‖x‖ ^ 2)⁻¹) • innerSL ℝ x := by
    ext y
    simp [innerSL_apply_apply]
  have hgrad_scaled : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.log 2)⁻¹ * Real.log ‖y‖)
      (((Real.log 2)⁻¹ * (‖x‖ ^ 2)⁻¹) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact hfderiv_scaled
  have hev : annulusHarmonicV =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.log 2)⁻¹ * Real.log ‖y‖ := by
    have hxmem : x ∈ safeInterior annulusState annulusGoal annulusUnsafe := by
      rw [safeInterior_annulus_eq]
      exact ⟨hx1, hx2⟩
    filter_upwards [isReachAvoidPartition_annulus.isOpen_safeInterior.mem_nhds hxmem] with y hy
    rw [safeInterior_annulus_eq] at hy
    rw [annulusHarmonicV_of_norm_between hy.1 hy.2.le, div_eq_inv_mul]
  exact hgrad_scaled.congr_of_eventuallyEq hev

/-- Joint non-vacuity witness: `annulusHarmonicV` satisfies `IsCLBFWith` (`def:clbf`) with
`c = 1`, `lam = 1 / (2 * Real.log 2)`, single-integrator dynamics `f(x, u) = u`, and unit-ball
control set `closedBall 0 1` on `annulusState`, `closure annulusGoal`, `annulusUnsafe`. -/
theorem isCLBFWith_annulus :
    IsCLBFWith annulusState (closure annulusGoal) annulusUnsafe
      (fun _ u ↦ u) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      annulusHarmonicV 1 (1 / (2 * Real.log 2)) where
  c_pos := zero_lt_one
  lam_pos := by positivity [log_two_pos]
  eq_zero_goal := isHarmonicCLBFWith_annulus.eq_zero_closure_goal
  pos_sdiff_goal := by
    intro s ⟨hsS, hsNotG⟩
    have hs2 : ‖s‖ ≤ 2 := by simpa [annulusState_def, dist_zero_right] using hsS
    have hs1 : 1 < ‖s‖ := by
      by_contra hle
      push Not at hle
      have hmem : s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simpa [dist_zero_right] using hle
      rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 : ℝ) ≠ 0)] at hmem
      exact hsNotG hmem
    rw [annulusHarmonicV_of_norm_between hs1 hs2]
    exact div_pos (Real.log_pos hs1) log_two_pos
  ge_unsafe := fun s hs ↦ (isHarmonicCLBFWith_annulus.eq_c_unsafe hs).ge
  lt_sdiff_unsafe := by
    intro s ⟨hsS, hsNotU⟩
    have hs2_le : ‖s‖ ≤ 2 := by simpa [annulusState_def, dist_zero_right] using hsS
    have hs2_ne : ‖s‖ ≠ 2 := by
      intro heq
      apply hsNotU
      simpa [annulusUnsafe_def, dist_zero_right] using heq
    have hs2 : ‖s‖ < 2 := lt_of_le_of_ne hs2_le hs2_ne
    by_cases hs1 : ‖s‖ ≤ 1
    · rw [annulusHarmonicV_of_norm_le_one hs1]
      exact zero_lt_one
    · push Not at hs1
      rw [annulusHarmonicV_of_norm_between hs1 hs2.le, div_lt_one log_two_pos]
      exact Real.log_lt_log (by linarith) hs2
  exists_controller := by
    refine ⟨fun s ↦ -((‖s‖)⁻¹ • s), ?_, ?_⟩
    · intro s hs
      rw [safeRegion_def, closure_closure, ← safeRegion_def,
        IsReachAvoidPartition.safeRegion_eq_safeInterior frontier_annulusState_subset,
        safeInterior_annulus_eq] at hs
      have hne : ‖s‖ ≠ 0 := by linarith [hs.1]
      simp [dist_zero_right, norm_smul, inv_mul_cancel₀ hne]
    · intro s hs
      rw [safeRegion_def, closure_closure, ← safeRegion_def,
        IsReachAvoidPartition.safeRegion_eq_safeInterior frontier_annulusState_subset,
        safeInterior_annulus_eq] at hs
      have hgrad : gradient annulusHarmonicV s = (((Real.log 2)⁻¹ * (‖s‖ ^ 2)⁻¹) • s) :=
        (hasGradientAt_annulusHarmonicV_of_between hs.1 hs.2).gradient
      have hne : ‖s‖ ≠ 0 := by linarith [hs.1]
      have hinner : ⟪gradient annulusHarmonicV s, -((‖s‖)⁻¹ • s)⟫_ℝ =
          -((Real.log 2)⁻¹ * (‖s‖)⁻¹) := by
        rw [hgrad, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hne]
      rw [hinner, annulusHarmonicV_of_norm_between hs.1 hs.2.le]
      have hmul : ‖s‖ * Real.log ‖s‖ ≤ 2 * Real.log 2 :=
        mul_le_mul hs.2.le (Real.log_le_log (by linarith [hs.1]) hs.2.le)
          (Real.log_pos hs.1).le (by norm_num)
      have h1 : 1 / (2 * Real.log 2) * (Real.log ‖s‖ / Real.log 2) =
          Real.log ‖s‖ / (2 * (Real.log 2) ^ 2) := by ring
      have h2 : (Real.log 2)⁻¹ * (‖s‖)⁻¹ = (2 * Real.log 2) / (2 * ‖s‖ * (Real.log 2) ^ 2) := by
        field_simp [hne, log_two_ne_zero]
      have hden : 0 < 2 * ‖s‖ * (Real.log 2) ^ 2 := by positivity [hs.1, log_two_pos]
      have hnum : Real.log ‖s‖ * (2 * ‖s‖ * (Real.log 2) ^ 2) ≤
          (2 * Real.log 2) * (2 * (Real.log 2) ^ 2) := by
        nlinarith [sq_pos_of_pos log_two_pos]
      have hquot : 1 / (2 * Real.log 2) * (Real.log ‖s‖ / Real.log 2) ≤
          (Real.log 2)⁻¹ * (‖s‖)⁻¹ := by
        rw [h1, h2]
        exact (div_le_div_iff₀ (by positivity [log_two_pos]) hden).mpr hnum
      linarith

/-- The inner boundary circle `sphere 0 1` is contained in
`frontier (safeInterior annulusState annulusGoal annulusUnsafe)`. -/
theorem sphere_one_subset_frontier_safeInterior_annulus :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      frontier (safeInterior annulusState annulusGoal annulusUnsafe) := by
  intro x hx
  have hx1 : ‖x‖ = 1 := by simpa [dist_zero_right] using hx
  rw [isReachAvoidPartition_annulus.isOpen_safeInterior.frontier_eq, safeInterior_annulus_eq]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    refine ⟨(1 + δ) • x, ?_, ?_⟩
    · simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, hx1, mul_one,
        abs_of_pos (by linarith : 0 < 1 + δ)]
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm]
      have hsub : x - (1 + δ) • x = (-δ) • x := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos, hx1, mul_one]
      exact hδ_lt_eps
  · simp [hx1]

/-- `annulusHarmonicV` is not differentiable at any point of the unit circle `‖x‖ = 1`
(demonstrating boundary non-smoothness on `frontier (safeInterior ...)`). -/
theorem not_differentiableAt_annulusHarmonicV_unit {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) : ¬ DifferentiableAt ℝ annulusHarmonicV x := by
  intro hd
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 + t) • x
  have hγ : HasDerivAt γ x 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x
  have hd0 : HasFDerivAt annulusHarmonicV (fderiv ℝ annulusHarmonicV x) (γ 0) := by
    simpa [γ] using hd.hasFDerivAt
  have hcomp : HasDerivAt (annulusHarmonicV ∘ γ) (fderiv ℝ annulusHarmonicV x x) 0 :=
    hd0.comp_hasDerivAt 0 hγ
  have hleft : HasDerivWithinAt (annulusHarmonicV ∘ γ) 0 (Icc (-1 : ℝ) 0) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc (-1 : ℝ) 0) 0 :=
      hasDerivWithinAt_const 0 (Icc (-1 : ℝ) 0) 0
    refine h0.congr (fun t ht ↦ ?_) ?_
    · simp only [Function.comp_def, γ]
      apply annulusHarmonicV_of_norm_le_one
      rw [norm_smul, Real.norm_eq_abs, hx, mul_one, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    · simp [γ, hx, annulusHarmonicV_of_norm_le_one]
  have hright : HasDerivWithinAt (annulusHarmonicV ∘ γ) ((Real.log 2)⁻¹) (Icc (0 : ℝ) 1) 0 := by
    have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) / Real.log 2)
        ((Real.log 2)⁻¹) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 := (Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp 0 h1
      simpa [div_eq_inv_mul, mul_comm] using h2.div_const (Real.log 2)
    refine hlog_deriv.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · simp only [Function.comp_def, γ]
      have hnorm : ‖(1 + t) • x‖ = 1 + t := by
        rw [norm_smul, Real.norm_eq_abs, hx, mul_one, abs_of_nonneg (by linarith [ht.1])]
      by_cases ht0 : t = 0
      · subst ht0
        simp [hx, annulusHarmonicV_of_norm_le_one]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        rw [annulusHarmonicV_of_norm_between (by linarith) (by linarith [ht.2]), hnorm]
    · simp [γ, hx, annulusHarmonicV_of_norm_le_one]
  have hud_left : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 0) 0 :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩
  have hud_right : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_rfl, by norm_num⟩
  have heq1 : fderiv ℝ annulusHarmonicV x x = 0 :=
    hud_left.eq_deriv _ hcomp.hasDerivWithinAt hleft
  have heq2 : fderiv ℝ annulusHarmonicV x x = (Real.log 2)⁻¹ :=
    hud_right.eq_deriv _ hcomp.hasDerivWithinAt hright
  exact inv_ne_zero log_two_ne_zero (heq2.symm.trans heq1)

end AnnulusWitness

section Section4Domains

/-- Closed axis-aligned rectangle `[a, b] × [c, d]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def closedRect2 (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}

/-- Open axis-aligned rectangle `(a, b) × (c, d)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def openRect2 (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d}

/-- Defining equality for `closedRect2`. -/
lemma closedRect2_def (a b c d : ℝ) :
    closedRect2 a b c d = {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} := rfl

/-- Defining equality for `openRect2`. -/
lemma openRect2_def (a b c d : ℝ) :
    openRect2 a b c d = {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} := rfl

private lemma isOpen_openRect2 (a b c d : ℝ) : IsOpen (openRect2 a b c d) := by
  have heq : openRect2 a b c d =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Ioo a b) ∩
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Ioo c d) := rfl
  rw [heq]
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

private lemma isClosed_closedRect2 (a b c d : ℝ) : IsClosed (closedRect2 a b c d) := by
  have heq : closedRect2 a b c d =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Icc a b) ∩
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Icc c d) := rfl
  rw [heq]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

private lemma isCompact_closedRect2 (a b c d : ℝ) : IsCompact (closedRect2 a b c d) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_closedRect2 a b c d, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨max |a| |b| + max |c| |d|, fun x hx ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring
  have hx0 : |x 0| ≤ max |a| |b| :=
    abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1.1],
      le_trans hx.1.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  have hx1 : |x 1| ≤ max |c| |d| :=
    abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |d|, hx.2.1],
      le_trans hx.2.2 (le_trans (le_abs_self d) (le_max_right |c| |d|))⟩
  have hx0_sq : x 0 * x 0 ≤ (max |a| |b|) ^ 2 := by
    nlinarith [abs_nonneg (x 0), abs_mul_abs_self (x 0), abs_nonneg a]
  have hx1_sq : x 1 * x 1 ≤ (max |c| |d|) ^ 2 := by
    nlinarith [abs_nonneg (x 1), abs_mul_abs_self (x 1), abs_nonneg c]
  have hprod : 0 ≤ max |a| |b| * max |c| |d| := by positivity
  have hr_nonneg : 0 ≤ max |a| |b| + max |c| |d| := by positivity
  have hsum_sq : ‖x‖ ^ 2 ≤ (max |a| |b| + max |c| |d|) ^ 2 := by nlinarith
  nlinarith [norm_nonneg x, hr_nonneg]

private lemma openRect2_subset_closedRect2 {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    openRect2 a₁ b₁ c₁ d₁ ⊆ closedRect2 a₂ b₂ c₂ d₂ :=
  fun _ hx ↦ ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

private lemma closure_openRect2_subset_closedRect2 (a b c d : ℝ) :
    closure (openRect2 a b c d) ⊆ closedRect2 a b c d :=
  closure_minimal (openRect2_subset_closedRect2 le_rfl le_rfl le_rfl le_rfl)
    (isClosed_closedRect2 a b c d)

private lemma interior_closedRect2 (a b c d : ℝ) :
    interior (closedRect2 a b c d) = openRect2 a b c d := by
  refine Subset.antisymm ?_ (interior_maximal
    (openRect2_subset_closedRect2 le_rfl le_rfl le_rfl le_rfl) (isOpen_openRect2 a b c d))
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hsingle0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
    simp
  have hsingle1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by
    simp
  have hx0p : x + (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      closedRect2 a b c d := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hsingle0, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hx0m : x - (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      closedRect2 a b c d := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hsingle0, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hx1p : x + (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      closedRect2 a b c d := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hsingle1, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hx1m : x - (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      closedRect2 a b c d := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hsingle1, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h0p : x 0 + r / 2 ≤ b := by simpa using hx0p.1.2
  have h0m : a ≤ x 0 - r / 2 := by simpa using hx0m.1.1
  have h1p : x 1 + r / 2 ≤ d := by simpa using hx1p.2.2
  have h1m : c ≤ x 1 - r / 2 := by simpa using hx1m.2.1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma closure_openRect2 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure (openRect2 a b c d) = closedRect2 a b c d := by
  refine Subset.antisymm (closure_openRect2_subset_closedRect2 a b c d) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let mid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(a + b) / 2, (c + d) / 2]
  have hden : 0 < dist x mid + 1 := by positivity
  let t : ℝ := min (1 / 2) (ε / (2 * (dist x mid + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le (by norm_num)
  have ht_eps : t ≤ ε / (2 * (dist x mid + 1)) := min_le_right _ _
  let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • mid
  refine ⟨y, ?_, ?_⟩
  · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hy0 : y 0 = (1 - t) * x 0 + t * ((a + b) / 2) := by
      simp [y, mid]
    have hy1 : y 1 = (1 - t) * x 1 + t * ((c + d) / 2) := by
      simp [y, mid]
    have ha_mid : a < (a + b) / 2 := by linarith
    have hmid_b : (a + b) / 2 < b := by linarith
    have hc_mid : c < (c + d) / 2 := by linarith
    have hmid_d : (c + d) / 2 < d := by linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hy0]
      nlinarith [hx.1.1]
    · rw [hy0]
      nlinarith [hx.1.2]
    · rw [hy1]
      nlinarith [hx.2.1]
    · rw [hy1]
      nlinarith [hx.2.2]
  · have hsub : x - y = t • (x - mid) := by
      simp only [y]
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
    have hmul : t * dist x mid ≤ (ε / (2 * (dist x mid + 1))) * dist x mid :=
      mul_le_mul_of_nonneg_right ht_eps dist_nonneg
    have hlt1 : dist x mid / (dist x mid + 1) < 1 := by
      rw [div_lt_one hden]
      linarith
    have hbound : (ε / (2 * (dist x mid + 1))) * dist x mid =
        (ε / 2) * (dist x mid / (dist x mid + 1)) := by field_simp
    nlinarith

private lemma closedRect2_subset_closedRect2 {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    closedRect2 a₁ b₁ c₁ d₁ ⊆ closedRect2 a₂ b₂ c₂ d₂ :=
  fun _ hx ↦ ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

private lemma frontier_closedRect2_subset (a b c d : ℝ) :
    frontier (closedRect2 a b c d) ⊆ {x | x 0 = a ∨ x 0 = b ∨ x 1 = c ∨ x 1 = d} := by
  intro x hx
  rw [(isClosed_closedRect2 a b c d).frontier_eq] at hx
  rcases hx with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hxnot⟩
  by_contra hne
  simp only [mem_ofPred_eq, not_or] at hne
  have hxopen : x ∈ openRect2 a b c d :=
    ⟨⟨lt_of_le_of_ne ha (Ne.symm hne.1), lt_of_le_of_ne hb hne.2.1⟩,
     ⟨lt_of_le_of_ne hc (Ne.symm hne.2.2.1), lt_of_le_of_ne hd hne.2.2.2⟩⟩
  have hsub : openRect2 a b c d ⊆ interior (closedRect2 a b c d) :=
    interior_maximal (openRect2_subset_closedRect2 le_rfl le_rfl le_rfl le_rfl)
      (isOpen_openRect2 a b c d)
  exact hxnot (hsub hxopen)

/-- Closed rectangle `[-0.1, 0.1]^2` printed as $\mathcal{S}_{\mathrm{goal}}$ for Problem I
(`root.tex` line 390). -/
@[expose] def problem1Goal : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-0.1) 0.1 (-0.1) 0.1

/-- Defining equality for `problem1Goal`. -/
lemma problem1Goal_def :
    problem1Goal = closedRect2 (-0.1) 0.1 (-0.1) 0.1 := rfl

/-- Open interior $(-0.1, 0.1)^2$ of `problem1Goal` satisfying Section 2's `IsOpen SGoal`
standing assumption (`root.tex` lines 126, 390). -/
@[expose] def problem1GoalOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  openRect2 (-0.1) 0.1 (-0.1) 0.1

/-- Defining equality for `problem1GoalOpen`. -/
lemma problem1GoalOpen_def :
    problem1GoalOpen = openRect2 (-0.1) 0.1 (-0.1) 0.1 := rfl

/-- Admissible state domain $S = [-1, 1]^2$ for Problem I (`root.tex` line 389). -/
@[expose] def problem1State : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-1) 1 (-1) 1

/-- Defining equality for `problem1State`. -/
lemma problem1State_def :
    problem1State = closedRect2 (-1) 1 (-1) 1 := rfl

/-- `problem1GoalOpen` is the topological interior of the printed closed goal rectangle
`problem1Goal`. -/
lemma interior_problem1Goal : interior problem1Goal = problem1GoalOpen :=
  interior_closedRect2 (-0.1) 0.1 (-0.1) 0.1

/-- The closure of `problem1GoalOpen` equals the printed closed goal rectangle `problem1Goal`. -/
lemma closure_problem1GoalOpen : closure problem1GoalOpen = problem1Goal :=
  closure_openRect2 (by norm_num) (by norm_num)

/-- First interior obstacle $C_1 = [-0.5, -0.3]^2$ for Problem I (`root.tex` line 396). -/
@[expose] def problem1Obstacle1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect2 (-0.5) (-0.3) (-0.5) (-0.3)

/-- Defining equality for `problem1Obstacle1`. -/
lemma problem1Obstacle1_def :
    problem1Obstacle1 = closedRect2 (-0.5) (-0.3) (-0.5) (-0.3) := rfl

/-- Second interior obstacle $C_2 = [-0.5, -0.3] \times [0.3, 0.5]$ for Problem I
(`root.tex` line 397). -/
@[expose] def problem1Obstacle2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect2 (-0.5) (-0.3) 0.3 0.5

/-- Defining equality for `problem1Obstacle2`. -/
lemma problem1Obstacle2_def :
    problem1Obstacle2 = closedRect2 (-0.5) (-0.3) 0.3 0.5 := rfl

/-- Third interior obstacle $C_3 = [0.3, 0.5] \times [-0.5, -0.3]$ for Problem I
(`root.tex` line 398). -/
@[expose] def problem1Obstacle3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect2 0.3 0.5 (-0.5) (-0.3)

/-- Defining equality for `problem1Obstacle3`. -/
lemma problem1Obstacle3_def :
    problem1Obstacle3 = closedRect2 0.3 0.5 (-0.5) (-0.3) := rfl

/-- Fourth interior obstacle $C_4 = [0.3, 0.5]^2$ for Problem I (`root.tex` line 399). -/
@[expose] def problem1Obstacle4 : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 0.3 0.5 0.3 0.5

/-- Defining equality for `problem1Obstacle4`. -/
lemma problem1Obstacle4_def :
    problem1Obstacle4 = closedRect2 0.3 0.5 0.3 0.5 := rfl

/-- Unsafe region $\partial S \cup C_1 \cup C_2 \cup C_3 \cup C_4$ for Problem I
(`root.tex` line 391). -/
@[expose] def problem1Unsafe : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier problem1State ∪ problem1Obstacle1 ∪ problem1Obstacle2 ∪
    problem1Obstacle3 ∪ problem1Obstacle4

/-- Defining equality for `problem1Unsafe`. -/
lemma problem1Unsafe_def :
    problem1Unsafe = frontier problem1State ∪ problem1Obstacle1 ∪ problem1Obstacle2 ∪
      problem1Obstacle3 ∪ problem1Obstacle4 := rfl

/-- Problem I with open goal interior `problem1GoalOpen` defines a valid reach-avoid partition
(`root.tex` lines 126, 388--400). -/
theorem isReachAvoidPartition_problem1 :
    IsReachAvoidPartition problem1State problem1GoalOpen problem1Unsafe where
  isCompact_state := isCompact_closedRect2 (-1) 1 (-1) 1
  goal_subset :=
    openRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  isOpen_goal := isOpen_openRect2 (-0.1) 0.1 (-0.1) 0.1
  unsafe_subset := by
    refine union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_
    · exact (isClosed_closedRect2 (-1) 1 (-1) 1).frontier_subset
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  isCompact_unsafe := by
    have hfr : IsCompact (frontier problem1State) :=
      (isCompact_closedRect2 (-1) 1 (-1) 1).of_isClosed_subset isClosed_frontier
        (isClosed_closedRect2 (-1) 1 (-1) 1).frontier_subset
    exact (((hfr.union (isCompact_closedRect2 (-0.5) (-0.3) (-0.5) (-0.3))).union
      (isCompact_closedRect2 (-0.5) (-0.3) 0.3 0.5)).union
      (isCompact_closedRect2 0.3 0.5 (-0.5) (-0.3))).union
      (isCompact_closedRect2 0.3 0.5 0.3 0.5)

/-- The boundary of `problem1State` is contained in `problem1Unsafe`. -/
theorem frontier_problem1State_subset : frontier problem1State ⊆ problem1Unsafe :=
  fun _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx)))

/-- In Problem I, `closure problem1GoalOpen` (= `problem1Goal`) is disjoint from
`frontier problem1State ∪ problem1Unsafe`. -/
theorem disjoint_closure_problem1Goal :
    Disjoint (closure problem1GoalOpen) (frontier problem1State ∪ problem1Unsafe) := by
  refine Set.disjoint_left.mpr fun x hxG hxFU ↦ ?_
  have hxbox := closure_openRect2_subset_closedRect2 (-0.1) 0.1 (-0.1) 0.1 hxG
  rcases hxbox with ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
  have hxU : x ∈ problem1Unsafe := by
    rcases hxFU with hxF | hxU
    · exact frontier_problem1State_subset hxF
    · exact hxU
  rcases hxU with (((hxF | hx1) | hx2) | hx3) | hx4
  · have hbd := frontier_closedRect2_subset (-1) 1 (-1) 1 hxF
    rcases hbd with h | h | h | h <;> linarith
  · linarith [hx1.1.2]
  · linarith [hx2.1.2]
  · linarith [hx3.1.1]
  · linarith [hx4.1.1]

/-- Admissible state domain $S = [-1, 1]^2$ for Problem II (`root.tex` line 478). -/
@[expose] def problem2State : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-1) 1 (-1) 1

/-- Defining equality for `problem2State`. -/
lemma problem2State_def :
    problem2State = closedRect2 (-1) 1 (-1) 1 := rfl

/-- Closed rectangle `[-0.1, 0.1]^2` printed as $\mathcal{S}_{\mathrm{goal}}$ for Problem II
(`root.tex` line 479). -/
@[expose] def problem2Goal : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-0.1) 0.1 (-0.1) 0.1

/-- Defining equality for `problem2Goal`. -/
lemma problem2Goal_def :
    problem2Goal = closedRect2 (-0.1) 0.1 (-0.1) 0.1 := rfl

/-- Open interior $(-0.1, 0.1)^2$ of `problem2Goal` satisfying Section 2's `IsOpen SGoal`
standing assumption (`root.tex` lines 126, 479). -/
@[expose] def problem2GoalOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  openRect2 (-0.1) 0.1 (-0.1) 0.1

/-- Defining equality for `problem2GoalOpen`. -/
lemma problem2GoalOpen_def :
    problem2GoalOpen = openRect2 (-0.1) 0.1 (-0.1) 0.1 := rfl

/-- `problem2GoalOpen` is the topological interior of the printed closed goal rectangle
`problem2Goal`. -/
lemma interior_problem2Goal : interior problem2Goal = problem2GoalOpen :=
  interior_closedRect2 (-0.1) 0.1 (-0.1) 0.1

/-- The closure of `problem2GoalOpen` equals the printed closed goal rectangle `problem2Goal`. -/
lemma closure_problem2GoalOpen : closure problem2GoalOpen = problem2Goal :=
  closure_openRect2 (by norm_num) (by norm_num)

/-- First interior obstacle $C_5 = [-0.5, -0.3] \times [-0.5, 0.5]$ for Problem II
(`root.tex` line 485). -/
@[expose] def problem2Obstacle1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect2 (-0.5) (-0.3) (-0.5) 0.5

/-- Defining equality for `problem2Obstacle1`. -/
lemma problem2Obstacle1_def :
    problem2Obstacle1 = closedRect2 (-0.5) (-0.3) (-0.5) 0.5 := rfl

/-- Second interior obstacle $C_6 = [0.3, 0.5] \times [-0.5, 0.5]$ for Problem II
(`root.tex` line 486). -/
@[expose] def problem2Obstacle2 : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 0.3 0.5 (-0.5) 0.5

/-- Defining equality for `problem2Obstacle2`. -/
lemma problem2Obstacle2_def :
    problem2Obstacle2 = closedRect2 0.3 0.5 (-0.5) 0.5 := rfl

/-- Unsafe region $\partial S \cup C_5 \cup C_6$ for Problem II (`root.tex` line 480). -/
@[expose] def problem2Unsafe : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier problem2State ∪ problem2Obstacle1 ∪ problem2Obstacle2

/-- Defining equality for `problem2Unsafe`. -/
lemma problem2Unsafe_def :
    problem2Unsafe = frontier problem2State ∪ problem2Obstacle1 ∪ problem2Obstacle2 := rfl

/-- Problem II with open goal interior `problem2GoalOpen` defines a valid reach-avoid partition
(`root.tex` lines 126, 477--487). -/
theorem isReachAvoidPartition_problem2 :
    IsReachAvoidPartition problem2State problem2GoalOpen problem2Unsafe where
  isCompact_state := isCompact_closedRect2 (-1) 1 (-1) 1
  goal_subset :=
    openRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  isOpen_goal := isOpen_openRect2 (-0.1) 0.1 (-0.1) 0.1
  unsafe_subset := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact (isClosed_closedRect2 (-1) 1 (-1) 1).frontier_subset
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  isCompact_unsafe := by
    have hfr : IsCompact (frontier problem2State) :=
      (isCompact_closedRect2 (-1) 1 (-1) 1).of_isClosed_subset isClosed_frontier
        (isClosed_closedRect2 (-1) 1 (-1) 1).frontier_subset
    exact (hfr.union (isCompact_closedRect2 (-0.5) (-0.3) (-0.5) 0.5)).union
      (isCompact_closedRect2 0.3 0.5 (-0.5) 0.5)

/-- The boundary of `problem2State` is contained in `problem2Unsafe`. -/
theorem frontier_problem2State_subset : frontier problem2State ⊆ problem2Unsafe :=
  fun _ hx ↦ Or.inl (Or.inl hx)

/-- In Problem II, `closure problem2GoalOpen` (= `problem2Goal`) is disjoint from
`frontier problem2State ∪ problem2Unsafe`. -/
theorem disjoint_closure_problem2Goal :
    Disjoint (closure problem2GoalOpen) (frontier problem2State ∪ problem2Unsafe) := by
  refine Set.disjoint_left.mpr fun x hxG hxFU ↦ ?_
  have hxbox := closure_openRect2_subset_closedRect2 (-0.1) 0.1 (-0.1) 0.1 hxG
  rcases hxbox with ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
  have hxU : x ∈ problem2Unsafe := by
    rcases hxFU with hxF | hxU
    · exact frontier_problem2State_subset hxF
    · exact hxU
  rcases hxU with (hxF | hx1) | hx2
  · have hbd := frontier_closedRect2_subset (-1) 1 (-1) 1 hxF
    rcases hbd with h | h | h | h <;> linarith
  · linarith [hx1.1.2]
  · linarith [hx2.1.1]

/-- Admissible spatial state domain $S = [-1, 2] \times [0, 2]$ for the 2D Quadrotor
(`root.tex` line 536). -/
@[expose] def quad2dState : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-1) 2 0 2

/-- Defining equality for `quad2dState`. -/
lemma quad2dState_def :
    quad2dState = closedRect2 (-1) 2 0 2 := rfl

/-- Closed rectangle `[-1, 0.5] × [0.25, 0.75]` printed as $\mathcal{S}_{\mathrm{goal}}$ for the
2D Quadrotor (`root.tex` line 537). -/
@[expose] def quad2dGoal : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-1) 0.5 0.25 0.75

/-- Defining equality for `quad2dGoal`. -/
lemma quad2dGoal_def :
    quad2dGoal = closedRect2 (-1) 0.5 0.25 0.75 := rfl

/-- Open interior $(-1, 0.5) \times (0.25, 0.75)$ of `quad2dGoal` satisfying Section 2's
`IsOpen SGoal` standing assumption (`root.tex` lines 126, 537). -/
@[expose] def quad2dGoalOpen : Set (EuclideanSpace ℝ (Fin 2)) := openRect2 (-1) 0.5 0.25 0.75

/-- Defining equality for `quad2dGoalOpen`. -/
lemma quad2dGoalOpen_def :
    quad2dGoalOpen = openRect2 (-1) 0.5 0.25 0.75 := rfl

/-- `quad2dGoalOpen` is the topological interior of the printed closed goal rectangle
`quad2dGoal`. -/
lemma interior_quad2dGoal : interior quad2dGoal = quad2dGoalOpen :=
  interior_closedRect2 (-1) 0.5 0.25 0.75

/-- The closure of `quad2dGoalOpen` equals the printed closed goal rectangle `quad2dGoal`. -/
lemma closure_quad2dGoalOpen : closure quad2dGoalOpen = quad2dGoal :=
  closure_openRect2 (by norm_num) (by norm_num)

/-- First obstacle $C_7 = [-1, 0] \times [1.25, 2]$ for the 2D Quadrotor
(`root.tex` line 542). -/
@[expose] def quad2dObstacle1 : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-1) 0 1.25 2

/-- Defining equality for `quad2dObstacle1`. -/
lemma quad2dObstacle1_def :
    quad2dObstacle1 = closedRect2 (-1) 0 1.25 2 := rfl

/-- Second obstacle $C_8 = [-1, 2] \times [0, 0.25]$ for the 2D Quadrotor (`root.tex` line 543). -/
@[expose] def quad2dObstacle2 : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 (-1) 2 0 0.25

/-- Defining equality for `quad2dObstacle2`. -/
lemma quad2dObstacle2_def :
    quad2dObstacle2 = closedRect2 (-1) 2 0 0.25 := rfl

/-- Third obstacle $C_9 = [0.5, 1] \times [0, 1]$ for the 2D Quadrotor (`root.tex` line 544). -/
@[expose] def quad2dObstacle3 : Set (EuclideanSpace ℝ (Fin 2)) := closedRect2 0.5 1 0 1

/-- Defining equality for `quad2dObstacle3`. -/
lemma quad2dObstacle3_def :
    quad2dObstacle3 = closedRect2 0.5 1 0 1 := rfl

/-- Unsafe region $\partial S \cup C_7 \cup C_8 \cup C_9$ for the 2D Quadrotor
(`root.tex` line 538). -/
@[expose] def quad2dUnsafe : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier quad2dState ∪ quad2dObstacle1 ∪ quad2dObstacle2 ∪ quad2dObstacle3

/-- Defining equality for `quad2dUnsafe`. -/
lemma quad2dUnsafe_def :
    quad2dUnsafe = frontier quad2dState ∪ quad2dObstacle1 ∪ quad2dObstacle2 ∪ quad2dObstacle3 := rfl

/-- The 2D Quadrotor environment with open goal interior `quad2dGoalOpen` defines a valid
reach-avoid partition (`root.tex` lines 126, 535--545). -/
theorem isReachAvoidPartition_quad2d :
    IsReachAvoidPartition quad2dState quad2dGoalOpen quad2dUnsafe where
  isCompact_state := isCompact_closedRect2 (-1) 2 0 2
  goal_subset :=
    openRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  isOpen_goal := isOpen_openRect2 (-1) 0.5 0.25 0.75
  unsafe_subset := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact (isClosed_closedRect2 (-1) 2 0 2).frontier_subset
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact closedRect2_subset_closedRect2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  isCompact_unsafe := by
    have hfr : IsCompact (frontier quad2dState) :=
      (isCompact_closedRect2 (-1) 2 0 2).of_isClosed_subset isClosed_frontier
        (isClosed_closedRect2 (-1) 2 0 2).frontier_subset
    exact ((hfr.union (isCompact_closedRect2 (-1) 0 1.25 2)).union
      (isCompact_closedRect2 (-1) 2 0 0.25)).union
      (isCompact_closedRect2 0.5 1 0 1)

/-- The boundary of `quad2dState` is contained in `quad2dUnsafe`. -/
theorem frontier_quad2dState_subset : frontier quad2dState ⊆ quad2dUnsafe :=
  fun _ hx ↦ Or.inl (Or.inl (Or.inl hx))

end Section4Domains

section AppendixISystems

private lemma neg_sign_mul_self (r : ℝ) : -Real.sign r * r = -|r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]
    ring
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos hr, abs_of_pos hr]
    ring

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

private lemma neg_abs_le_mul_of_abs_le_one {u a : ℝ} (hu : |u| ≤ 1) : -|a| ≤ u * a := by
  have habs : |u * a| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg a) hu
  linarith [neg_abs_le (u * a)]

private lemma inner_fin3_eq (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪WithLp.toLp 2 ![a₀, a₁, a₂], WithLp.toLp 2 ![b₀, b₁, b₂]⟫_ℝ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma inner_fin4_eq (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    ⟪WithLp.toLp 2 ![a₀, a₁, a₂, a₃], WithLp.toLp 2 ![b₀, b₁, b₂, b₃]⟫_ℝ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [RCLike.inner_apply, mul_comm]

/-- Roomba unicycle dynamics $\dot{x} = v\cos\theta$, $\dot{y} = v\sin\theta$,
$\dot{\theta} = \omega$ (`root.tex` line 617) on state $(x, y, \theta) \in \mathbb{R}^3$ and
control $(v, \omega) \in \mathbb{R}^2$. -/
@[expose] noncomputable def roombaDynamics (s : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u.1 * Real.cos (s 2), u.1 * Real.sin (s 2), u.2]

/-- Defining equality for `roombaDynamics`. -/
lemma roombaDynamics_def (s : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    roombaDynamics s u =
      WithLp.toLp 2 ![u.1 * Real.cos (s 2), u.1 * Real.sin (s 2), u.2] := rfl

/-- Admissible control box $[-1, 1] \times [-1, 1]$ for the Roomba (`root.tex` line 619). -/
@[expose] def roombaControlSet : Set (ℝ × ℝ) :=
  Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- Defining equality for `roombaControlSet`. -/
lemma roombaControlSet_def :
    roombaControlSet = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := rfl

/-- Optimal Roomba control policy (`root.tex` lines 627--628):
$v = -\mathrm{sign}(V_x\cos\theta + V_y\sin\theta)$ and
$\omega = \mathrm{sign}(-V_x\cos\theta + V_y\sin\theta)$. -/
@[expose] noncomputable def roombaOptControl (Vx Vy θ : ℝ) : ℝ × ℝ :=
  (-Real.sign (Vx * Real.cos θ + Vy * Real.sin θ),
   Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ))

/-- Defining equality for `roombaOptControl`. -/
lemma roombaOptControl_def (Vx Vy θ : ℝ) :
    roombaOptControl Vx Vy θ =
      (-Real.sign (Vx * Real.cos θ + Vy * Real.sin θ),
       Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ)) := rfl

/-- `roombaOptControl` belongs to `roombaControlSet` for all `(Vx, Vy, θ)`. -/
theorem roombaOptControl_mem (Vx Vy θ : ℝ) :
    roombaOptControl Vx Vy θ ∈ roombaControlSet := by
  simp only [roombaOptControl_def, roombaControlSet_def, mem_prod, mem_Icc]
  exact ⟨abs_le.mp (by simpa [abs_neg] using abs_sign_le_one _),
    abs_le.mp (abs_sign_le_one _)⟩

/-- Under `roombaOptControl`, the directional derivative $\langle (V_x, V_y, 0), f(s, u) \rangle$
equals $-|V_x \cos\theta + V_y \sin\theta|$. -/
theorem roomba_inner_eq_neg_abs (s : EuclideanSpace ℝ (Fin 3)) (Vx Vy : ℝ) :
    ⟪WithLp.toLp 2 ![Vx, Vy, 0], roombaDynamics s (roombaOptControl Vx Vy (s 2))⟫_ℝ =
      -|Vx * Real.cos (s 2) + Vy * Real.sin (s 2)| := by
  rw [roombaDynamics_def, roombaOptControl_def, inner_fin3_eq]
  have hlin :
      Vx * (-Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) * Real.cos (s 2)) +
      Vy * (-Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) * Real.sin (s 2)) +
      0 * Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) =
      -Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) *
        (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) := by ring
  rw [hlin, neg_sign_mul_self]

/-- `roombaOptControl` minimizes $\langle (V_x, V_y, 0), f(s, u) \rangle$ over all
`u ∈ roombaControlSet` (`root.tex` line 623). -/
theorem roomba_isMinOn_inner (s : EuclideanSpace ℝ (Fin 3)) (Vx Vy : ℝ) :
    IsMinOn (fun u ↦ ⟪WithLp.toLp 2 ![Vx, Vy, 0], roombaDynamics s u⟫_ℝ)
      roombaControlSet (roombaOptControl Vx Vy (s 2)) := by
  intro u hu
  rw [mem_ofPred_eq]
  dsimp only
  rw [roomba_inner_eq_neg_abs, roombaDynamics_def, inner_fin3_eq]
  have hlin :
      Vx * (u.1 * Real.cos (s 2)) + Vy * (u.1 * Real.sin (s 2)) + 0 * u.2 =
      u.1 * (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) := by ring
  rw [hlin]
  exact neg_abs_le_mul_of_abs_le_one (abs_le.mpr hu.1)

/-- Wheel radius $r = 0.1$ for the differential-drive robot (`root.tex` line 640). -/
@[expose] def diffDriveWheelRadius : ℝ := 0.1

/-- Defining equality for `diffDriveWheelRadius`. -/
lemma diffDriveWheelRadius_def : diffDriveWheelRadius = 0.1 := rfl

/-- Half-track width $d = 0.1$ for the differential-drive robot (`root.tex` line 640). -/
@[expose] def diffDriveHalfTrack : ℝ := 0.1

/-- Defining equality for `diffDriveHalfTrack`. -/
lemma diffDriveHalfTrack_def : diffDriveHalfTrack = 0.1 := rfl

/-- Differential-drive robot dynamics with wheel radius `r` and half-track `d`
(`root.tex` lines 636--638):
$\dot{x} = (u_L + u_R)\frac{r}{2}\cos\theta$, $\dot{y} = (u_L + u_R)\frac{r}{2}\sin\theta$,
$\dot{\theta} = (u_R - u_L)\frac{r}{2d}$. -/
@[expose]
noncomputable def diffDriveDynamicsWith (r d : ℝ) (s : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(u.1 + u.2) * (r / 2) * Real.cos (s 2),
      (u.1 + u.2) * (r / 2) * Real.sin (s 2),
      (u.2 - u.1) * (r / (2 * d))]

/-- Differential-drive robot dynamics with benchmark parameters $r = 0.1, d = 0.1$
(`root.tex` line 640). -/
@[expose] noncomputable def diffDriveDynamics (s : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  diffDriveDynamicsWith diffDriveWheelRadius diffDriveHalfTrack s u

/-- Defining equality for `diffDriveDynamics`. -/
lemma diffDriveDynamics_def (s : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    diffDriveDynamics s u =
      diffDriveDynamicsWith diffDriveWheelRadius diffDriveHalfTrack s u := rfl

/-- Defining equality for `diffDriveDynamicsWith`. -/
lemma diffDriveDynamicsWith_def (r d : ℝ) (s : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    diffDriveDynamicsWith r d s u =
      WithLp.toLp 2
        ![(u.1 + u.2) * (r / 2) * Real.cos (s 2),
          (u.1 + u.2) * (r / 2) * Real.sin (s 2),
          (u.2 - u.1) * (r / (2 * d))] := rfl

/-- Admissible control set $\{(u_L, u_R) : |u_L| + |u_R| \le 1\}$ for the differential-drive robot
(`root.tex` line 640). -/
@[expose] def diffDriveControlSet : Set (ℝ × ℝ) :=
  {u | |u.1| + |u.2| ≤ 1}

/-- Defining equality for `diffDriveControlSet`. -/
lemma diffDriveControlSet_def :
    diffDriveControlSet = {u | |u.1| + |u.2| ≤ 1} := rfl

/-- Optimal differential-drive control policy $(u_L, u_R)$ (`root.tex` lines 648--649). -/
@[expose] noncomputable def diffDriveOptControl (Vx Vy θ : ℝ) : ℝ × ℝ :=
  let s₁ := Real.sign (Vx * Real.cos θ + Vy * Real.sin θ)
  let s₂ := Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ)
  ((-s₂ - s₁) / 2, (s₂ - s₁) / 2)

/-- Defining equality for `diffDriveOptControl`. -/
lemma diffDriveOptControl_def (Vx Vy θ : ℝ) :
    diffDriveOptControl Vx Vy θ =
      ((-Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ) -
          Real.sign (Vx * Real.cos θ + Vy * Real.sin θ)) / 2,
       (Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ) -
          Real.sign (Vx * Real.cos θ + Vy * Real.sin θ)) / 2) := rfl

/-- `diffDriveOptControl` satisfies the $\ell_1$ constraint $|u_L| + |u_R| \le 1$ (and hence also
$u_L, u_R \in [-1, 1]$). -/
theorem diffDriveOptControl_mem (Vx Vy θ : ℝ) :
    diffDriveOptControl Vx Vy θ ∈ diffDriveControlSet := by
  rw [diffDriveOptControl_def, diffDriveControlSet_def, mem_ofPred_eq]
  rcases Real.sign_apply_eq (Vx * Real.cos θ + Vy * Real.sin θ) with h₁ | h₁ | h₁ <;>
    rcases Real.sign_apply_eq (-Vx * Real.cos θ + Vy * Real.sin θ) with h₂ | h₂ | h₂ <;>
    rw [h₁, h₂] <;> norm_num

/-- Under `diffDriveOptControl`, the directional derivative equals
$-(r / 2) |V_x \cos\theta + V_y \sin\theta|$. -/
theorem diffDrive_inner_eq_neg_abs (r d : ℝ) (s : EuclideanSpace ℝ (Fin 3)) (Vx Vy : ℝ) :
    ⟪WithLp.toLp 2 ![Vx, Vy, 0], diffDriveDynamicsWith r d s (diffDriveOptControl Vx Vy (s 2))⟫_ℝ =
      -(r / 2) * |Vx * Real.cos (s 2) + Vy * Real.sin (s 2)| := by
  rw [diffDriveDynamicsWith_def, diffDriveOptControl_def, inner_fin3_eq]
  have hsum :
      (-Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2 +
      (Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2 =
      -Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) := by ring
  have hlin :
      Vx * (((-Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2 +
        (Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2) *
        (r / 2) * Real.cos (s 2)) +
      Vy * (((-Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2 +
        (Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2) *
        (r / 2) * Real.sin (s 2)) +
      0 * (((Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2 -
        (-Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2) *
        (r / (2 * d))) =
      (r / 2) * (((-Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2 +
        (Real.sign (-Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) -
        Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) / 2) *
        (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) := by ring
  rw [hlin, hsum, neg_sign_mul_self]
  ring

/-- For `0 ≤ r`, `diffDriveOptControl` minimizes $\langle (V_x, V_y, 0), f(s, u) \rangle$ over all
`u ∈ diffDriveControlSet` (`root.tex` line 644). -/
theorem diffDrive_isMinOn_inner {r : ℝ} (hr : 0 ≤ r) (d : ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) (Vx Vy : ℝ) :
    IsMinOn (fun u ↦ ⟪WithLp.toLp 2 ![Vx, Vy, 0], diffDriveDynamicsWith r d s u⟫_ℝ)
      diffDriveControlSet (diffDriveOptControl Vx Vy (s 2)) := by
  intro u hu
  rw [mem_ofPred_eq]
  dsimp only
  rw [diffDrive_inner_eq_neg_abs, diffDriveDynamicsWith_def, inner_fin3_eq]
  have habs : |u.1 + u.2| ≤ 1 := le_trans (abs_add_le u.1 u.2) hu
  have hbase := neg_abs_le_mul_of_abs_le_one (a := Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) habs
  have hmul : (r / 2) * (-|Vx * Real.cos (s 2) + Vy * Real.sin (s 2)|) ≤
      (r / 2) * ((u.1 + u.2) * (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) :=
    mul_le_mul_of_nonneg_left hbase (by linarith)
  have hlin :
      Vx * ((u.1 + u.2) * (r / 2) * Real.cos (s 2)) +
      Vy * ((u.1 + u.2) * (r / 2) * Real.sin (s 2)) +
      0 * ((u.2 - u.1) * (r / (2 * d))) =
      (r / 2) * ((u.1 + u.2) * (Vx * Real.cos (s 2) + Vy * Real.sin (s 2))) := by ring
  rw [hlin]
  linarith

/-- Wheelbase constant $l = 0.1$ for the car-like robot (`root.tex` line 661). -/
@[expose] def carRobotWheelbase : ℝ := 0.1

/-- Defining equality for `carRobotWheelbase`. -/
lemma carRobotWheelbase_def : carRobotWheelbase = 0.1 := rfl

/-- Car-like robot dynamics with wheelbase `l` (`root.tex` lines 656--659):
$\dot{x} = v\cos\theta$, $\dot{y} = v\sin\theta$, $\dot{\theta} = v\tan(\psi)/l$, $\dot{\psi} = w$
on state $(x, y, \theta, \psi) \in \mathbb{R}^4$. -/
@[expose]
noncomputable def carRobotDynamicsWith (l : ℝ) (s : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![u.1 * Real.cos (s 2), u.1 * Real.sin (s 2), u.1 * Real.tan (s 3) / l, u.2]

/-- Car-like robot dynamics with benchmark wheelbase $l = 0.1$ (`root.tex` line 661). -/
@[expose] noncomputable def carRobotDynamics (s : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  carRobotDynamicsWith carRobotWheelbase s u

/-- Defining equality for `carRobotDynamics`. -/
lemma carRobotDynamics_def (s : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    carRobotDynamics s u = carRobotDynamicsWith carRobotWheelbase s u := rfl

/-- Defining equality for `carRobotDynamicsWith`. -/
lemma carRobotDynamicsWith_def (l : ℝ) (s : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    carRobotDynamicsWith l s u =
      WithLp.toLp 2
        ![u.1 * Real.cos (s 2), u.1 * Real.sin (s 2), u.1 * Real.tan (s 3) / l, u.2] := rfl

/-- Admissible control set $\{(v, w) : |v| \le |w| \le 1\}$ for the car-like robot
(`root.tex` line 661). -/
@[expose] def carRobotControlSet : Set (ℝ × ℝ) :=
  {u | |u.1| ≤ |u.2| ∧ |u.2| ≤ 1}

/-- Defining equality for `carRobotControlSet`. -/
lemma carRobotControlSet_def :
    carRobotControlSet = {u | |u.1| ≤ |u.2| ∧ |u.2| ≤ 1} := rfl

/-- Admissible optimal control policy $(v, w) = (-\mathrm{sign}(V_x\cos\theta + V_y\sin\theta), 1)$
achieving the infimum in `root.tex` line 665 while preserving $|v| \le |w| \le 1$. -/
@[expose] noncomputable def carRobotOptControl (Vx Vy θ : ℝ) : ℝ × ℝ :=
  (-Real.sign (Vx * Real.cos θ + Vy * Real.sin θ), 1)

/-- Defining equality for `carRobotOptControl`. -/
lemma carRobotOptControl_def (Vx Vy θ : ℝ) :
    carRobotOptControl Vx Vy θ =
      (-Real.sign (Vx * Real.cos θ + Vy * Real.sin θ), 1) := rfl

/-- `carRobotOptControl` belongs to `carRobotControlSet` for all `(Vx, Vy, θ)`. -/
theorem carRobotOptControl_mem (Vx Vy θ : ℝ) :
    carRobotOptControl Vx Vy θ ∈ carRobotControlSet := by
  rw [carRobotOptControl_def, carRobotControlSet_def, mem_ofPred_eq]
  refine ⟨?_, by norm_num⟩
  rw [abs_neg, abs_one]
  exact abs_sign_le_one _

/-- Under `carRobotOptControl`, the directional derivative
$\langle (V_x, V_y, 0, 0), f(s, u) \rangle$ equals $-|V_x \cos\theta + V_y \sin\theta|$. -/
theorem carRobot_inner_eq_neg_abs (l : ℝ) (s : EuclideanSpace ℝ (Fin 4)) (Vx Vy : ℝ) :
    ⟪WithLp.toLp 2 ![Vx, Vy, 0, 0],
        carRobotDynamicsWith l s (carRobotOptControl Vx Vy (s 2))⟫_ℝ =
      -|Vx * Real.cos (s 2) + Vy * Real.sin (s 2)| := by
  rw [carRobotDynamicsWith_def, carRobotOptControl_def, inner_fin4_eq]
  have hlin :
      Vx * (-Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) * Real.cos (s 2)) +
      Vy * (-Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) * Real.sin (s 2)) +
      0 * (-Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) * Real.tan (s 3) / l) +
      0 * 1 =
      -Real.sign (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) *
        (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) := by ring
  rw [hlin, neg_sign_mul_self]

/-- `carRobotOptControl` minimizes $\langle (V_x, V_y, 0, 0), f(s, u) \rangle$ over all
`u ∈ carRobotControlSet` (`root.tex` line 665). -/
theorem carRobot_isMinOn_inner (l : ℝ) (s : EuclideanSpace ℝ (Fin 4)) (Vx Vy : ℝ) :
    IsMinOn (fun u ↦ ⟪WithLp.toLp 2 ![Vx, Vy, 0, 0], carRobotDynamicsWith l s u⟫_ℝ)
      carRobotControlSet (carRobotOptControl Vx Vy (s 2)) := by
  intro u hu
  rw [mem_ofPred_eq]
  dsimp only
  rw [carRobot_inner_eq_neg_abs, carRobotDynamicsWith_def, inner_fin4_eq]
  have hv : |u.1| ≤ 1 := le_trans hu.1 hu.2
  have hlin :
      Vx * (u.1 * Real.cos (s 2)) + Vy * (u.1 * Real.sin (s 2)) +
      0 * (u.1 * Real.tan (s 3) / l) + 0 * u.2 =
      u.1 * (Vx * Real.cos (s 2) + Vy * Real.sin (s 2)) := by ring
  rw [hlin]
  exact neg_abs_le_mul_of_abs_le_one hv

/-- Physical constants $(m, I_{xx}, g, d)$ for the 2D Quadrotor (`root.tex` line 682). -/
structure Quad2dConstants where
  /-- Quadrotor mass $m > 0$. -/
  mass : ℝ
  /-- Roll moment of inertia $I_{xx} > 0$. -/
  inertia : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  gravity : ℝ
  /-- Rotor arm length $d > 0$. -/
  armLength : ℝ
  /-- Positivity of mass. -/
  mass_pos : 0 < mass
  /-- Positivity of moment of inertia. -/
  inertia_pos : 0 < inertia
  /-- Positivity of gravitational acceleration. -/
  gravity_pos : 0 < gravity
  /-- Positivity of rotor arm length. -/
  armLength_pos : 0 < armLength

/-- Benchmark physical constants $m = 0.033$, $I_{xx} = 2.31 \times 10^{-5}$, $g = 9.81$,
$d = 0.046 / \sqrt{2}$ (`root.tex` line 682). -/
@[expose] noncomputable def quad2dParams : Quad2dConstants where
  mass := 0.033
  inertia := 2.31e-5
  gravity := 9.81
  armLength := 0.046 / Real.sqrt 2
  mass_pos := by norm_num
  inertia_pos := by norm_num
  gravity_pos := by norm_num
  armLength_pos := by positivity

/-- Defining equality for `quad2dParams`. -/
lemma quad2dParams_def :
    quad2dParams =
      { mass := 0.033
        inertia := 2.31e-5
        gravity := 9.81
        armLength := 0.046 / Real.sqrt 2
        mass_pos := by norm_num
        inertia_pos := by norm_num
        gravity_pos := by norm_num
        armLength_pos := by positivity } := rfl

/-- 2D Quadrotor 6-state dynamics (`root.tex` lines 561, 678--680) on
$\mathbf{x} = (x, \dot{x}, z, \dot{z}, \theta, \dot{\theta}) \in \mathbb{R}^6$ and
$u = (F, M) \in \mathbb{R}^2$. -/
@[expose] noncomputable def quad2dDynamicsWith (p : Quad2dConstants)
    (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ × ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![s 1, -u.1 * Real.sin (s 4) / p.mass,
      s 3, u.1 * Real.cos (s 4) / p.mass - p.gravity,
      s 5, u.2 / p.inertia]

/-- 2D Quadrotor dynamics instantiated at `quad2dParams` (`root.tex` lines 678--682). -/
@[expose] noncomputable def quad2dDynamics (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 6) :=
  quad2dDynamicsWith quad2dParams s u

/-- Defining equality for `quad2dDynamics`. -/
lemma quad2dDynamics_def (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ × ℝ) :
    quad2dDynamics s u = quad2dDynamicsWith quad2dParams s u := rfl

/-- Defining equality for `quad2dDynamicsWith`. -/
lemma quad2dDynamicsWith_def (p : Quad2dConstants)
    (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ × ℝ) :
    quad2dDynamicsWith p s u =
      WithLp.toLp 2
        ![s 1, -u.1 * Real.sin (s 4) / p.mass,
          s 3, u.1 * Real.cos (s 4) / p.mass - p.gravity,
          s 5, u.2 / p.inertia] := rfl

/-- Admissible thrust/torque box $[g/2 - 4, g/2 + 4]^2$ for gravity `g` (`root.tex` line 682). -/
@[expose] noncomputable def quad2dControlSetWith (g : ℝ) : Set (ℝ × ℝ) :=
  Icc (g / 2 - 4) (g / 2 + 4) ×ˢ Icc (g / 2 - 4) (g / 2 + 4)

/-- Admissible control box $[g/2 - 4, g/2 + 4]^2$ at `quad2dParams.gravity`
(`root.tex` line 682). -/
@[expose] noncomputable def quad2dControlSet : Set (ℝ × ℝ) :=
  quad2dControlSetWith quad2dParams.gravity

/-- Defining equality for `quad2dControlSet`. -/
lemma quad2dControlSet_def :
    quad2dControlSet = quad2dControlSetWith quad2dParams.gravity := rfl

/-- Defining equality for `quad2dControlSetWith`. -/
lemma quad2dControlSetWith_def (g : ℝ) :
    quad2dControlSetWith g = Icc (g / 2 - 4) (g / 2 + 4) ×ˢ Icc (g / 2 - 4) (g / 2 + 4) := rfl

/-- Normalized spatial gradient direction
$(\tilde{V}_x, \tilde{V}_z) = (V_x / \sqrt{V_x^2 + V_z^2}, V_z / \sqrt{V_x^2 + V_z^2})$
(`root.tex` line 567). -/
@[expose] noncomputable def quad2dNormGrad (Vx Vz : ℝ) : ℝ × ℝ :=
  (Vx / Real.sqrt (Vx ^ 2 + Vz ^ 2), Vz / Real.sqrt (Vx ^ 2 + Vz ^ 2))

/-- Defining equality for `quad2dNormGrad`. -/
lemma quad2dNormGrad_def (Vx Vz : ℝ) :
    quad2dNormGrad Vx Vz =
      (Vx / Real.sqrt (Vx ^ 2 + Vz ^ 2), Vz / Real.sqrt (Vx ^ 2 + Vz ^ 2)) := rfl

/-- 2D Quadrotor PID tracking controller $(F, M)$ (`root.tex` lines 563--565) parameterized by
`p : Quad2dConstants`. -/
@[expose] noncomputable def quad2dPIDControllerWith (p : Quad2dConstants)
    (Vx Vz : ℝ) (s : EuclideanSpace ℝ (Fin 6)) : ℝ × ℝ :=
  let ng := quad2dNormGrad Vx Vz
  let phic := (1 / p.gravity) * (s 1 - ng.1)
  (p.mass * (p.gravity + ng.2 - s 3),
   p.inertia * (-15 * s 5 + 18 * (phic - s 2)))

/-- 2D Quadrotor PID tracking controller instantiated at `quad2dParams`
(`root.tex` lines 563--565). -/
@[expose] noncomputable def quad2dPIDController (Vx Vz : ℝ)
    (s : EuclideanSpace ℝ (Fin 6)) : ℝ × ℝ :=
  quad2dPIDControllerWith quad2dParams Vx Vz s

/-- Defining equality for `quad2dPIDController`. -/
lemma quad2dPIDController_def (Vx Vz : ℝ) (s : EuclideanSpace ℝ (Fin 6)) :
    quad2dPIDController Vx Vz s = quad2dPIDControllerWith quad2dParams Vx Vz s := rfl

/-- Defining equality for `quad2dPIDControllerWith`. -/
lemma quad2dPIDControllerWith_def (p : Quad2dConstants)
    (Vx Vz : ℝ) (s : EuclideanSpace ℝ (Fin 6)) :
    quad2dPIDControllerWith p Vx Vz s =
      let ng := quad2dNormGrad Vx Vz
      let phic := (1 / p.gravity) * (s 1 - ng.1)
      (p.mass * (p.gravity + ng.2 - s 3),
       p.inertia * (-15 * s 5 + 18 * (phic - s 2))) := rfl

/-- For every nonzero spatial gradient `(Vx, Vz) ≠ (0, 0)`, the normalized gradient
$(\tilde{V}_x, \tilde{V}_z)$ lies on the unit circle $\tilde{V}_x^2 + \tilde{V}_z^2 = 1$. -/
theorem quad2dNormGrad_sq_sum_eq_one {Vx Vz : ℝ} (h : (Vx, Vz) ≠ (0, 0)) :
    (quad2dNormGrad Vx Vz).1 ^ 2 + (quad2dNormGrad Vx Vz).2 ^ 2 = 1 := by
  have hpos : 0 < Vx ^ 2 + Vz ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : Vx = 0 := by nlinarith [sq_nonneg Vx, sq_nonneg Vz]
    have h2 : Vz = 0 := by nlinarith [sq_nonneg Vx, sq_nonneg Vz]
    exact h (Prod.ext h1 h2)
  rw [quad2dNormGrad_def]
  dsimp only
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le, ← add_div, div_self hpos.ne']

end AppendixISystems

end Papers.arxiv_2310_02869

end
