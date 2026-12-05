module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Von Moll, Isaac E. Weintraub,
   "Basic Engagement Zones", arXiv:2311.06165, https://arxiv.org/abs/2311.06165. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_06165/README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Optimization.Control.DirectTranscription

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Definitions and Kinematic Models for Basic Engagement Zones

Formal definitions and kinematic/geometric APIs for Alexander Von Moll and Isaac E. Weintraub,
*Basic Engagement Zones* (`arXiv:2311.06165v1`, CC0 1.0), built over planar Euclidean geometry
(`EuclideanSpace ℝ (Fin 2)`, `EuclideanGeometry.planarRot`, `EuclideanGeometry.rot90`,
`EuclideanGeometry.planarCross`) and piecewise-`C¹` admissible control processes
(`Dynamics.IsPiecewiseAdmissibleProcess`).

## Main declarations

- **Planar unit heading and angle distance**: `Papers.arxiv_2311_06165.unitVec`,
  `Papers.arxiv_2311_06165.signedAngleDiff`, `Papers.arxiv_2311_06165.angleDist`, together with
  derivative, inner-product, cross-product, and `Real.Angle` equivalence APIs.
- **General engagement zone**:
  `Papers.arxiv_2311_06165.engagementZone`, `Papers.arxiv_2311_06165.mem_engagementZone_iff`,
  `Papers.arxiv_2311_06165.engagementZone_mono_neutralization`.
- **Pursuit-evasion model**:
  `Papers.arxiv_2311_06165.simpleMotionRHS`, `Papers.arxiv_2311_06165.pursuitNeutralization`,
  `Papers.arxiv_2311_06165.pursuitReachSet`, `Papers.arxiv_2311_06165.pursuitEZ`,
  `Papers.arxiv_2311_06165.pursuitEZSet`, `Papers.arxiv_2311_06165.IsCollisionCourseTraj`,
  `Papers.arxiv_2311_06165.aspectAngle`, `Papers.arxiv_2311_06165.pursuitFastRho`,
  `Papers.arxiv_2311_06165.pursuitOldRho`, `Papers.arxiv_2311_06165.pursuitTravelDist`,
  `Papers.arxiv_2311_06165.pursuitTouchGoRho`,
  `Papers.arxiv_2311_06165.pursuitCrossoverAngle`,
  `Papers.arxiv_2311_06165.pursuitPaperCrossoverAngle`,
  `Papers.arxiv_2311_06165.pursuitSlowRho`.
- **Turret-evasion model**:
  `Papers.arxiv_2311_06165.turretDynamics`, `Papers.arxiv_2311_06165.turretReachSet`,
  `Papers.arxiv_2311_06165.turretPaperReachSet`,
  `Papers.arxiv_2311_06165.turretNeutralization`, `Papers.arxiv_2311_06165.turretEZ`,
  `Papers.arxiv_2311_06165.turretEZSet`, `Papers.arxiv_2311_06165.turretExitAngleRange`.
- **Path planning and circumnavigation**:
  `Papers.arxiv_2311_06165.IsEZFeasiblePath`, `Papers.arxiv_2311_06165.circumnavTime`,
  `Papers.arxiv_2311_06165.circumnavPaperTime`, `Papers.arxiv_2311_06165.circumnavEntryAngle`,
  `Papers.arxiv_2311_06165.circumnavExitAngle`, `Papers.arxiv_2311_06165.reachRadius`,
  `Papers.arxiv_2311_06165.worstRadius`, `Papers.arxiv_2311_06165.apolRadius`,
  `Papers.arxiv_2311_06165.ezPercentDiff`.
- **Non-trivial sanity witnesses**: `Papers.arxiv_2311_06165.witness_pursuitEZSet_mem_and_notMem`,
  `Papers.arxiv_2311_06165.witness_turretEZSet_mem`,
  `Papers.arxiv_2311_06165.witness_pursuitFastRho_eval`.

## Source correspondence

* `main.tex` (`arXiv:2311.06165v1`, CC0 1.0):
  - `\label{def:engagement_zone}`: `engagementZone`, `engagementZone_def`,
    `mem_engagementZone_iff`, `engagementZone_mono_neutralization`.
  - `\label{eq:f_pursuit_evasion}`, `\label{eq:Z_pursuit}`: `simpleMotionRHS`,
    `pursuitNeutralization`,
    `pursuitReachSet`, `pursuitEZ`, `pursuitEZSet`, `IsCollisionCourseTraj`, `aspectAngle`.
  - `\label{eq:ρ_pursuit_fast}`, `\label{eq:ρ_pursuit_slow}`:
    `pursuitFastRho`, `pursuitOldRho`, `pursuitTravelDist`, `pursuitTouchGoRho`,
    `pursuitCrossoverAngle`, `pursuitPaperCrossoverAngle`, `pursuitSlowRho`.
  - `\label{eq:f_turret}`, `\label{eq:γrange}`: `turretDynamics`,
    `turretReachSet`, `turretPaperReachSet`, `turretNeutralization`, `turretEZ`, `turretEZSet`,
    `turretExitAngleRange`.
  - `\label{eq:path_planning}`, `\label{tab:circumnavigation_trajectories}`:
    `IsEZFeasiblePath`, `circumnavTime`, `circumnavPaperTime`, `circumnavEntryAngle`,
    `circumnavExitAngle`, `reachRadius`, `worstRadius`, `apolRadius`, `ezPercentDiff`.

## Formalization Notes

* Statement discrepancies in `main.tex` (`arXiv:2311.06165v1`):
  - `\label{eq:ρ_pursuit_fast}` prints `\xi \in \{ -\pi, \pi \}` instead of `[-\pi, \pi]`.
  - `\label{eq:ξ_crossover}` prints `\sin(...)` instead of `\arccos` (and even `\arcsin` fails
    when `R (μ^2 - 1) < r`); `pursuitCrossoverAngle` provides the repaired `\arccos` form while
    `pursuitPaperCrossoverAngle` preserves the source expression.
  - `\label{eq:T_reachability}` prints `\leq R` instead of `\leq R^2`; `turretReachSet` uses
    `R ^ 2` while `turretPaperReachSet` preserves `R`.
  - `\label{eq:t_circumnav}` prints `\sqrt{\overline{PA_0} - \hat{R}^2}` and
    `\sqrt{\overline{PA_f} - \hat{R}^2}` without squaring the distances; `circumnavTime` uses
    `dist P₀ A₀ ^ 2 - R_hat ^ 2` and `dist P₀ A_f ^ 2 - R_hat ^ 2` while `circumnavPaperTime`
    preserves the unsquared expression.
  - `\label{tab:circumnavigation_trajectories}` prints `\hat{R} = R` in the `Reach` row whereas the
    text specifies `R + r`; `reachRadius` uses `R + r`.
-/

public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2311_06165

private lemma fin2_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]; ring

/-! ### Section 1: Planar Unit Heading and Angle Distance -/

section PlanarHeadingAndAngle

/-- Planar unit heading vector `(cos ψ, sin ψ)` in `EuclideanSpace ℝ (Fin 2)` obtained by rotating
`(1, 0)` counterclockwise by `ψ`. -/
noncomputable def unitVec (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarRot ψ (WithLp.toLp 2 ![1, 0])
/-- Definitional unfolding of `Papers.arxiv_2311_06165.unitVec`. -/
theorem unitVec_def (ψ : ℝ) :
    unitVec ψ = EuclideanGeometry.planarRot ψ (WithLp.toLp 2 ![1, 0]) := by rfl
/-- First coordinate of `unitVec ψ` equals `Real.cos ψ`. -/
@[simp, grind =] theorem unitVec_apply_zero (ψ : ℝ) : unitVec ψ 0 = Real.cos ψ := by
  rw [unitVec_def, EuclideanGeometry.planarRot_apply_zero]; simp
/-- Second coordinate of `unitVec ψ` equals `Real.sin ψ`. -/
@[simp, grind =] theorem unitVec_apply_one (ψ : ℝ) : unitVec ψ 1 = Real.sin ψ := by
  rw [unitVec_def, EuclideanGeometry.planarRot_apply_one]; simp

/-- Every `unitVec ψ` has Euclidean norm `1`. -/
@[simp] theorem norm_unitVec (ψ : ℝ) : ‖unitVec ψ‖ = 1 := by
  have hsq : ‖unitVec ψ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, unitVec_apply_zero, unitVec_apply_one]
    linear_combination Real.cos_sq_add_sin_sq ψ
  nlinarith [norm_nonneg (unitVec ψ)]

/-- Every `unitVec ψ` is nonzero. -/
theorem unitVec_ne_zero (ψ : ℝ) : unitVec ψ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitVec]; exact one_ne_zero)

/-- Continuity of the planar unit heading map `unitVec : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
@[continuity, fun_prop] theorem continuous_unitVec : Continuous unitVec := by
  have hfun : unitVec = fun ψ ↦
      Real.cos ψ • WithLp.toLp 2 ![1, 0] +
        Real.sin ψ • EuclideanGeometry.rot90 (WithLp.toLp 2 ![1, 0]) := by
    ext ψ i; rw [unitVec_def, EuclideanGeometry.planarRot_apply]
  rw [hfun]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

/-- Derivative of `unitVec` at `ψ` is its counterclockwise quarter-turn `rot90 (unitVec ψ)`. -/
theorem hasDerivAt_unitVec (ψ : ℝ) :
    HasDerivAt unitVec (EuclideanGeometry.rot90 (unitVec ψ)) ψ := by
  have hfun : (fun φ ↦ EuclideanGeometry.planarRot φ (WithLp.toLp 2 ![1, 0])) = unitVec :=
    funext fun φ ↦ (unitVec_def φ).symm
  have hderiv := EuclideanGeometry.hasDerivAt_planarRot_apply ψ (WithLp.toLp 2 ![1, 0])
  rw [hfun] at hderiv; exact hderiv

/-- Inner product of two unit headings `unitVec ψ` and `unitVec φ` equals `Real.cos (ψ - φ)`. -/
theorem inner_unitVec_eq_cos (ψ φ : ℝ) :
    inner ℝ (unitVec ψ) (unitVec φ) = Real.cos (ψ - φ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Real.cos_sub]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, unitVec_apply_zero, unitVec_apply_one]
  ring

/-- Planar cross product of `unitVec ψ` and `unitVec φ` equals `Real.sin (φ - ψ)`. -/
theorem planarCross_unitVec_eq_sin (ψ φ : ℝ) :
    EuclideanGeometry.planarCross (unitVec ψ) (unitVec φ) = Real.sin (φ - ψ) := by
  rw [EuclideanGeometry.planarCross_def, Real.sin_sub]
  simp only [unitVec_apply_zero, unitVec_apply_one]; ring

/-- Rotating `unitVec ψ` counterclockwise by `φ` yields `unitVec (φ + ψ)`. -/
theorem planarRot_unitVec (φ ψ : ℝ) :
    EuclideanGeometry.planarRot φ (unitVec ψ) = unitVec (φ + ψ) := by
  rw [unitVec_def, unitVec_def, ← EuclideanGeometry.planarRot_add]

/-- Two unit heading vectors `unitVec ψ` and `unitVec φ` are equal iff `ψ` and `φ` represent
the same `Real.Angle`. -/
theorem unitVec_eq_iff (ψ φ : ℝ) :
    unitVec ψ = unitVec φ ↔ (ψ : Real.Angle) = (φ : Real.Angle) := by
  constructor
  · intro h
    have hcos : Real.cos ψ = Real.cos φ := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hsin : Real.sin ψ = Real.sin φ := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    exact Real.Angle.cos_sin_inj hcos hsin
  · intro h
    rw [unitVec_def, unitVec_def, EuclideanGeometry.planarRot_def,
      EuclideanGeometry.planarRot_def, h]

/-- Canonical signed angular displacement `(β - α : Real.Angle).toReal` in `(-π, π]`. -/
noncomputable def signedAngleDiff (α β : ℝ) : ℝ := ((β - α : ℝ) : Real.Angle).toReal
/-- Definitional unfolding of `Papers.arxiv_2311_06165.signedAngleDiff`. -/
theorem signedAngleDiff_def (α β : ℝ) :
    signedAngleDiff α β = ((β - α : ℝ) : Real.Angle).toReal := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.signedAngleDiff`. -/
@[simp, grind =] theorem signedAngleDiff_apply (α β : ℝ) :
    signedAngleDiff α β = ((β - α : ℝ) : Real.Angle).toReal := by rfl
/-- `signedAngleDiff α β` always lies in `Set.Ioc (-π) π`. -/
theorem signedAngleDiff_mem_Ioc (α β : ℝ) : signedAngleDiff α β ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [signedAngleDiff_def]; exact Real.Angle.toReal_mem_Ioc _
/-- `Real.cos (signedAngleDiff α β)` equals `Real.cos (β - α)`. -/
theorem cos_signedAngleDiff (α β : ℝ) :
    Real.cos (signedAngleDiff α β) = Real.cos (β - α) := by
  rw [signedAngleDiff_def, Real.Angle.cos_toReal, Real.Angle.cos_coe]
/-- `Real.sin (signedAngleDiff α β)` equals `Real.sin (β - α)`. -/
theorem sin_signedAngleDiff (α β : ℝ) :
    Real.sin (signedAngleDiff α β) = Real.sin (β - α) := by
  rw [signedAngleDiff_def, Real.Angle.sin_toReal, Real.Angle.sin_coe]

/-- Geodesic angular distance `|(β - α : Real.Angle).toReal|` on the unit circle. -/
noncomputable def angleDist (α β : ℝ) : ℝ := |((β - α : ℝ) : Real.Angle).toReal|
/-- Definitional unfolding of `Papers.arxiv_2311_06165.angleDist`. -/
theorem angleDist_def (α β : ℝ) :
    angleDist α β = |((β - α : ℝ) : Real.Angle).toReal| := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.angleDist`. -/
@[simp, grind =] theorem angleDist_apply (α β : ℝ) :
    angleDist α β = |((β - α : ℝ) : Real.Angle).toReal| := by rfl
/-- `angleDist α β` is always nonnegative. -/
theorem angleDist_nonneg (α β : ℝ) : 0 ≤ angleDist α β := by rw [angleDist_def]; exact abs_nonneg _
/-- `angleDist α β` is bounded above by `π`. -/
theorem angleDist_le_pi (α β : ℝ) : angleDist α β ≤ Real.pi := by
  rw [angleDist_def]; exact Real.Angle.abs_toReal_le_pi _
/-- Symmetry of `angleDist`. -/
theorem angleDist_comm (α β : ℝ) : angleDist α β = angleDist β α := by
  rw [angleDist_def, angleDist_def, show (β - α : ℝ) = -(α - β) by ring, Real.Angle.coe_neg,
    Real.Angle.abs_toReal_neg]
/-- Zero self-distance for `angleDist`. -/
theorem angleDist_self (α : ℝ) : angleDist α α = 0 := by rw [angleDist_def]; simp
/-- `angleDist α β = 0` holds iff `α` and `β` represent the same `Real.Angle`. -/
theorem angleDist_eq_zero_iff (α β : ℝ) :
    angleDist α β = 0 ↔ (α : Real.Angle) = (β : Real.Angle) := by
  rw [angleDist_def, abs_eq_zero, Real.Angle.toReal_eq_zero_iff, Real.Angle.coe_sub, sub_eq_zero,
    eq_comm]

end PlanarHeadingAndAngle

/-! ### Section 2: General Engagement Zone (Definition 1) -/

section GeneralEngagementZone

/-- **General Engagement Zone.** Given threat dynamics `f_T`,
threat control constraint set `Ω_T`, threat horizon predicate `horizon_T : ℝ → Prop`, agent
dynamics `f_A`, agent control constraint set `Ω_A`, neutralization set
`neutralization : Set (H_T × H_A)`, and fixed agent strategy `u_A : ℝ → U_A`, the Engagement Zone
consists of all initial state pairs `(x_T0, x_A0)` for which there exist `t ≥ 0` satisfying
`horizon_T t` and piecewise admissible processes `(x_T, u_T)` and `(x_A, u_A)` on `[0, t]` reaching
`(x_T t, x_A t) ∈ neutralization`. -/
def engagementZone {H_T H_A U_T U_A : Type*}
    [NormedAddCommGroup H_T] [InnerProductSpace ℝ H_T]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A]
    (f_T : ℝ → H_T → U_T → H_T) (Ω_T : Set U_T) (horizon_T : ℝ → Prop)
    (f_A : ℝ → H_A → U_A → H_A) (Ω_A : Set U_A)
    (neutralization : Set (H_T × H_A)) (u_A : ℝ → U_A) : Set (H_T × H_A) :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ horizon_T t ∧
    ∃ (x_T : ℝ → H_T) (u_T : ℝ → U_T) (x_A : ℝ → H_A),
      Dynamics.IsPiecewiseAdmissibleProcess f_T (fun _ _ _ ↦ 0) Ω_T 0 t p.1 x_T u_T ∧
      Dynamics.IsPiecewiseAdmissibleProcess f_A (fun _ _ _ ↦ 0) Ω_A 0 t p.2 x_A u_A ∧
      (x_T t, x_A t) ∈ neutralization}

/-- Definitional unfolding of `Papers.arxiv_2311_06165.engagementZone`. -/
theorem engagementZone_def {H_T H_A U_T U_A : Type*}
    [NormedAddCommGroup H_T] [InnerProductSpace ℝ H_T]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A]
    (f_T : ℝ → H_T → U_T → H_T) (Ω_T : Set U_T) (horizon_T : ℝ → Prop)
    (f_A : ℝ → H_A → U_A → H_A) (Ω_A : Set U_A)
    (neutralization : Set (H_T × H_A)) (u_A : ℝ → U_A) :
    engagementZone f_T Ω_T horizon_T f_A Ω_A neutralization u_A =
      {p | ∃ t : ℝ, 0 ≤ t ∧ horizon_T t ∧
        ∃ (x_T : ℝ → H_T) (u_T : ℝ → U_T) (x_A : ℝ → H_A),
          Dynamics.IsPiecewiseAdmissibleProcess f_T (fun _ _ _ ↦ 0) Ω_T 0 t p.1 x_T u_T ∧
          Dynamics.IsPiecewiseAdmissibleProcess f_A (fun _ _ _ ↦ 0) Ω_A 0 t p.2 x_A u_A ∧
          (x_T t, x_A t) ∈ neutralization} := by rfl

/-- Membership characterization for `Papers.arxiv_2311_06165.engagementZone`. -/
@[simp, grind =] theorem mem_engagementZone_iff {H_T H_A U_T U_A : Type*}
    [NormedAddCommGroup H_T] [InnerProductSpace ℝ H_T]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A]
    {f_T : ℝ → H_T → U_T → H_T} {Ω_T : Set U_T} {horizon_T : ℝ → Prop}
    {f_A : ℝ → H_A → U_A → H_A} {Ω_A : Set U_A}
    {neutralization : Set (H_T × H_A)} {u_A : ℝ → U_A} {p : H_T × H_A} :
    p ∈ engagementZone f_T Ω_T horizon_T f_A Ω_A neutralization u_A ↔
      ∃ t : ℝ, 0 ≤ t ∧ horizon_T t ∧
        ∃ (x_T : ℝ → H_T) (u_T : ℝ → U_T) (x_A : ℝ → H_A),
          Dynamics.IsPiecewiseAdmissibleProcess f_T (fun _ _ _ ↦ 0) Ω_T 0 t p.1 x_T u_T ∧
          Dynamics.IsPiecewiseAdmissibleProcess f_A (fun _ _ _ ↦ 0) Ω_A 0 t p.2 x_A u_A ∧
          (x_T t, x_A t) ∈ neutralization := by exact Iff.rfl

/-- Enlarging the neutralization set enlarges the engagement zone monotonically. -/
theorem engagementZone_mono_neutralization {H_T H_A U_T U_A : Type*}
    [NormedAddCommGroup H_T] [InnerProductSpace ℝ H_T]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A]
    (f_T : ℝ → H_T → U_T → H_T) (Ω_T : Set U_T) (horizon_T : ℝ → Prop)
    (f_A : ℝ → H_A → U_A → H_A) (Ω_A : Set U_A)
    {neutralization₁ neutralization₂ : Set (H_T × H_A)}
    (hsub : neutralization₁ ⊆ neutralization₂) (u_A : ℝ → U_A) :
    engagementZone f_T Ω_T horizon_T f_A Ω_A neutralization₁ u_A ⊆
      engagementZone f_T Ω_T horizon_T f_A Ω_A neutralization₂ u_A := by
  rintro p ⟨t, ht0, hhor, x_T, u_T, x_A, hT, hA, hneut⟩
  exact ⟨t, ht0, hhor, x_T, u_T, x_A, hT, hA, hsub hneut⟩

end GeneralEngagementZone

/-! ### Section 3: Pursuit-Evasion Model (Section 2) -/

section PursuitEvasionModel

/-- Simple-motion planar ODE right-hand side `(t, x, ψ) ↦ v • unitVec ψ`. -/
noncomputable def simpleMotionRHS (v : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ψ ↦ v • unitVec ψ
/-- Definitional unfolding of `Papers.arxiv_2311_06165.simpleMotionRHS`. -/
theorem simpleMotionRHS_def (v : ℝ) :
    simpleMotionRHS v = fun _ _ ψ ↦ v • unitVec ψ := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.simpleMotionRHS`. -/
@[simp, grind =] theorem simpleMotionRHS_apply (v t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    simpleMotionRHS v t x ψ = v • unitVec ψ := by rfl

/-- Pursuit-evasion neutralization set `{(P, A) | dist A P ≤ r}`. -/
def pursuitNeutralization (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {p | dist p.2 p.1 ≤ r}
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitNeutralization`. -/
theorem pursuitNeutralization_def (r : ℝ) :
    pursuitNeutralization r = {p | dist p.2 p.1 ≤ r} := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.pursuitNeutralization`. -/
@[simp, grind =] theorem mem_pursuitNeutralization_iff {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    p ∈ pursuitNeutralization r ↔ dist p.2 p.1 ≤ r := by exact Iff.rfl

/-- Range-limited Pursuer reachability disk `{(x, y) | (x - x_{P_0})^2 + (y - y_{P_0})^2 ≤ R^2}`. -/
def pursuitReachSet (P₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 - P₀ 0) ^ 2 + (x 1 - P₀ 1) ^ 2 ≤ R ^ 2}
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitReachSet`. -/
theorem pursuitReachSet_def (P₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    pursuitReachSet P₀ R = {x | (x 0 - P₀ 0) ^ 2 + (x 1 - P₀ 1) ^ 2 ≤ R ^ 2} := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.pursuitReachSet`. -/
@[simp, grind =] theorem mem_pursuitReachSet_iff {P₀ x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    x ∈ pursuitReachSet P₀ R ↔ (x 0 - P₀ 0) ^ 2 + (x 1 - P₀ 1) ^ 2 ≤ R ^ 2 := by exact Iff.rfl
/-- For `0 ≤ R`, `x ∈ pursuitReachSet P₀ R` is equivalent to `dist x P₀ ≤ R`. -/
theorem mem_pursuitReachSet_iff_dist_le {P₀ x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) :
    x ∈ pursuitReachSet P₀ R ↔ dist x P₀ ≤ R := by
  rw [mem_pursuitReachSet_iff, ← fin2_dist_sq, sq_le_sq₀ dist_nonneg hR]

/-- Pursuit-evasion Engagement Zone in `(P₀, A₀)` state space instantiated via `engagementZone`,
with simple motion for both agents, range horizon `v_P * t ≤ R`, capture radius `r`, and fixed
agent heading `ψ_A`. -/
noncomputable def pursuitEZ (v_P v_A R r ψ_A : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  engagementZone (simpleMotionRHS v_P) Set.univ (fun t ↦ v_P * t ≤ R)
    (simpleMotionRHS v_A) Set.univ (pursuitNeutralization r) (fun _ ↦ ψ_A)
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitEZ`. -/
theorem pursuitEZ_def (v_P v_A R r ψ_A : ℝ) :
    pursuitEZ v_P v_A R r ψ_A =
      engagementZone (simpleMotionRHS v_P) Set.univ (fun t ↦ v_P * t ≤ R)
        (simpleMotionRHS v_A) Set.univ (pursuitNeutralization r) (fun _ ↦ ψ_A) := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.pursuitEZ`. -/
theorem mem_pursuitEZ_iff {v_P v_A R r ψ_A : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    p ∈ pursuitEZ v_P v_A R r ψ_A ↔
      p ∈ engagementZone (simpleMotionRHS v_P) Set.univ (fun t ↦ v_P * t ≤ R)
        (simpleMotionRHS v_A) Set.univ (pursuitNeutralization r) (fun _ ↦ ψ_A) := by exact Iff.rfl

/-- Slice of `pursuitEZ` for a fixed initial Pursuer position `P₀`. -/
noncomputable def pursuitEZSet (P₀ : EuclideanSpace ℝ (Fin 2)) (v_P v_A R r ψ_A : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {A₀ | (P₀, A₀) ∈ pursuitEZ v_P v_A R r ψ_A}
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitEZSet`. -/
theorem pursuitEZSet_def (P₀ : EuclideanSpace ℝ (Fin 2)) (v_P v_A R r ψ_A : ℝ) :
    pursuitEZSet P₀ v_P v_A R r ψ_A = {A₀ | (P₀, A₀) ∈ pursuitEZ v_P v_A R r ψ_A} := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.pursuitEZSet`. -/
@[simp, grind =] theorem mem_pursuitEZSet_iff {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A : ℝ} :
    A₀ ∈ pursuitEZSet P₀ v_P v_A R r ψ_A ↔ (P₀, A₀) ∈ pursuitEZ v_P v_A R r ψ_A := by exact Iff.rfl

/-- Collision-course trajectory predicate for the range-limited Pursuer: starting from `P₀` and
taking a straight-line trajectory `P` with constant heading `ψ_P` on `[0, t]` (`0 ≤ t`,
`v_P * t ≤ R`) aimed along `(A₀ + (v_A * t) • unitVec ψ_A) - P₀`, the Pursuer captures the Agent
within distance `r` at time `t`. -/
def IsCollisionCourseTraj (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (v_P v_A R r ψ_A t : ℝ)
    (P : ℝ → EuclideanSpace ℝ (Fin 2)) (ψ_P : ℝ) : Prop :=
  0 ≤ t ∧ v_P * t ≤ R ∧
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_P) (fun _ _ _ ↦ 0) Set.univ 0 t
      P₀ P (fun _ ↦ ψ_P) ∧
    (t = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ (A₀ + (v_A * t) • unitVec ψ_A) - P₀ = c • unitVec ψ_P) ∧
    dist (A₀ + (v_A * t) • unitVec ψ_A) (P t) ≤ r
/-- Definitional unfolding of `Papers.arxiv_2311_06165.IsCollisionCourseTraj`. -/
theorem isCollisionCourseTraj_def (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (v_P v_A R r ψ_A t : ℝ)
    (P : ℝ → EuclideanSpace ℝ (Fin 2)) (ψ_P : ℝ) :
    IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t P ψ_P =
      (0 ≤ t ∧ v_P * t ≤ R ∧
        Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_P) (fun _ _ _ ↦ 0) Set.univ 0 t
          P₀ P (fun _ ↦ ψ_P) ∧
        (t = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ (A₀ + (v_A * t) • unitVec ψ_A) - P₀ = c • unitVec ψ_P) ∧
        dist (A₀ + (v_A * t) • unitVec ψ_A) (P t) ≤ r) := by rfl
/-- Unfolding equivalence for `Papers.arxiv_2311_06165.IsCollisionCourseTraj`. -/
@[simp, grind =] theorem isCollisionCourseTraj_iff {P₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r ψ_A t : ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)} {ψ_P : ℝ} :
    IsCollisionCourseTraj P₀ A₀ v_P v_A R r ψ_A t P ψ_P ↔
      0 ≤ t ∧ v_P * t ≤ R ∧
        Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_P) (fun _ _ _ ↦ 0) Set.univ 0 t
          P₀ P (fun _ ↦ ψ_P) ∧
        (t = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ (A₀ + (v_A * t) • unitVec ψ_A) - P₀ = c • unitVec ψ_P) ∧
        dist (A₀ + (v_A * t) • unitVec ψ_A) (P t) ≤ r := by exact Iff.rfl

/-- Signed aspect angle `ξ` in `(-π, π]` from the Agent heading `unitVec ψ_A` to the initial
line-of-sight vector `P₀ - A₀`. -/
noncomputable def aspectAngle (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (ψ_A : ℝ) : ℝ :=
  Complex.arg
    ⟨inner ℝ (unitVec ψ_A) (P₀ - A₀), EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩
/-- Definitional unfolding of `Papers.arxiv_2311_06165.aspectAngle`. -/
theorem aspectAngle_def (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (ψ_A : ℝ) :
    aspectAngle P₀ A₀ ψ_A =
      Complex.arg ⟨inner ℝ (unitVec ψ_A) (P₀ - A₀),
        EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩ := by rfl

private lemma norm_aspectComplex_eq_dist (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (ψ_A : ℝ) :
    ‖(⟨inner ℝ (unitVec ψ_A) (P₀ - A₀),
        EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩ : ℂ)‖ = dist P₀ A₀ := by
  let z : ℂ := ⟨inner ℝ (unitVec ψ_A) (P₀ - A₀),
    EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩
  have hsq : ‖z‖ ^ 2 = dist P₀ A₀ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq (unitVec ψ_A) (P₀ - A₀)
    rw [norm_unitVec, one_pow, one_mul, ← dist_eq_norm] at hlag; linear_combination hlag
  nlinarith [norm_nonneg z, dist_nonneg (x := P₀) (y := A₀)]

/-- `aspectAngle P₀ A₀ ψ_A` always lies in `Set.Ioc (-π) π`. -/
theorem aspectAngle_mem_Ioc (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (ψ_A : ℝ) :
    aspectAngle P₀ A₀ ψ_A ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [aspectAngle_def]; exact Complex.arg_mem_Ioc _

/-- `aspectAngle P₀ A₀ ψ_A` lies in `Set.Icc (-π) π`. -/
theorem aspectAngle_mem_Icc (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (ψ_A : ℝ) :
    aspectAngle P₀ A₀ ψ_A ∈ Set.Icc (-Real.pi) Real.pi :=
  Set.Ioc_subset_Icc_self (aspectAngle_mem_Ioc P₀ A₀ ψ_A)

/-- Cosine of `aspectAngle P₀ A₀ ψ_A` when `A₀ ≠ P₀`. -/
theorem cos_aspectAngle_of_ne {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} (h : A₀ ≠ P₀) (ψ_A : ℝ) :
    Real.cos (aspectAngle P₀ A₀ ψ_A) = inner ℝ (unitVec ψ_A) (P₀ - A₀) / dist P₀ A₀ := by
  let z : ℂ := ⟨inner ℝ (unitVec ψ_A) (P₀ - A₀),
    EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩
  have hz : z ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_aspectComplex_eq_dist]; exact dist_ne_zero.mpr h.symm
  rw [aspectAngle_def]; simpa [z, norm_aspectComplex_eq_dist] using Complex.cos_arg hz

/-- Sine of `aspectAngle P₀ A₀ ψ_A`. -/
theorem sin_aspectAngle_of_ne (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (ψ_A : ℝ) :
    Real.sin (aspectAngle P₀ A₀ ψ_A) =
      EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀) / dist P₀ A₀ := by
  rw [aspectAngle_def]
  simpa [norm_aspectComplex_eq_dist] using Complex.sin_arg
    ⟨inner ℝ (unitVec ψ_A) (P₀ - A₀), EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩

/-- Absolute value of `aspectAngle P₀ A₀ ψ_A` equals `Real.arccos` of the normalized
line-of-sight inner product when `A₀ ≠ P₀`. -/
theorem abs_aspectAngle_eq_arccos_of_ne {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} (h : A₀ ≠ P₀)
    (ψ_A : ℝ) :
    |aspectAngle P₀ A₀ ψ_A| = Real.arccos (inner ℝ (unitVec ψ_A) (P₀ - A₀) / dist P₀ A₀) := by
  rw [← cos_aspectAngle_of_ne h ψ_A, ← Real.cos_abs (aspectAngle P₀ A₀ ψ_A),
    Real.arccos_cos (abs_nonneg _), aspectAngle_def]
  exact Complex.abs_arg_le_pi _

/-- Polar representation of `P₀ - A₀` relative to the Agent heading `unitVec ψ_A` via
`aspectAngle P₀ A₀ ψ_A`. -/
theorem sub_eq_dist_smul_planarRot_aspectAngle (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (ψ_A : ℝ) :
    P₀ - A₀ =
      dist P₀ A₀ • EuclideanGeometry.planarRot (aspectAngle P₀ A₀ ψ_A) (unitVec ψ_A) := by
  let z : ℂ := ⟨inner ℝ (unitVec ψ_A) (P₀ - A₀),
    EuclideanGeometry.planarCross (unitVec ψ_A) (P₀ - A₀)⟩
  have hz_norm : ‖z‖ = dist P₀ A₀ := norm_aspectComplex_eq_dist P₀ A₀ ψ_A
  have harg : aspectAngle P₀ A₀ ψ_A = z.arg := by rw [aspectAngle_def]
  have hre : dist P₀ A₀ * Real.cos (aspectAngle P₀ A₀ ψ_A) =
      inner ℝ (P₀ - A₀) (unitVec ψ_A) := by
    rw [harg, ← hz_norm, real_inner_comm]; exact Complex.norm_mul_cos_arg z
  have him : dist P₀ A₀ * Real.sin (aspectAngle P₀ A₀ ψ_A) =
      inner ℝ (P₀ - A₀) (EuclideanGeometry.rot90 (unitVec ψ_A)) := by
    rw [harg, ← hz_norm, real_inner_comm, ← EuclideanGeometry.planarCross_eq_inner_rot90]
    exact Complex.norm_mul_sin_arg z
  have hdecomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one (norm_unitVec ψ_A)
    (P₀ - A₀)
  rw [EuclideanGeometry.planarRot_apply, smul_add, smul_smul, smul_smul, hre, him]
  exact hdecomp

/-- Fast-pursuer critical capture range `ρ(ξ; μ, R, r)`. -/
noncomputable def pursuitFastRho (ξ μ R r : ℝ) : ℝ :=
  μ * R * (Real.cos ξ + Real.sqrt (Real.cos ξ ^ 2 - 1 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2)))
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitFastRho`. -/
theorem pursuitFastRho_def (ξ μ R r : ℝ) :
    pursuitFastRho ξ μ R r =
      μ * R * (Real.cos ξ + Real.sqrt (Real.cos ξ ^ 2 - 1 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2))) := by
  rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.pursuitFastRho`. -/
@[simp, grind =] theorem pursuitFastRho_apply (ξ μ R r : ℝ) :
    pursuitFastRho ξ μ R r =
      μ * R * (Real.cos ξ + Real.sqrt (Real.cos ξ ^ 2 - 1 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2))) := by
  rfl
/-- Evenness of `pursuitFastRho` in the aspect angle `ξ`. -/
theorem pursuitFastRho_neg (ξ μ R r : ℝ) :
    pursuitFastRho (-ξ) μ R r = pursuitFastRho ξ μ R r := by simp [pursuitFastRho_apply]
/-- Sine-form radical identity for `pursuitFastRho` when `0 < μ` and `0 < R`. -/
theorem pursuitFastRho_eq_sqrt_sin {ξ μ R r : ℝ} (hμ : 0 < μ) (hR : 0 < R) :
    pursuitFastRho ξ μ R r =
      μ * R * Real.cos ξ + Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2) := by
  rw [pursuitFastRho_apply, mul_add]
  congr 1
  have h1 : Real.cos ξ ^ 2 - 1 = -Real.sin ξ ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq ξ
  have h2 : (μ * R) ^ 2 * (-Real.sin ξ ^ 2 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2)) =
      (R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2 := by field_simp [hμ.ne', hR.ne']; ring
  calc
    μ * R * Real.sqrt (Real.cos ξ ^ 2 - 1 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2))
        = Real.sqrt ((μ * R) ^ 2) *
            Real.sqrt (-Real.sin ξ ^ 2 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2)) := by
          rw [h1, Real.sqrt_sq (mul_pos hμ hR).le]
    _ = Real.sqrt ((μ * R) ^ 2 * (-Real.sin ξ ^ 2 + (R + r) ^ 2 / (μ ^ 2 * R ^ 2))) := by
          rw [← Real.sqrt_mul (sq_nonneg (μ * R))]
    _ = Real.sqrt ((R + r) ^ 2 - (μ * R * Real.sin ξ) ^ 2) := by rw [h2]

/-- Cardioid EZ approximation `ρ̃(ξ; μ, R, r)`. -/
noncomputable def pursuitOldRho (ξ μ R r : ℝ) : ℝ :=
  ((Real.cos ξ + 1) / 2) * (((1 + μ) * R + r) - ((1 - μ) * R + r)) + ((1 - μ) * R + r)
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitOldRho`. -/
theorem pursuitOldRho_def (ξ μ R r : ℝ) :
    pursuitOldRho ξ μ R r =
      ((Real.cos ξ + 1) / 2) * (((1 + μ) * R + r) - ((1 - μ) * R + r)) + ((1 - μ) * R + r) := by
  rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.pursuitOldRho`. -/
@[simp, grind =] theorem pursuitOldRho_apply (ξ μ R r : ℝ) :
    pursuitOldRho ξ μ R r =
      ((Real.cos ξ + 1) / 2) * (((1 + μ) * R + r) - ((1 - μ) * R + r)) + ((1 - μ) * R + r) := by
  rfl
/-- Simplified affine-cosine form of `pursuitOldRho`. -/
theorem pursuitOldRho_eq_cos_add (ξ μ R r : ℝ) :
    pursuitOldRho ξ μ R r = μ * R * Real.cos ξ + R + r := by rw [pursuitOldRho_apply]; ring

/-- Pursuer collision-course travel distance `P₀P_f`. -/
noncomputable def pursuitTravelDist (ξ ψ_P μ r : ℝ) : ℝ :=
  r * Real.sin (ξ + ψ_P) / (μ * Real.sin ξ - Real.sin (ξ + ψ_P))
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitTravelDist`. -/
theorem pursuitTravelDist_def (ξ ψ_P μ r : ℝ) :
    pursuitTravelDist ξ ψ_P μ r =
      r * Real.sin (ξ + ψ_P) / (μ * Real.sin ξ - Real.sin (ξ + ψ_P)) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.pursuitTravelDist`. -/
@[simp, grind =] theorem pursuitTravelDist_apply (ξ ψ_P μ r : ℝ) :
    pursuitTravelDist ξ ψ_P μ r =
      r * Real.sin (ξ + ψ_P) / (μ * Real.sin ξ - Real.sin (ξ + ψ_P)) := by rfl

/-- Slow-pursuer touch-and-go boundary radius. -/
noncomputable def pursuitTouchGoRho (ξ μ r : ℝ) : ℝ :=
  r * Real.sqrt (μ ^ 2 - 1) / (μ * Real.sin |ξ| - Real.sin (|ξ| + Real.arccos (1 / μ)))
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitTouchGoRho`. -/
theorem pursuitTouchGoRho_def (ξ μ r : ℝ) :
    pursuitTouchGoRho ξ μ r =
      r * Real.sqrt (μ ^ 2 - 1) /
        (μ * Real.sin |ξ| - Real.sin (|ξ| + Real.arccos (1 / μ))) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.pursuitTouchGoRho`. -/
@[simp, grind =] theorem pursuitTouchGoRho_apply (ξ μ r : ℝ) :
    pursuitTouchGoRho ξ μ r =
      r * Real.sqrt (μ ^ 2 - 1) /
        (μ * Real.sin |ξ| - Real.sin (|ξ| + Real.arccos (1 / μ))) := by rfl
/-- Evenness of `pursuitTouchGoRho` in the aspect angle `ξ`. -/
theorem pursuitTouchGoRho_neg (ξ μ r : ℝ) :
    pursuitTouchGoRho (-ξ) μ r = pursuitTouchGoRho ξ μ r := by simp [pursuitTouchGoRho_apply]

/-- Repaired slow-pursuer crossover aspect angle `ξ_c` matching both `pursuitFastRho` and
`pursuitTouchGoRho` for `μ > 1`, `R > 0`, `r ≥ 0` (repaired `\label{eq:ξ_crossover}`). -/
noncomputable def pursuitCrossoverAngle (μ R r : ℝ) : ℝ :=
  Real.arccos ((R * (μ ^ 2 - 1) - r) / (μ * R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2)))
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitCrossoverAngle`. -/
theorem pursuitCrossoverAngle_def (μ R r : ℝ) :
    pursuitCrossoverAngle μ R r =
      Real.arccos
        ((R * (μ ^ 2 - 1) - r) / (μ * R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2))) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.pursuitCrossoverAngle`. -/
@[simp, grind =] theorem pursuitCrossoverAngle_apply (μ R r : ℝ) :
    pursuitCrossoverAngle μ R r =
      Real.arccos
        ((R * (μ ^ 2 - 1) - r) / (μ * R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2))) := by rfl

/-- Unrepaired source formula for the crossover aspect angle printed in `\label{eq:ξ_crossover}`. -/
noncomputable def pursuitPaperCrossoverAngle (μ R r : ℝ) : ℝ :=
  Real.sin ((R + r) * Real.sqrt (μ ^ 2 - 1) / (μ * R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2)))
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitPaperCrossoverAngle`. -/
theorem pursuitPaperCrossoverAngle_def (μ R r : ℝ) :
    pursuitPaperCrossoverAngle μ R r =
      Real.sin
        ((R + r) * Real.sqrt (μ ^ 2 - 1) / (μ * R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2))) :=
  by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.pursuitPaperCrossoverAngle`. -/
@[simp, grind =] theorem pursuitPaperCrossoverAngle_apply (μ R r : ℝ) :
    pursuitPaperCrossoverAngle μ R r =
      Real.sin
        ((R + r) * Real.sqrt (μ ^ 2 - 1) / (μ * R * Real.sqrt (μ ^ 2 - 1 + r ^ 2 / R ^ 2))) :=
  by rfl

/-- Piecewise slow-pursuer critical capture range `ρ(ξ; μ, R, r)` using `pursuitCrossoverAngle`. -/
noncomputable def pursuitSlowRho (ξ μ R r : ℝ) : ℝ :=
  if |ξ| ≤ pursuitCrossoverAngle μ R r then pursuitFastRho ξ μ R r
  else if |ξ| ≤ Real.pi - Real.arccos (1 / μ) then pursuitTouchGoRho ξ μ r
  else r
/-- Definitional unfolding of `Papers.arxiv_2311_06165.pursuitSlowRho`. -/
theorem pursuitSlowRho_def (ξ μ R r : ℝ) :
    pursuitSlowRho ξ μ R r =
      if |ξ| ≤ pursuitCrossoverAngle μ R r then pursuitFastRho ξ μ R r
      else if |ξ| ≤ Real.pi - Real.arccos (1 / μ) then pursuitTouchGoRho ξ μ r
      else r := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.pursuitSlowRho`. -/
@[simp, grind =] theorem pursuitSlowRho_apply (ξ μ R r : ℝ) :
    pursuitSlowRho ξ μ R r =
      if |ξ| ≤ pursuitCrossoverAngle μ R r then pursuitFastRho ξ μ R r
      else if |ξ| ≤ Real.pi - Real.arccos (1 / μ) then pursuitTouchGoRho ξ μ r
      else r := by rfl
/-- Evenness of `pursuitSlowRho` in the aspect angle `ξ`. -/
theorem pursuitSlowRho_neg (ξ μ R r : ℝ) :
    pursuitSlowRho (-ξ) μ R r = pursuitSlowRho ξ μ R r := by
  simp only [pursuitSlowRho_apply, abs_neg, pursuitFastRho_neg, pursuitTouchGoRho_neg]

end PursuitEvasionModel

/-! ### Section 4: Turret-Evasion Model (Section 3) -/

section TurretEvasionModel

/-- Stationary turret angular dynamics `(t, θ, ω) ↦ ω`. -/
def turretDynamics : ℝ → ℝ → ℝ → ℝ := fun _ _ ω ↦ ω
/-- Definitional unfolding of `Papers.arxiv_2311_06165.turretDynamics`. -/
theorem turretDynamics_def : turretDynamics = fun _ _ ω ↦ ω := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.turretDynamics`. -/
@[simp, grind =] theorem turretDynamics_apply (t θ ω : ℝ) : turretDynamics t θ ω = ω := by rfl

/-- Turret reachability disk `{(x, y) | (x - x_T)^2 + (y - y_T)^2 ≤ R^2}` (repaired
`\label{eq:T_reachability}`). -/
def turretReachSet (T₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 - T₀ 0) ^ 2 + (x 1 - T₀ 1) ^ 2 ≤ R ^ 2}
/-- Definitional unfolding of `Papers.arxiv_2311_06165.turretReachSet`. -/
theorem turretReachSet_def (T₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    turretReachSet T₀ R = {x | (x 0 - T₀ 0) ^ 2 + (x 1 - T₀ 1) ^ 2 ≤ R ^ 2} := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.turretReachSet`. -/
@[simp, grind =] theorem mem_turretReachSet_iff {T₀ x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    x ∈ turretReachSet T₀ R ↔ (x 0 - T₀ 0) ^ 2 + (x 1 - T₀ 1) ^ 2 ≤ R ^ 2 := by exact Iff.rfl
/-- For `0 ≤ R`, `x ∈ turretReachSet T₀ R` is equivalent to `dist x T₀ ≤ R`. -/
theorem mem_turretReachSet_iff_dist_le {T₀ x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) :
    x ∈ turretReachSet T₀ R ↔ dist x T₀ ≤ R := by
  rw [mem_turretReachSet_iff, ← fin2_dist_sq, sq_le_sq₀ dist_nonneg hR]

/-- Unrepaired turret reachability formula printed in `\label{eq:T_reachability}` with unsquared
right-hand side `R`. -/
def turretPaperReachSet (T₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {x | (x 0 - T₀ 0) ^ 2 + (x 1 - T₀ 1) ^ 2 ≤ R}
/-- Definitional unfolding of `Papers.arxiv_2311_06165.turretPaperReachSet`. -/
theorem turretPaperReachSet_def (T₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    turretPaperReachSet T₀ R = {x | (x 0 - T₀ 0) ^ 2 + (x 1 - T₀ 1) ^ 2 ≤ R} := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.turretPaperReachSet`. -/
@[simp, grind =] theorem mem_turretPaperReachSet_iff {T₀ x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    x ∈ turretPaperReachSet T₀ R ↔ (x 0 - T₀ 0) ^ 2 + (x 1 - T₀ 1) ^ 2 ≤ R := by exact Iff.rfl

/-- Turret neutralization set `{(θ, A) | dist A T₀ ≤ R ∧ A - T₀ = dist A T₀ • unitVec θ}`. -/
noncomputable def turretNeutralization (T₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | dist p.2 T₀ ≤ R ∧ p.2 - T₀ = dist p.2 T₀ • unitVec p.1}
/-- Definitional unfolding of `Papers.arxiv_2311_06165.turretNeutralization`. -/
theorem turretNeutralization_def (T₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    turretNeutralization T₀ R =
      {p | dist p.2 T₀ ≤ R ∧ p.2 - T₀ = dist p.2 T₀ • unitVec p.1} := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.turretNeutralization`. -/
@[simp, grind =] theorem mem_turretNeutralization_iff {T₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin 2)} :
    p ∈ turretNeutralization T₀ R ↔
      dist p.2 T₀ ≤ R ∧ p.2 - T₀ = dist p.2 T₀ • unitVec p.1 := by exact Iff.rfl

/-- Turret-evasion Engagement Zone in `(θ₀, A₀)` state space instantiated via `engagementZone`,
with turn-rate bound `ω ∈ [-ω_bar, ω_bar]`, agent speed `v_A`, turret range `R`, and fixed agent
heading `ψ_A`. -/
noncomputable def turretEZ (T₀ : EuclideanSpace ℝ (Fin 2)) (ω_bar v_A R ψ_A : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  engagementZone turretDynamics (Set.Icc (-ω_bar) ω_bar) (fun _ ↦ True)
    (simpleMotionRHS v_A) Set.univ (turretNeutralization T₀ R) (fun _ ↦ ψ_A)
/-- Definitional unfolding of `Papers.arxiv_2311_06165.turretEZ`. -/
theorem turretEZ_def (T₀ : EuclideanSpace ℝ (Fin 2)) (ω_bar v_A R ψ_A : ℝ) :
    turretEZ T₀ ω_bar v_A R ψ_A =
      engagementZone turretDynamics (Set.Icc (-ω_bar) ω_bar) (fun _ ↦ True)
        (simpleMotionRHS v_A) Set.univ (turretNeutralization T₀ R) (fun _ ↦ ψ_A) := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.turretEZ`. -/
theorem mem_turretEZ_iff {T₀ : EuclideanSpace ℝ (Fin 2)} {ω_bar v_A R ψ_A : ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin 2)} :
    p ∈ turretEZ T₀ ω_bar v_A R ψ_A ↔
      p ∈ engagementZone turretDynamics (Set.Icc (-ω_bar) ω_bar) (fun _ ↦ True)
        (simpleMotionRHS v_A) Set.univ (turretNeutralization T₀ R) (fun _ ↦ ψ_A) := by exact Iff.rfl

/-- Slice of `turretEZ` for a fixed initial turret look angle `θ₀`. -/
noncomputable def turretEZSet (T₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ ω_bar v_A R ψ_A : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {A₀ | (θ₀, A₀) ∈ turretEZ T₀ ω_bar v_A R ψ_A}
/-- Definitional unfolding of `Papers.arxiv_2311_06165.turretEZSet`. -/
theorem turretEZSet_def (T₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ ω_bar v_A R ψ_A : ℝ) :
    turretEZSet T₀ θ₀ ω_bar v_A R ψ_A =
      {A₀ | (θ₀, A₀) ∈ turretEZ T₀ ω_bar v_A R ψ_A} := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.turretEZSet`. -/
@[simp, grind =] theorem mem_turretEZSet_iff {T₀ A₀ : EuclideanSpace ℝ (Fin 2)}
    {θ₀ ω_bar v_A R ψ_A : ℝ} :
    A₀ ∈ turretEZSet T₀ θ₀ ω_bar v_A R ψ_A ↔
      (θ₀, A₀) ∈ turretEZ T₀ ω_bar v_A R ψ_A := by exact Iff.rfl

/-- Allowed turret turn-angle range `γ` leading to an exit capture on the right half-circle. -/
noncomputable def turretExitAngleRange (θ₀ : ℝ) : Set ℝ :=
  if 0 < Real.cos θ₀ then
    Set.Icc (-Real.pi / 2 - θ₀) 0 ∪ Set.Icc 0 (Real.pi / 2 - θ₀)
  else if Real.cos θ₀ < 0 ∧ 0 < Real.sin θ₀ then
    Set.Icc (-Real.pi) (Real.pi / 2 - θ₀) ∪ Set.Icc (3 * Real.pi / 2 - θ₀) Real.pi
  else if Real.cos θ₀ < 0 ∧ Real.sin θ₀ < 0 then
    Set.Icc (-Real.pi) (-(3 * Real.pi / 2) - θ₀) ∪ Set.Icc (-Real.pi / 2 - θ₀) Real.pi
  else ∅
/-- Definitional unfolding of `Papers.arxiv_2311_06165.turretExitAngleRange`. -/
theorem turretExitAngleRange_def (θ₀ : ℝ) :
    turretExitAngleRange θ₀ =
      (if 0 < Real.cos θ₀ then
        Set.Icc (-Real.pi / 2 - θ₀) 0 ∪ Set.Icc 0 (Real.pi / 2 - θ₀)
      else if Real.cos θ₀ < 0 ∧ 0 < Real.sin θ₀ then
        Set.Icc (-Real.pi) (Real.pi / 2 - θ₀) ∪ Set.Icc (3 * Real.pi / 2 - θ₀) Real.pi
      else if Real.cos θ₀ < 0 ∧ Real.sin θ₀ < 0 then
        Set.Icc (-Real.pi) (-(3 * Real.pi / 2) - θ₀) ∪ Set.Icc (-Real.pi / 2 - θ₀) Real.pi
      else ∅) := by rfl
/-- Membership characterization for `Papers.arxiv_2311_06165.turretExitAngleRange`. -/
theorem mem_turretExitAngleRange_iff (θ₀ γ : ℝ) :
    γ ∈ turretExitAngleRange θ₀ ↔
      (0 < Real.cos θ₀ ∧
        (γ ∈ Set.Icc (-Real.pi / 2 - θ₀) 0 ∨ γ ∈ Set.Icc 0 (Real.pi / 2 - θ₀))) ∨
      (Real.cos θ₀ < 0 ∧ 0 < Real.sin θ₀ ∧
        (γ ∈ Set.Icc (-Real.pi) (Real.pi / 2 - θ₀) ∨
          γ ∈ Set.Icc (3 * Real.pi / 2 - θ₀) Real.pi)) ∨
      (Real.cos θ₀ < 0 ∧ Real.sin θ₀ < 0 ∧
        (γ ∈ Set.Icc (-Real.pi) (-(3 * Real.pi / 2) - θ₀) ∨
          γ ∈ Set.Icc (-Real.pi / 2 - θ₀) Real.pi)) := by
  rw [turretExitAngleRange_def]
  rcases lt_trichotomy (Real.cos θ₀) 0 with hc | hc | hc
  · rcases lt_trichotomy (Real.sin θ₀) 0 with hs | hs | hs
    · simp [hc, hs, not_lt.mpr hc.le, not_lt.mpr hs.le]
    · simp [hc, hs]
    · simp [hc, hs, not_lt.mpr hc.le, not_lt.mpr hs.le]
  · simp [hc]
  · simp [hc, not_lt.mpr hc.le]

end TurretEvasionModel

/-! ### Section 5: Path Planning and Circumnavigation (Section 4) -/

section PathPlanningAndCircumnavigation

/-- Feasibility predicate for the EZ-avoiding minimum-time path planning problem: `(x, ψ)` is a
piecewise admissible process on `[0, t_f]` (`0 ≤ t_f`)
for `simpleMotionRHS v_A` with unit running time cost, starting at `A₀`, reaching `A_f`, and staying
outside `pursuitEZ v_P v_A R r (ψ t)` at every `t ∈ [0, t_f]`. -/
def IsEZFeasiblePath (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)) (v_P v_A R r t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψ : ℝ → ℝ) : Prop :=
  0 ≤ t_f ∧
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_A) (fun _ _ _ ↦ 1) Set.univ 0 t_f
      A₀ x ψ ∧
    x t_f = A_f ∧ ∀ t ∈ Set.Icc 0 t_f, (P₀, x t) ∉ pursuitEZ v_P v_A R r (ψ t)
/-- Definitional unfolding of `Papers.arxiv_2311_06165.IsEZFeasiblePath`. -/
theorem isEZFeasiblePath_def (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)) (v_P v_A R r t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψ : ℝ → ℝ) :
    IsEZFeasiblePath P₀ A₀ A_f v_P v_A R r t_f x ψ =
      (0 ≤ t_f ∧
        Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_A) (fun _ _ _ ↦ 1) Set.univ
          0 t_f A₀ x ψ ∧
        x t_f = A_f ∧ ∀ t ∈ Set.Icc 0 t_f, (P₀, x t) ∉ pursuitEZ v_P v_A R r (ψ t)) := by rfl
/-- Unfolding equivalence for `Papers.arxiv_2311_06165.IsEZFeasiblePath`. -/
@[simp, grind =] theorem isEZFeasiblePath_iff {P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)}
    {v_P v_A R r t_f : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψ : ℝ → ℝ} :
    IsEZFeasiblePath P₀ A₀ A_f v_P v_A R r t_f x ψ ↔
      0 ≤ t_f ∧
        Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v_A) (fun _ _ _ ↦ 1) Set.univ
          0 t_f A₀ x ψ ∧
        x t_f = A_f ∧ ∀ t ∈ Set.Icc 0 t_f, (P₀, x t) ∉ pursuitEZ v_P v_A R r (ψ t) :=
  by exact Iff.rfl

/-- Repaired circumnavigation travel time `t_f^○` around a circle of radius `R_hat` centered at
`P₀` (repaired `\label{eq:t_circumnav}` using squared distances). -/
noncomputable def circumnavTime (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ : ℝ) : ℝ :=
  (Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) + Real.sqrt (dist P₀ A_f ^ 2 - R_hat ^ 2) +
    R_hat * |θ₂ - θ₁|) / μ
/-- Definitional unfolding of `Papers.arxiv_2311_06165.circumnavTime`. -/
theorem circumnavTime_def (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)) (μ R_hat θ₁ θ₂ : ℝ) :
    circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂ =
      (Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) + Real.sqrt (dist P₀ A_f ^ 2 - R_hat ^ 2) +
        R_hat * |θ₂ - θ₁|) / μ := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.circumnavTime`. -/
@[simp, grind =] theorem circumnavTime_apply (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ : ℝ) :
    circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂ =
      (Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) + Real.sqrt (dist P₀ A_f ^ 2 - R_hat ^ 2) +
        R_hat * |θ₂ - θ₁|) / μ := by rfl

/-- Unrepaired circumnavigation travel-time formula printed in `\label{eq:t_circumnav}` with
unsquared `dist P₀ A₀` and `dist P₀ A_f`. -/
noncomputable def circumnavPaperTime (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ : ℝ) : ℝ :=
  (Real.sqrt (dist P₀ A₀ - R_hat ^ 2) + Real.sqrt (dist P₀ A_f - R_hat ^ 2) +
    R_hat * |θ₂ - θ₁|) / μ
/-- Definitional unfolding of `Papers.arxiv_2311_06165.circumnavPaperTime`. -/
theorem circumnavPaperTime_def (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)) (μ R_hat θ₁ θ₂ : ℝ) :
    circumnavPaperTime P₀ A₀ A_f μ R_hat θ₁ θ₂ =
      (Real.sqrt (dist P₀ A₀ - R_hat ^ 2) + Real.sqrt (dist P₀ A_f - R_hat ^ 2) +
        R_hat * |θ₂ - θ₁|) / μ := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.circumnavPaperTime`. -/
@[simp, grind =] theorem circumnavPaperTime_apply (P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ : ℝ) :
    circumnavPaperTime P₀ A₀ A_f μ R_hat θ₁ θ₂ =
      (Real.sqrt (dist P₀ A₀ - R_hat ^ 2) + Real.sqrt (dist P₀ A_f - R_hat ^ 2) +
        R_hat * |θ₂ - θ₁|) / μ := by rfl

/-- Tangent entry angle `θ₁` on the circumnavigation circle. -/
noncomputable def circumnavEntryAngle (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (R_hat : ℝ) : ℝ :=
  Complex.arg ⟨A₀ 0 - P₀ 0, A₀ 1 - P₀ 1⟩ - Real.arccos (R_hat / dist P₀ A₀)
/-- Definitional unfolding of `Papers.arxiv_2311_06165.circumnavEntryAngle`. -/
theorem circumnavEntryAngle_def (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (R_hat : ℝ) :
    circumnavEntryAngle P₀ A₀ R_hat =
      Complex.arg ⟨A₀ 0 - P₀ 0, A₀ 1 - P₀ 1⟩ - Real.arccos (R_hat / dist P₀ A₀) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.circumnavEntryAngle`. -/
@[simp, grind =] theorem circumnavEntryAngle_apply (P₀ A₀ : EuclideanSpace ℝ (Fin 2))
    (R_hat : ℝ) :
    circumnavEntryAngle P₀ A₀ R_hat =
      Complex.arg ⟨A₀ 0 - P₀ 0, A₀ 1 - P₀ 1⟩ - Real.arccos (R_hat / dist P₀ A₀) := by rfl

/-- Tangent exit angle `θ₂` on the circumnavigation circle. -/
noncomputable def circumnavExitAngle (P₀ A_f : EuclideanSpace ℝ (Fin 2)) (R_hat : ℝ) : ℝ :=
  Complex.arg ⟨A_f 0 - P₀ 0, A_f 1 - P₀ 1⟩ + Real.arccos (R_hat / dist P₀ A_f)
/-- Definitional unfolding of `Papers.arxiv_2311_06165.circumnavExitAngle`. -/
theorem circumnavExitAngle_def (P₀ A_f : EuclideanSpace ℝ (Fin 2)) (R_hat : ℝ) :
    circumnavExitAngle P₀ A_f R_hat =
      Complex.arg ⟨A_f 0 - P₀ 0, A_f 1 - P₀ 1⟩ + Real.arccos (R_hat / dist P₀ A_f) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.circumnavExitAngle`. -/
@[simp, grind =] theorem circumnavExitAngle_apply (P₀ A_f : EuclideanSpace ℝ (Fin 2))
    (R_hat : ℝ) :
    circumnavExitAngle P₀ A_f R_hat =
      Complex.arg ⟨A_f 0 - P₀ 0, A_f 1 - P₀ 1⟩ + Real.arccos (R_hat / dist P₀ A_f) := by rfl

/-- Capturability-disk radius `R + r`. -/
def reachRadius (R r : ℝ) : ℝ := R + r
/-- Definitional unfolding of `Papers.arxiv_2311_06165.reachRadius`. -/
theorem reachRadius_def (R r : ℝ) : reachRadius R r = R + r := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.reachRadius`. -/
@[simp, grind =] theorem reachRadius_apply (R r : ℝ) : reachRadius R r = R + r := by rfl

/-- Worst-case conservative radius `(1 + μ) * R + r`. -/
def worstRadius (μ R r : ℝ) : ℝ := (1 + μ) * R + r
/-- Definitional unfolding of `Papers.arxiv_2311_06165.worstRadius`. -/
theorem worstRadius_def (μ R r : ℝ) : worstRadius μ R r = (1 + μ) * R + r := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.worstRadius`. -/
@[simp, grind =] theorem worstRadius_apply (μ R r : ℝ) :
    worstRadius μ R r = (1 + μ) * R + r := by rfl

/-- Apollonius bare-escape radius `(1 - μ) * R + r`. -/
def apolRadius (μ R r : ℝ) : ℝ := (1 - μ) * R + r
/-- Definitional unfolding of `Papers.arxiv_2311_06165.apolRadius`. -/
theorem apolRadius_def (μ R r : ℝ) : apolRadius μ R r = (1 - μ) * R + r := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.apolRadius`. -/
@[simp, grind =] theorem apolRadius_apply (μ R r : ℝ) :
    apolRadius μ R r = (1 - μ) * R + r := by rfl

/-- Percentage difference `100 * (t_EZ - t_circ) / t_circ`,
defined via `_root_.relativeExcessPercent`. -/
noncomputable def ezPercentDiff (t_EZ t_circ : ℝ) : ℝ := _root_.relativeExcessPercent t_EZ t_circ
/-- Definitional unfolding of `Papers.arxiv_2311_06165.ezPercentDiff`. -/
theorem ezPercentDiff_def (t_EZ t_circ : ℝ) :
    ezPercentDiff t_EZ t_circ = _root_.relativeExcessPercent t_EZ t_circ := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2311_06165.ezPercentDiff`. -/
@[simp, grind =] theorem ezPercentDiff_apply (t_EZ t_circ : ℝ) :
    ezPercentDiff t_EZ t_circ = _root_.relativeExcessPercent t_EZ t_circ := by rfl

end PathPlanningAndCircumnavigation

/-! ### Section 6: Non-Trivial Sanity Witnesses -/

section SanityWitnesses

private lemma isPiecewiseAdmissible_constHeading {v ψ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} :
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0) Set.univ 0 t x₀
      (fun s ↦ x₀ + (v * s) • unitVec ψ) (fun _ ↦ ψ) := by
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr ⟨by simp, ?_, fun _ _ ↦ trivial, ?_, ?_, ∅,
    fun s _ ↦ ?_⟩
  · exact (continuous_const.add
      ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn
  · simp [simpleMotionRHS_apply, intervalIntegrable_const]
  · simp [intervalIntegrable_const]
  · have hs : HasDerivAt (fun τ ↦ x₀ + (v * τ) • unitVec ψ) (v • unitVec ψ) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ v * τ) v s := by
        simpa using (hasDerivAt_id s).const_mul v
      simpa [one_smul] using (hlin.smul_const (unitVec ψ)).const_add x₀
    simpa [simpleMotionRHS_apply] using hs

private lemma simpleMotion_sub_eq_integral {v t : ℝ} (ht0 : 0 ≤ t)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
      Set.univ 0 t x₀ x u) :
    x t - x₀ = ∫ s in (0 : ℝ)..t, v • unitVec (u s) := by
  obtain ⟨hx0, hx_cont, -, hf_int, -, hderiv⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hx
  obtain ⟨_, hd⟩ := hderiv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (Set.uIcc_of_le ht0 ▸ hx_cont)
    (fun s hs ↦ by
      rw [min_eq_left ht0, max_eq_right ht0] at hs
      simpa [simpleMotionRHS_apply] using hd s hs)
    (by simpa [simpleMotionRHS_apply] using hf_int)
  rw [hftc, hx0]

/-- Concrete non-degenerate witness showing `pursuitEZSet` is inhabited (and proper): for
`P₀ = 0`, `v_P = 1`, `v_A = 7 / 10`, `R = 1`, `r = 1 / 4`, `ψ_A = 0`, the point
`A₀ = (1 / 2, 0) ≠ P₀` lies outside the initial capture disk (`1 / 4 < dist A₀ P₀`) yet inside
`pursuitEZSet` via an explicit collision-course trajectory of duration `t = 1`, whereas `(2, 0)`
lies outside `pursuitEZSet`. -/
theorem witness_pursuitEZSet_mem_and_notMem :
    let P₀ : EuclideanSpace ℝ (Fin 2) := 0
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let A₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    A₀ ≠ P₀ ∧ (1 / 4 : ℝ) < dist A₀ P₀ ∧
      A₀ ∈ pursuitEZSet P₀ 1 (7 / 10) 1 (1 / 4) 0 ∧
      IsCollisionCourseTraj P₀ A₀ 1 (7 / 10) 1 (1 / 4) 0 1
        (fun s ↦ P₀ + (1 * s) • unitVec 0) 0 ∧
      A₁ ∉ pursuitEZSet P₀ 1 (7 / 10) 1 (1 / 4) 0 := by
  intro P₀ A₀ A₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [A₀, P₀] at h0
  · rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, fin2_dist_sq]; norm_num [A₀, P₀]
  · rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
    refine ⟨1, by norm_num, by norm_num, fun s ↦ P₀ + (1 * s) • unitVec 0, fun _ ↦ 0,
      fun s ↦ A₀ + ((7 / 10 : ℝ) * s) • unitVec 0,
      isPiecewiseAdmissible_constHeading, isPiecewiseAdmissible_constHeading, ?_⟩
    rw [mem_pursuitNeutralization_iff, ← sq_le_sq₀ dist_nonneg (by norm_num), fin2_dist_sq]
    norm_num [A₀, P₀]
  · rw [isCollisionCourseTraj_iff]
    refine ⟨by norm_num, by norm_num, isPiecewiseAdmissible_constHeading,
      .inr ⟨6 / 5, by norm_num, ?_⟩, ?_⟩
    · ext i; fin_cases i
      · simp [A₀, P₀]; norm_num
      · simp [A₀, P₀]
    · rw [← sq_le_sq₀ dist_nonneg (by norm_num), fin2_dist_sq]; norm_num [A₀, P₀]
  · rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
    rintro ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
    rw [mem_pursuitNeutralization_iff] at hneut
    have hnorm_P : ‖x_P t - P₀‖ ≤ t := by
      rw [simpleMotion_sub_eq_integral ht0 hP]
      have hle := intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ (1 : ℝ) • unitVec (u_P s)) (μ := MeasureTheory.volume) ht0
      simpa [norm_smul] using hle
    have hnorm_A : ‖x_A t - A₁‖ ≤ (7 / 10 : ℝ) * t := by
      rw [simpleMotion_sub_eq_integral ht0 hA, intervalIntegral.integral_const, sub_zero, smul_smul,
        norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    have hdist_A₁P₀ : dist A₁ P₀ = 2 := by
      have hsq : dist A₁ P₀ ^ 2 = 2 ^ 2 := by rw [fin2_dist_sq]; norm_num [A₁, P₀]
      nlinarith [dist_nonneg (x := A₁) (y := P₀)]
    have htri : dist A₁ P₀ ≤ dist (x_A t) A₁ + dist (x_A t) (x_P t) + dist (x_P t) P₀ := by
      rw [dist_comm (x_A t) A₁]
      linarith [dist_triangle A₁ (x_A t) P₀, dist_triangle (x_A t) (x_P t) P₀]
    rw [dist_eq_norm (x_A t) A₁, dist_eq_norm (x_P t) P₀] at htri
    dsimp only at hneut; linarith

/-- Concrete non-degenerate witness showing `turretEZSet` is inhabited for `0 < ω_bar`,
`0 < v_A`, `0 < R`, `A₀ ≠ T₀`, and `R < dist A₀ T₀` (`T₀ = 0`, `θ₀ = 0`, `ω_bar = 1`,
`v_A = 1 / 2`, `R = 1`, `ψ_A = 0`, `A₀ = (-1, 1 / 2)` captured at `t = 2` with `θ 2 = π / 2`). -/
theorem witness_turretEZSet_mem :
    let T₀ : EuclideanSpace ℝ (Fin 2) := 0
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1 / 2]
    A₀ ≠ T₀ ∧ (1 : ℝ) < dist A₀ T₀ ∧ A₀ ∈ turretEZSet T₀ 0 1 (1 / 2) 1 0 := by
  intro T₀ A₀
  refine ⟨?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [A₀, T₀] at h0
  · rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, fin2_dist_sq]; norm_num [A₀, T₀]
  · rw [mem_turretEZSet_iff, mem_turretEZ_iff, mem_engagementZone_iff]
    refine ⟨2, by norm_num, trivial, fun s ↦ (Real.pi / 4) * s, fun _ ↦ Real.pi / 4,
      fun s ↦ A₀ + ((1 / 2 : ℝ) * s) • unitVec 0, ?_, isPiecewiseAdmissible_constHeading, ?_⟩
    · refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr ⟨by simp, ?_, ?_, ?_, ?_, ∅, ?_⟩
      · exact (continuous_const.mul continuous_id).continuousOn
      · intro _ _; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩
      · simp [turretDynamics_apply, intervalIntegrable_const]
      · simp [intervalIntegrable_const]
      · intro s _; simpa [turretDynamics_apply] using (hasDerivAt_id s).const_mul (Real.pi / 4)
    · rw [mem_turretNeutralization_iff]; dsimp only
      have hA_end : A₀ + ((1 / 2 : ℝ) * 2) • unitVec 0 = WithLp.toLp 2 ![0, 1 / 2] := by
        ext i; fin_cases i <;> simp [A₀]
      have hdist_end : dist (WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) T₀ = 1 / 2 := by
        have hsq : dist (WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) T₀ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [fin2_dist_sq]; norm_num [T₀]
        nlinarith [dist_nonneg (x := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) (y := T₀)]
      rw [hA_end, hdist_end]
      refine ⟨by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [T₀, show (Real.pi / 4 : ℝ) * 2 = Real.pi / 2 by ring]

/-- Concrete numerical evaluation witnesses for `pursuitFastRho`: at `ξ = 0`, `μ = 7 / 10`,
`R = 1`, `r = 1 / 4`, `pursuitFastRho` evaluates to `39 / 20`; at `ξ = π / 2`, `μ = 3 / 5`,
`R = 5`, `r = 0`, `pursuitFastRho` evaluates to `4`. -/
theorem witness_pursuitFastRho_eval :
    pursuitFastRho 0 (7 / 10) 1 (1 / 4) = 39 / 20 ∧
      pursuitFastRho (Real.pi / 2) (3 / 5) 5 0 = 4 := by
  constructor
  · rw [pursuitFastRho_apply, Real.cos_zero,
      show (1 : ℝ) ^ 2 - 1 + (1 + 1 / 4) ^ 2 / ((7 / 10) ^ 2 * 1 ^ 2) = (25 / 14) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [pursuitFastRho_apply, Real.cos_pi_div_two,
      show (0 : ℝ) ^ 2 - 1 + (5 + 0) ^ 2 / ((3 / 5) ^ 2 * 5 ^ 2) = (4 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

end SanityWitnesses

end Papers.arxiv_2311_06165
