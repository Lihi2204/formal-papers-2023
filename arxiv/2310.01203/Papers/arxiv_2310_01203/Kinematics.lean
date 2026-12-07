module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braulio Mora, Alexander Von Moll, Isaac
   Weintraub, David W. Casbeer, and Animesh Chakravarthy, "Escape from an Orbiting Pursuer with a
   Nonzero Capture Radius", arXiv:2310.01203 (v1), https://arxiv.org/abs/2310.01203v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Ring Containment Kinematics and Relative Polar Dynamics

Foundational planar Euclidean geometry, circular-orbit pursuer and constant-heading evader
kinematics, boundary exit geometry, circle-chord offset angles, capture predicates with speed
normalization, and relative polar state-space differential equations for `arXiv:2310.01203v1`,
proved in Lean with standard axioms on `EuclideanSpace ℝ (Fin 2)`:

* **Containment geometry, capture zone, and speed ratio**: closed containment disk
  `containmentRegion`, open interior `containmentInterior`, boundary circle `containmentRing`,
  closed pursuer disk `captureZone`, and speed ratio `speedRatio`.
* **Pursuer circular-orbit kinematics**: angular trajectory `pursuerAngle`, tangential heading
  `pursuerHeading` for clockwise (`a = -1`) and counter-clockwise (`a = 1`) motion, position
  trajectory `pursuerPos` on `containmentRing R`, time-rescaling invariance, and Cartesian ODEs.
* **Evader straight-line kinematics and exit geometry**: constant-heading trajectory `evaderPos`,
  horizontal-axis initial point `evaderAxisInit`, exact boundary exit distance `exitDist`, exit
  time `exitTime`, exit point `exitPoint`, quadratic identity, triangle-inequality bounds, exact
  containment-time characterizations, continuity, and horizontal-axis specialization.
* **Circle chord angle and capture predicates**: chord offset angle `chordOffsetAngle` with exact
  Euclidean circle-chord distance formulas, line-of-sight distance `losDist`, capture predicates
  `CapturesAt` and `CapturesBeforeEscape`, and invariance under normalizing `vE` to `1` and `vP`
  to `speedRatio vP vE`.
* **Relative polar coordinates and state-space ODEs**: four-quadrant line-of-sight angle
  `losAngle` via `Real.arctan2` with right-half-plane `Real.arctan` reduction, relative velocity
  angles `evaderRelAngle` and `pursuerRelAngle`, branch-cut-free distance rate `hasDerivAt_losDist`,
  line-of-sight angular rate `losAngleRate`, four-state relative polar trajectory
  `relativePolarState` and vector field `relativePolarRHS` proved both directly for `losAngle` on
  `Complex.slitPlane` and universally for arbitrary differentiable polar angle lifts across the
  negative horizontal ray, state redundancy identity, and benchmark non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2310_01203.containmentRegion`,
  `Papers.arxiv_2310_01203.containmentInterior`,
  `Papers.arxiv_2310_01203.containmentRing`,
  `Papers.arxiv_2310_01203.captureZone`,
  `Papers.arxiv_2310_01203.speedRatio`.
* `Papers.arxiv_2310_01203.pursuerAngle`,
  `Papers.arxiv_2310_01203.pursuerHeading`,
  `Papers.arxiv_2310_01203.pursuerPos`,
  `Papers.arxiv_2310_01203.hasDerivAt_pursuerPos`.
* `Papers.arxiv_2310_01203.evaderPos`,
  `Papers.arxiv_2310_01203.evaderAxisInit`,
  `Papers.arxiv_2310_01203.exitDist`,
  `Papers.arxiv_2310_01203.exitTime`,
  `Papers.arxiv_2310_01203.exitPoint`,
  `Papers.arxiv_2310_01203.evaderPos_mem_containmentInterior_iff`,
  `Papers.arxiv_2310_01203.evaderPos_mem_containmentRegion_iff`,
  `Papers.arxiv_2310_01203.evaderPos_mem_containmentRing_iff`.
* `Papers.arxiv_2310_01203.chordOffsetAngle`,
  `Papers.arxiv_2310_01203.dist_smul_unitDir`,
  `Papers.arxiv_2310_01203.dist_smul_unitDir_sub_chordOffsetAngle`,
  `Papers.arxiv_2310_01203.losDist`,
  `Papers.arxiv_2310_01203.CapturesAt`,
  `Papers.arxiv_2310_01203.CapturesBeforeEscape`,
  `Papers.arxiv_2310_01203.capturesBeforeEscape_iff_normalized`.
* `Papers.arxiv_2310_01203.losAngle`,
  `Papers.arxiv_2310_01203.evaderRelAngle`,
  `Papers.arxiv_2310_01203.pursuerRelAngle`,
  `Papers.arxiv_2310_01203.losAngleRate`,
  `Papers.arxiv_2310_01203.relativePolarState`,
  `Papers.arxiv_2310_01203.relativePolarRHS`,
  `Papers.arxiv_2310_01203.hasDerivAt_losDist`,
  `Papers.arxiv_2310_01203.hasDerivAt_losAngle`,
  `Papers.arxiv_2310_01203.hasDerivAt_relativePolarState_losAngle`,
  `Papers.arxiv_2310_01203.hasDerivAt_relativePolarState`,
  `Papers.arxiv_2310_01203.relativePolarState_redundancy`.

## Source correspondence

* `ContainmentRingMoraACC24.tex`:
  - Containment region, capture radius, speed ratio, and speed normalization (lines 139–140):
    `containmentRegion`, `containmentInterior`, `containmentRing`, `captureZone`, `speedRatio`,
    `CapturesAt`, `CapturesBeforeEscape`, `capturesBeforeEscape_iff_normalized`.
  - Eqs. (1)–(2) (lines 142–153): `pursuerAngle`, `pursuerHeading`, `cos_pursuerHeading`,
    `sin_pursuerHeading`, `pursuerPos`, `hasDerivAt_pursuerPos_zero`,
    `hasDerivAt_pursuerPos_one`, `hasDerivAt_pursuerPos`.
  - Eq. (3) (lines 156–160): `evaderPos`, `evaderAxisInit`, `hasDerivAt_evaderPos_zero`,
    `hasDerivAt_evaderPos_one`, `hasDerivAt_evaderPos`, `exitDist`, `exitTime`, `exitPoint`.
  - Eqs. (4)–(5) (lines 169–173): `losDist`, `losDist_eq_sqrt`, `losAngle`,
    `sub_eq_losDist_smul_unitDir_losAngle`, `losAngle_eq_arctan_of_lt`.
  - Eqs. (6)–(7) (lines 177–181): `evaderRelAngle`, `pursuerRelAngle`.
  - Eqs. (8)–(11) (lines 183–189): `losAngleRate`, `hasDerivAt_pursuerAngle`,
    `hasDerivAt_losAngle`, `hasDerivAt_evaderRelAngle`, `hasDerivAt_pursuerRelAngle`,
    `hasDerivAt_polarLift`.
  - Eq. (12) (lines 192–195): `hasDerivAt_losDist`.
  - Eq. (13) and relative polar state-space non-minimality remark (lines 196–211):
    `relativePolarState`, `relativePolarRHS`, `hasDerivAt_relativePolarState_losAngle`,
    `hasDerivAt_relativePolarState`, `relativePolarState_redundancy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01203

open Filter Metric Set
open scoped EuclideanGeometry InnerProductSpace Real Topology

/-! ### Private Planar Coordinate and Calculus Helpers -/

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma basis_decomp_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    u = u 0 • EuclideanGeometry.planarPoint 1 0 + u 1 • EuclideanGeometry.planarPoint 0 1 := by
  apply planar_ext <;> simp

private lemma hasDerivAt_euclideanFin2 {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ γ s 0) (w 0) t) (h1 : HasDerivAt (fun s ↦ γ s 1) (w 1) t) :
    HasDerivAt γ w t := by
  have hγ : γ = fun s ↦ γ s 0 • EuclideanGeometry.planarPoint 1 0 +
      γ s 1 • EuclideanGeometry.planarPoint 0 1 := funext fun s ↦ basis_decomp_fin2 (γ s)
  rw [hγ, basis_decomp_fin2 w]
  exact (h0.smul_const (EuclideanGeometry.planarPoint 1 0)).add
    (h1.smul_const (EuclideanGeometry.planarPoint 0 1))

private lemma continuous_unitDir : Continuous EuclideanGeometry.unitDir := by
  have h : EuclideanGeometry.unitDir =
      (fun q : ℝ × ℝ ↦ EuclideanGeometry.planarPoint q.1 q.2) ∘
        fun θ : ℝ ↦ (Real.cos θ, Real.sin θ) := rfl
  rw [h]
  exact EuclideanGeometry.continuous_planarPoint.comp
    (Real.continuous_cos.prodMk Real.continuous_sin)

/-! ### Section 1: Containment Geometry, Capture Zone, and Speed Ratio -/

/-- Closed circular containment region $\overline{B}(0, R) \subseteq \mathbb{R}^2$ of radius
`R`. -/
noncomputable def containmentRegion (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 R

/-- Definitional unfolding of `containmentRegion`. -/
theorem containmentRegion_def (R : ℝ) : containmentRegion R = Metric.closedBall 0 R := by
  rw [containmentRegion]

/-- Membership characterization for `containmentRegion`: `p ∈ containmentRegion R ↔ ‖p‖ ≤ R`. -/
@[simp, grind =]
theorem mem_containmentRegion_iff {p : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    p ∈ containmentRegion R ↔ ‖p‖ ≤ R := by simp [containmentRegion_def]

/-- Open circular containment interior $B(0, R) \subseteq \mathbb{R}^2$ of radius `R`. -/
noncomputable def containmentInterior (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 R

/-- Definitional unfolding of `containmentInterior`. -/
theorem containmentInterior_def (R : ℝ) : containmentInterior R = Metric.ball 0 R := by
  rw [containmentInterior]

/-- Membership characterization for `containmentInterior`: `p ∈ containmentInterior R ↔ ‖p‖ < R`. -/
@[simp, grind =]
theorem mem_containmentInterior_iff {p : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    p ∈ containmentInterior R ↔ ‖p‖ < R := by simp [containmentInterior_def]

/-- Circular containment boundary ring $S(0, R) \subseteq \mathbb{R}^2$ of radius `R`. -/
noncomputable def containmentRing (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 R

/-- Definitional unfolding of `containmentRing`. -/
theorem containmentRing_def (R : ℝ) : containmentRing R = Metric.sphere 0 R := by
  rw [containmentRing]

/-- Membership characterization for `containmentRing`: `p ∈ containmentRing R ↔ ‖p‖ = R`. -/
@[simp, grind =]
theorem mem_containmentRing_iff {p : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    p ∈ containmentRing R ↔ ‖p‖ = R := by simp [containmentRing_def]

/-- Every point of `containmentInterior R` lies in `containmentRegion R`. -/
theorem containmentInterior_subset_containmentRegion (R : ℝ) :
    containmentInterior R ⊆ containmentRegion R :=
  Metric.ball_subset_closedBall

/-- Every point of `containmentRing R` lies in `containmentRegion R`. -/
theorem containmentRing_subset_containmentRegion (R : ℝ) :
    containmentRing R ⊆ containmentRegion R :=
  Metric.sphere_subset_closedBall

/-- Closed circular capture zone $\overline{B}(p_P, \rho) \subseteq \mathbb{R}^2$ of radius `ρ`
centered at pursuer position `pP`. -/
noncomputable def captureZone (pP : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall pP ρ

/-- Definitional unfolding of `captureZone`. -/
theorem captureZone_def (pP : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    captureZone pP ρ = Metric.closedBall pP ρ := by rw [captureZone]

/-- Membership characterization for `captureZone`: `p ∈ captureZone pP ρ ↔ dist p pP ≤ ρ`. -/
@[simp, grind =]
theorem mem_captureZone_iff {p pP : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} :
    p ∈ captureZone pP ρ ↔ dist p pP ≤ ρ := by simp [captureZone_def]

/-- Pursuer-to-evader speed ratio $\gamma = v_P / v_E$. -/
noncomputable def speedRatio (vP vE : ℝ) : ℝ := vP / vE

/-- Definitional unfolding of `speedRatio`. -/
theorem speedRatio_def (vP vE : ℝ) : speedRatio vP vE = vP / vE := by rw [speedRatio]

/-- At unit evader speed `vE = 1`, `speedRatio vP 1 = vP`. -/
@[simp, grind =]
theorem speedRatio_one (vP : ℝ) : speedRatio vP 1 = vP := div_one vP

/-- For `0 < vE`, `speedRatio vP vE < 1` holds if and only if `vP < vE`. -/
theorem speedRatio_lt_one_iff {vP vE : ℝ} (hvE : 0 < vE) :
    speedRatio vP vE < 1 ↔ vP < vE := div_lt_one hvE

/-- Positivity of `speedRatio vP vE` when both `vP` and `vE` are strictly positive. -/
theorem speedRatio_pos {vP vE : ℝ} (hvP : 0 < vP) (hvE : 0 < vE) :
    0 < speedRatio vP vE := div_pos hvP hvE

/-- Nonnegativity of `speedRatio vP vE` when `0 ≤ vP` and `0 < vE`. -/
theorem speedRatio_nonneg {vP vE : ℝ} (hvP : 0 ≤ vP) (hvE : 0 < vE) :
    0 ≤ speedRatio vP vE := div_nonneg hvP hvE.le

/-! ### Section 2: Pursuer Circular-Orbit Kinematics -/

/-- Polar angle $\theta_P(t) = \theta_{P0} + a (v_P / R) t$ of a pursuer orbiting the circle of
radius `R` at constant speed `vP` in direction `a` (`a = -1` clockwise, `a = 1`
counter-clockwise) from initial angle `θP0`. -/
noncomputable def pursuerAngle (R vP a θP0 t : ℝ) : ℝ :=
  θP0 + a * (vP / R) * t

/-- Definitional unfolding of `pursuerAngle`. -/
theorem pursuerAngle_def (R vP a θP0 t : ℝ) :
    pursuerAngle R vP a θP0 t = θP0 + a * (vP / R) * t := by rw [pursuerAngle]

/-- At `t = 0`, `pursuerAngle R vP a θP0 0 = θP0`. -/
@[simp, grind =]
theorem pursuerAngle_zero (R vP a θP0 : ℝ) : pursuerAngle R vP a θP0 0 = θP0 := by
  simp [pursuerAngle_def]

/-- Additive-time identity for `pursuerAngle`. -/
theorem pursuerAngle_add (R vP a θP0 t₁ t₂ : ℝ) :
    pursuerAngle R vP a θP0 (t₁ + t₂) = pursuerAngle R vP a θP0 t₁ + a * (vP / R) * t₂ := by
  rw [pursuerAngle_def, pursuerAngle_def]; ring

/-- Semigroup flow property of `pursuerAngle`. -/
theorem pursuerAngle_flow (R vP a θP0 t₁ t₂ : ℝ) :
    pursuerAngle R vP a (pursuerAngle R vP a θP0 t₁) t₂ = pursuerAngle R vP a θP0 (t₁ + t₂) := by
  rw [pursuerAngle_def, pursuerAngle_add]

/-- Shifting the initial angle of `pursuerAngle` shifts the trajectory angle by the same offset. -/
theorem pursuerAngle_add_init (R vP a θP0 δ t : ℝ) :
    pursuerAngle R vP a (θP0 + δ) t = pursuerAngle R vP a θP0 t + δ := by
  rw [pursuerAngle_def, pursuerAngle_def]; ring

/-- Time-rescaling invariance of `pursuerAngle` under normalizing speeds by `vE ≠ 0` when
`R ≠ 0`. -/
theorem pursuerAngle_normalized {R vP vE a θP0 t : ℝ} (hR : R ≠ 0) (hvE : vE ≠ 0) :
    pursuerAngle R vP a θP0 t = pursuerAngle R (speedRatio vP vE) a θP0 (vE * t) := by
  have _ := hR
  rw [pursuerAngle_def, pursuerAngle_def, speedRatio_def, div_right_comm]
  congr 1
  calc
    a * (vP / R) * t = a * (vP / R) * (vE⁻¹ * vE) * t := by rw [inv_mul_cancel₀ hvE, mul_one]
    _ = a * (vP / R / vE) * (vE * t) := by ring

/-- Continuity of `t ↦ pursuerAngle R vP a θP0 t`. -/
theorem continuous_pursuerAngle (R vP a θP0 : ℝ) : Continuous (pursuerAngle R vP a θP0) := by
  unfold pursuerAngle; fun_prop

/-- Time derivative of `pursuerAngle R vP a θP0` is `a * (vP / R)`. -/
theorem hasDerivAt_pursuerAngle (R vP a θP0 t : ℝ) :
    HasDerivAt (pursuerAngle R vP a θP0) (a * (vP / R)) t := by
  unfold pursuerAngle
  simpa using ((hasDerivAt_id t).const_mul (a * (vP / R))).const_add θP0

/-- Tangential heading angle $\psi_P = \theta_P + a \frac{\pi}{2}$ of an orbiting pursuer at polar
angle `θP` with orbit orientation `a`. -/
noncomputable def pursuerHeading (θP a : ℝ) : ℝ := θP + a * (Real.pi / 2)

/-- Definitional unfolding of `pursuerHeading`. -/
theorem pursuerHeading_def (θP a : ℝ) : pursuerHeading θP a = θP + a * (Real.pi / 2) := by
  rw [pursuerHeading]

/-- For unit orientation `a ^ 2 = 1` (`a = 1` or `a = -1`),
`cos (pursuerHeading θP a) = -a * sin θP`. -/
theorem cos_pursuerHeading {θP a : ℝ} (ha : a ^ 2 = 1) :
    Real.cos (pursuerHeading θP a) = -a * Real.sin θP := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp [pursuerHeading_def, Real.cos_add]

/-- For unit orientation `a ^ 2 = 1` (`a = 1` or `a = -1`),
`sin (pursuerHeading θP a) = a * cos θP`. -/
theorem sin_pursuerHeading {θP a : ℝ} (ha : a ^ 2 = 1) :
    Real.sin (pursuerHeading θP a) = a * Real.cos θP := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp [pursuerHeading_def, Real.sin_add]

/-- Planar position $p_P(t) = R (\cos \theta_P(t), \sin \theta_P(t))$ of the orbiting pursuer on
the circle of radius `R`. -/
noncomputable def pursuerPos (R vP a θP0 t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  R • EuclideanGeometry.unitDir (pursuerAngle R vP a θP0 t)

/-- Definitional unfolding of `pursuerPos`. -/
theorem pursuerPos_def (R vP a θP0 t : ℝ) :
    pursuerPos R vP a θP0 t = R • EuclideanGeometry.unitDir (pursuerAngle R vP a θP0 t) := by
  rw [pursuerPos]

/-- Initial pursuer position `pursuerPos R vP a θP0 0 = R • unitDir θP0`. -/
@[simp, grind =]
theorem pursuerPos_zero (R vP a θP0 : ℝ) :
    pursuerPos R vP a θP0 0 = R • EuclideanGeometry.unitDir θP0 := by simp [pursuerPos_def]

/-- First Cartesian coordinate of `pursuerPos`. -/
@[simp, grind =]
theorem pursuerPos_apply_zero (R vP a θP0 t : ℝ) :
    pursuerPos R vP a θP0 t 0 = R * Real.cos (pursuerAngle R vP a θP0 t) := by
  simp [pursuerPos_def]

/-- Second Cartesian coordinate of `pursuerPos`. -/
@[simp, grind =]
theorem pursuerPos_apply_one (R vP a θP0 t : ℝ) :
    pursuerPos R vP a θP0 t 1 = R * Real.sin (pursuerAngle R vP a θP0 t) := by
  simp [pursuerPos_def]

/-- Euclidean norm of `pursuerPos` equals `|R|`. -/
theorem norm_pursuerPos (R vP a θP0 t : ℝ) : ‖pursuerPos R vP a θP0 t‖ = |R| := by
  rw [pursuerPos_def, norm_smul, Real.norm_eq_abs, EuclideanGeometry.norm_unitDir, mul_one]

/-- For `0 ≤ R`, `‖pursuerPos R vP a θP0 t‖ = R`. -/
theorem norm_pursuerPos_of_nonneg {R : ℝ} (hR : 0 ≤ R) (vP a θP0 t : ℝ) :
    ‖pursuerPos R vP a θP0 t‖ = R := by
  rw [norm_pursuerPos, abs_of_nonneg hR]

/-- For `0 ≤ R`, the pursuer trajectory remains on `containmentRing R` at every time `t`. -/
theorem pursuerPos_mem_containmentRing {R : ℝ} (hR : 0 ≤ R) (vP a θP0 t : ℝ) :
    pursuerPos R vP a θP0 t ∈ containmentRing R := by
  rw [mem_containmentRing_iff, norm_pursuerPos_of_nonneg hR]

/-- `2 * π`-periodicity of `pursuerPos` in the initial angle `θP0`. -/
theorem pursuerPos_periodic_angle (R vP a θP0 t : ℝ) :
    pursuerPos R vP a (θP0 + 2 * Real.pi) t = pursuerPos R vP a θP0 t := by
  rw [pursuerPos_def, pursuerPos_def, pursuerAngle_add_init, EuclideanGeometry.unitDir_add_two_pi]

/-- Time-rescaling invariance of `pursuerPos` under normalizing speeds by `vE ≠ 0` when `R ≠ 0`. -/
theorem pursuerPos_normalized {R vP vE a θP0 t : ℝ} (hR : R ≠ 0) (hvE : vE ≠ 0) :
    pursuerPos R vP a θP0 t = pursuerPos R (speedRatio vP vE) a θP0 (vE * t) := by
  rw [pursuerPos_def, pursuerPos_def, pursuerAngle_normalized hR hvE]

/-- Continuity of `t ↦ pursuerPos R vP a θP0 t`. -/
theorem continuous_pursuerPos (R vP a θP0 : ℝ) : Continuous (pursuerPos R vP a θP0) := by
  unfold pursuerPos
  exact (continuous_unitDir.comp (continuous_pursuerAngle R vP a θP0)).const_smul R

/-- First Cartesian velocity component of `pursuerPos` for `R ≠ 0` and `a ^ 2 = 1`:
$\dot{x}_P(t) = v_P \cos \psi_P(t)$. -/
theorem hasDerivAt_pursuerPos_zero {R vP a θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) :
    HasDerivAt (fun s ↦ pursuerPos R vP a θP0 s 0)
      (vP * Real.cos (pursuerHeading (pursuerAngle R vP a θP0 t) a)) t := by
  have h0 : (fun s ↦ pursuerPos R vP a θP0 s 0) =
      fun s ↦ R * (Real.cos ∘ pursuerAngle R vP a θP0) s :=
    funext (pursuerPos_apply_zero R vP a θP0)
  rw [h0]
  have hd := ((Real.hasDerivAt_cos (pursuerAngle R vP a θP0 t)).comp t
    (hasDerivAt_pursuerAngle R vP a θP0 t)).const_mul R
  have heq : R * (-Real.sin (pursuerAngle R vP a θP0 t) * (a * (vP / R))) =
      vP * Real.cos (pursuerHeading (pursuerAngle R vP a θP0 t) a) := by
    rw [cos_pursuerHeading ha]; field_simp [hR]
  rwa [heq] at hd

/-- Second Cartesian velocity component of `pursuerPos` for `R ≠ 0` and `a ^ 2 = 1`:
$\dot{y}_P(t) = v_P \sin \psi_P(t)$. -/
theorem hasDerivAt_pursuerPos_one {R vP a θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) :
    HasDerivAt (fun s ↦ pursuerPos R vP a θP0 s 1)
      (vP * Real.sin (pursuerHeading (pursuerAngle R vP a θP0 t) a)) t := by
  have h1 : (fun s ↦ pursuerPos R vP a θP0 s 1) =
      fun s ↦ R * (Real.sin ∘ pursuerAngle R vP a θP0) s :=
    funext (pursuerPos_apply_one R vP a θP0)
  rw [h1]
  have hd := ((Real.hasDerivAt_sin (pursuerAngle R vP a θP0 t)).comp t
    (hasDerivAt_pursuerAngle R vP a θP0 t)).const_mul R
  have heq : R * (Real.cos (pursuerAngle R vP a θP0 t) * (a * (vP / R))) =
      vP * Real.sin (pursuerHeading (pursuerAngle R vP a θP0 t) a) := by
    rw [sin_pursuerHeading ha]; field_simp [hR]
  rwa [heq] at hd

/-- Planar vector ODE for `pursuerPos` when `R ≠ 0` and `a ^ 2 = 1`:
$\dot{p}_P(t) = v_P (\cos \psi_P(t), \sin \psi_P(t))$. -/
theorem hasDerivAt_pursuerPos {R vP a θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) :
    HasDerivAt (pursuerPos R vP a θP0)
      (vP • EuclideanGeometry.unitDir (pursuerHeading (pursuerAngle R vP a θP0 t) a)) t := by
  refine hasDerivAt_euclideanFin2 ?_ ?_
  · simpa using hasDerivAt_pursuerPos_zero hR ha
  · simpa using hasDerivAt_pursuerPos_one hR ha

/-! ### Section 3: Evader Straight-Line Kinematics and Boundary Exit Geometry -/

/-- Planar position $p_E(t) = p_{E0} + (v_E t) (\cos \psi_E, \sin \psi_E)$ of an evader moving
from `pE0` with constant speed `vE` and constant heading angle `ψE`. -/
noncomputable def evaderPos (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  pE0 + (vE * t) • EuclideanGeometry.unitDir ψE

/-- Definitional unfolding of `evaderPos`. -/
theorem evaderPos_def (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    evaderPos pE0 vE ψE t = pE0 + (vE * t) • EuclideanGeometry.unitDir ψE := by
  rw [evaderPos]

/-- Initial evader position `evaderPos pE0 vE ψE 0 = pE0`. -/
@[simp, grind =]
theorem evaderPos_zero (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE : ℝ) :
    evaderPos pE0 vE ψE 0 = pE0 := by simp [evaderPos_def]

/-- First Cartesian coordinate of `evaderPos`. -/
@[simp, grind =]
theorem evaderPos_apply_zero (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    evaderPos pE0 vE ψE t 0 = pE0 0 + vE * t * Real.cos ψE := by simp [evaderPos_def]

/-- Second Cartesian coordinate of `evaderPos`. -/
@[simp, grind =]
theorem evaderPos_apply_one (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    evaderPos pE0 vE ψE t 1 = pE0 1 + vE * t * Real.sin ψE := by simp [evaderPos_def]

/-- `2 * π`-periodicity of `evaderPos` in the constant heading `ψE`. -/
theorem evaderPos_periodic_heading (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    evaderPos pE0 vE (ψE + 2 * Real.pi) t = evaderPos pE0 vE ψE t := by
  rw [evaderPos_def, evaderPos_def, EuclideanGeometry.unitDir_add_two_pi]

/-- Time-rescaling identity `evaderPos pE0 vE ψE t = evaderPos pE0 1 ψE (vE * t)`. -/
theorem evaderPos_normalized (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    evaderPos pE0 vE ψE t = evaderPos pE0 1 ψE (vE * t) := by simp [evaderPos_def]

/-- Continuity of `t ↦ evaderPos pE0 vE ψE t`. -/
theorem continuous_evaderPos (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE : ℝ) :
    Continuous (evaderPos pE0 vE ψE) := by
  unfold evaderPos
  exact continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)

/-- First Cartesian velocity component of `evaderPos`: $\dot{x}_E(t) = v_E \cos \psi_E$. -/
theorem hasDerivAt_evaderPos_zero (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 0) (vE * Real.cos ψE) t := by
  have h0 : (fun s ↦ evaderPos pE0 vE ψE s 0) = fun s ↦ pE0 0 + vE * Real.cos ψE * s := by
    ext s; rw [evaderPos_apply_zero]; ring
  rw [h0]
  simpa using ((hasDerivAt_id t).const_mul (vE * Real.cos ψE)).const_add (pE0 0)

/-- Second Cartesian velocity component of `evaderPos`: $\dot{y}_E(t) = v_E \sin \psi_E$. -/
theorem hasDerivAt_evaderPos_one (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 1) (vE * Real.sin ψE) t := by
  have h1 : (fun s ↦ evaderPos pE0 vE ψE s 1) = fun s ↦ pE0 1 + vE * Real.sin ψE * s := by
    ext s; rw [evaderPos_apply_one]; ring
  rw [h1]
  simpa using ((hasDerivAt_id t).const_mul (vE * Real.sin ψE)).const_add (pE0 1)

/-- Planar vector ODE for `evaderPos`: $\dot{p}_E(t) = v_E (\cos \psi_E, \sin \psi_E)$. -/
theorem hasDerivAt_evaderPos (pE0 : EuclideanSpace ℝ (Fin 2)) (vE ψE t : ℝ) :
    HasDerivAt (evaderPos pE0 vE ψE) (vE • EuclideanGeometry.unitDir ψE) t := by
  refine hasDerivAt_euclideanFin2 ?_ ?_
  · simpa using hasDerivAt_evaderPos_zero pE0 vE ψE t
  · simpa using hasDerivAt_evaderPos_one pE0 vE ψE t

/-- Initial evader position $(r, 0)$ along the horizontal axis. -/
def evaderAxisInit (r : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint r 0

/-- Definitional unfolding of `evaderAxisInit`. -/
theorem evaderAxisInit_def (r : ℝ) : evaderAxisInit r = EuclideanGeometry.planarPoint r 0 := by
  rw [evaderAxisInit]

/-- First coordinate of `evaderAxisInit r` is `r`. -/
@[simp, grind =]
theorem evaderAxisInit_apply_zero (r : ℝ) : evaderAxisInit r 0 = r :=
  EuclideanGeometry.planarPoint_apply_zero r 0

/-- Second coordinate of `evaderAxisInit r` is `0`. -/
@[simp, grind =]
theorem evaderAxisInit_apply_one (r : ℝ) : evaderAxisInit r 1 = 0 :=
  EuclideanGeometry.planarPoint_apply_one r 0

/-- Euclidean norm of `evaderAxisInit r` equals `|r|`. -/
@[simp, grind =]
theorem norm_evaderAxisInit (r : ℝ) : ‖evaderAxisInit r‖ = |r| := by
  have hsq : ‖evaderAxisInit r‖ ^ 2 = |r| ^ 2 := by
    rw [norm_sq_fin2, evaderAxisInit_apply_zero, evaderAxisInit_apply_one, sq_abs]; ring
  nlinarith [norm_nonneg (evaderAxisInit r), abs_nonneg r]

/-- At `r = 0`, `evaderAxisInit 0 = 0`. -/
@[simp, grind =]
theorem evaderAxisInit_zero : evaderAxisInit 0 = 0 := by apply planar_ext <;> simp

/-- Forward ray distance from `pE0` along `unitDir ψE` to the circle of radius `R` centered at
the origin: $-\langle p_{E0}, u(\psi_E)\rangle + \sqrt{R^2 - \|p_{E0}\|^2 +
\langle p_{E0}, u(\psi_E)\rangle^2}$. -/
noncomputable def exitDist (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) : ℝ :=
  -⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ +
    Real.sqrt (R ^ 2 - ‖pE0‖ ^ 2 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ ^ 2)

/-- Definitional unfolding of `exitDist`. -/
theorem exitDist_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    exitDist pE0 R ψE = -⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ +
      Real.sqrt (R ^ 2 - ‖pE0‖ ^ 2 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ ^ 2) := by
  rw [exitDist]

/-- Time `exitDist pE0 R ψE / vE` at which the constant-heading evader reaches `containmentRing R`
when moving at speed `vE`. -/
noncomputable def exitTime (pE0 : EuclideanSpace ℝ (Fin 2)) (R vE ψE : ℝ) : ℝ :=
  exitDist pE0 R ψE / vE

/-- Definitional unfolding of `exitTime`. -/
theorem exitTime_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R vE ψE : ℝ) :
    exitTime pE0 R vE ψE = exitDist pE0 R ψE / vE := by rw [exitTime]

/-- Exit point $p_{E0} + d_{\mathrm{exit}} u(\psi_E)$ where the evader ray meets
`containmentRing R`. -/
noncomputable def exitPoint (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  pE0 + exitDist pE0 R ψE • EuclideanGeometry.unitDir ψE

/-- Definitional unfolding of `exitPoint`. -/
theorem exitPoint_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    exitPoint pE0 R ψE = pE0 + exitDist pE0 R ψE • EuclideanGeometry.unitDir ψE := by
  rw [exitPoint]

private lemma abs_inner_lt_sqrt_exit_discriminant {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (ψE : ℝ) :
    |⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ| <
      Real.sqrt (R ^ 2 - ‖pE0‖ ^ 2 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ ^ 2) := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hgap : 0 < R ^ 2 - ‖pE0‖ ^ 2 := by nlinarith [norm_nonneg pE0]
  set b := ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)

/-- For `‖pE0‖ < R`, the forward exit distance `exitDist pE0 R ψE` is strictly positive. -/
theorem exitDist_pos {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hp : ‖pE0‖ < R) (ψE : ℝ) :
    0 < exitDist pE0 R ψE := by
  have hlt := abs_inner_lt_sqrt_exit_discriminant hp ψE
  have hle : ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ ≤ |⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ| :=
    le_abs_self _
  rw [exitDist_def]; linarith

/-- Quadratic ray-sphere equation satisfied by `exitDist pE0 R ψE` whenever `‖pE0‖ < R`. -/
theorem exitDist_sq_eq {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hp : ‖pE0‖ < R) (ψE : ℝ) :
    exitDist pE0 R ψE ^ 2 + 2 * ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ * exitDist pE0 R ψE +
      (‖pE0‖ ^ 2 - R ^ 2) = 0 := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  set b := ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ
  have hdisc : 0 ≤ R ^ 2 - ‖pE0‖ ^ 2 + b ^ 2 := by nlinarith [norm_nonneg pE0, sq_nonneg b]
  set s := Real.sqrt (R ^ 2 - ‖pE0‖ ^ 2 + b ^ 2)
  have hs : s ^ 2 = R ^ 2 - ‖pE0‖ ^ 2 + b ^ 2 := Real.sq_sqrt hdisc
  have hd : exitDist pE0 R ψE = -b + s := rfl
  rw [hd]; linear_combination hs

private lemma norm_add_smul_unitDir_sq (pE0 : EuclideanSpace ℝ (Fin 2)) (s ψE : ℝ) :
    ‖pE0 + s • EuclideanGeometry.unitDir ψE‖ ^ 2 =
      ‖pE0‖ ^ 2 + 2 * ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ * s + s ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    EuclideanGeometry.norm_unitDir, mul_one, sq_abs]
  ring

/-- For `‖pE0‖ < R`, `exitPoint pE0 R ψE` has Euclidean norm `R`. -/
theorem norm_exitPoint {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hp : ‖pE0‖ < R) (ψE : ℝ) :
    ‖exitPoint pE0 R ψE‖ = R := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hsq : ‖exitPoint pE0 R ψE‖ ^ 2 = R ^ 2 := by
    rw [exitPoint_def, norm_add_smul_unitDir_sq]
    linear_combination exitDist_sq_eq hp ψE
  nlinarith [norm_nonneg (exitPoint pE0 R ψE)]

/-- For `‖pE0‖ < R`, `exitPoint pE0 R ψE` lies on `containmentRing R`. -/
theorem exitPoint_mem_containmentRing {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (ψE : ℝ) : exitPoint pE0 R ψE ∈ containmentRing R := by
  rw [mem_containmentRing_iff, norm_exitPoint hp]

/-- Upper triangle-inequality bound `exitDist pE0 R ψE ≤ R + ‖pE0‖` for `‖pE0‖ < R`. -/
theorem exitDist_le_add_norm {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (ψE : ℝ) : exitDist pE0 R ψE ≤ R + ‖pE0‖ := by
  have hd_nonneg : 0 ≤ exitDist pE0 R ψE := (exitDist_pos hp ψE).le
  have hdiff : exitDist pE0 R ψE • EuclideanGeometry.unitDir ψE = exitPoint pE0 R ψE - pE0 := by
    rw [exitPoint_def, add_sub_cancel_left]
  have hnorm : ‖exitDist pE0 R ψE • EuclideanGeometry.unitDir ψE‖ = exitDist pE0 R ψE := by
    rw [norm_smul, Real.norm_of_nonneg hd_nonneg, EuclideanGeometry.norm_unitDir, mul_one]
  calc
    exitDist pE0 R ψE = ‖exitPoint pE0 R ψE - pE0‖ := by rw [← hdiff, hnorm]
    _ ≤ ‖exitPoint pE0 R ψE‖ + ‖pE0‖ := norm_sub_le _ _
    _ = R + ‖pE0‖ := by rw [norm_exitPoint hp]

/-- Lower triangle-inequality bound `R - ‖pE0‖ ≤ exitDist pE0 R ψE` for `‖pE0‖ < R`. -/
theorem sub_norm_le_exitDist {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (ψE : ℝ) : R - ‖pE0‖ ≤ exitDist pE0 R ψE := by
  have hd_nonneg : 0 ≤ exitDist pE0 R ψE := (exitDist_pos hp ψE).le
  have hnorm : ‖exitDist pE0 R ψE • EuclideanGeometry.unitDir ψE‖ = exitDist pE0 R ψE := by
    rw [norm_smul, Real.norm_of_nonneg hd_nonneg, EuclideanGeometry.norm_unitDir, mul_one]
  have htri : R ≤ ‖pE0‖ + exitDist pE0 R ψE := by
    calc
      R = ‖exitPoint pE0 R ψE‖ := (norm_exitPoint hp ψE).symm
      _ = ‖pE0 + exitDist pE0 R ψE • EuclideanGeometry.unitDir ψE‖ := rfl
      _ ≤ ‖pE0‖ + ‖exitDist pE0 R ψE • EuclideanGeometry.unitDir ψE‖ := norm_add_le _ _
      _ = ‖pE0‖ + exitDist pE0 R ψE := by rw [hnorm]
  linarith

/-- For `vE ≠ 0`, the evader reaches `exitPoint pE0 R ψE` at time `exitTime pE0 R vE ψE`. -/
theorem evaderPos_exitTime (pE0 : EuclideanSpace ℝ (Fin 2)) (R : ℝ) {vE : ℝ}
    (hvE : vE ≠ 0) (ψE : ℝ) :
    evaderPos pE0 vE ψE (exitTime pE0 R vE ψE) = exitPoint pE0 R ψE := by
  rw [evaderPos_def, exitTime_def, exitPoint_def, mul_div_cancel₀ _ hvE]

/-- For `‖pE0‖ < R` and `0 < vE`, `exitTime pE0 R vE ψE` is strictly positive. -/
theorem exitTime_pos {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) (ψE : ℝ) : 0 < exitTime pE0 R vE ψE :=
  div_pos (exitDist_pos hp ψE) hvE

private lemma norm_evaderPos_sq_sub_sq {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (vE ψE t : ℝ) :
    ‖evaderPos pE0 vE ψE t‖ ^ 2 - R ^ 2 =
      (vE * t - exitDist pE0 R ψE) *
        (vE * t + exitDist pE0 R ψE + 2 * ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ) := by
  rw [evaderPos_def, norm_add_smul_unitDir_sq]
  linear_combination exitDist_sq_eq hp ψE

private lemma evaderPos_quad_factor_pos {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE t : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) (ht : 0 ≤ t) (ψE : ℝ) :
    0 < vE * t + exitDist pE0 R ψE + 2 * ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ := by
  have hlt := abs_inner_lt_sqrt_exit_discriminant hp ψE
  have hneg : -⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ ≤ |⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ| :=
    neg_le_abs _
  have hvt : 0 ≤ vE * t := mul_nonneg hvE.le ht
  rw [exitDist_def]; linarith

/-- For `‖pE0‖ < R`, `0 < vE`, and `0 ≤ t`, `evaderPos pE0 vE ψE t ∈ containmentInterior R` if and
only if `t < exitTime pE0 R vE ψE`. -/
theorem evaderPos_mem_containmentInterior_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE ψE t : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) (ht : 0 ≤ t) :
    evaderPos pE0 vE ψE t ∈ containmentInterior R ↔ t < exitTime pE0 R vE ψE := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hfac := evaderPos_quad_factor_pos hp hvE ht ψE
  have hid := norm_evaderPos_sq_sub_sq hp vE ψE t
  rw [mem_containmentInterior_iff, exitTime_def, lt_div_iff₀ hvE]
  constructor
  · intro hlt
    have hsq : ‖evaderPos pE0 vE ψE t‖ ^ 2 - R ^ 2 < 0 := by
      nlinarith [norm_nonneg (evaderPos pE0 vE ψE t)]
    rw [hid] at hsq
    have hsub : vE * t - exitDist pE0 R ψE < 0 := by
      by_contra hge; push Not at hge; linarith [mul_nonneg hge hfac.le]
    linarith [mul_comm vE t]
  · intro hlt
    have hsub : vE * t - exitDist pE0 R ψE < 0 := by linarith [mul_comm t vE]
    have hsq : ‖evaderPos pE0 vE ψE t‖ ^ 2 < R ^ 2 := by
      linarith [mul_neg_of_neg_of_pos hsub hfac]
    nlinarith [norm_nonneg (evaderPos pE0 vE ψE t)]

/-- For `‖pE0‖ < R`, `0 < vE`, and `0 ≤ t`, `evaderPos pE0 vE ψE t ∈ containmentRegion R` if and
only if `t ≤ exitTime pE0 R vE ψE`. -/
theorem evaderPos_mem_containmentRegion_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE ψE t : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) (ht : 0 ≤ t) :
    evaderPos pE0 vE ψE t ∈ containmentRegion R ↔ t ≤ exitTime pE0 R vE ψE := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hfac := evaderPos_quad_factor_pos hp hvE ht ψE
  have hid := norm_evaderPos_sq_sub_sq hp vE ψE t
  rw [mem_containmentRegion_iff, exitTime_def, le_div_iff₀ hvE]
  constructor
  · intro hle
    have hsq : ‖evaderPos pE0 vE ψE t‖ ^ 2 - R ^ 2 ≤ 0 := by
      nlinarith [norm_nonneg (evaderPos pE0 vE ψE t)]
    rw [hid] at hsq
    have hsub : vE * t - exitDist pE0 R ψE ≤ 0 := by
      by_contra hgt; push Not at hgt; linarith [mul_pos hgt hfac]
    linarith [mul_comm vE t]
  · intro hle
    have hsub : vE * t - exitDist pE0 R ψE ≤ 0 := by linarith [mul_comm t vE]
    have hsq : ‖evaderPos pE0 vE ψE t‖ ^ 2 ≤ R ^ 2 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hsub hfac.le]
    nlinarith [norm_nonneg (evaderPos pE0 vE ψE t)]

/-- For `‖pE0‖ < R`, `0 < vE`, and `0 ≤ t`, `evaderPos pE0 vE ψE t ∈ containmentRing R` if and only
if `t = exitTime pE0 R vE ψE`. -/
theorem evaderPos_mem_containmentRing_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE ψE t : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) (ht : 0 ≤ t) :
    evaderPos pE0 vE ψE t ∈ containmentRing R ↔ t = exitTime pE0 R vE ψE := by
  rw [mem_containmentRing_iff, le_antisymm_iff]
  have hreg := evaderPos_mem_containmentRegion_iff (ψE := ψE) hp hvE ht
  have hint := evaderPos_mem_containmentInterior_iff (ψE := ψE) hp hvE ht
  rw [mem_containmentRegion_iff] at hreg
  rw [mem_containmentInterior_iff] at hint
  constructor
  · rintro ⟨hle, hge⟩
    refine le_antisymm (hreg.mp hle) ?_
    by_contra hlt; push Not at hlt
    exact (not_lt_of_ge hge) (hint.mpr hlt)
  · rintro rfl
    rw [evaderPos_exitTime pE0 R hvE.ne' ψE, norm_exitPoint hp]
    exact ⟨le_rfl, le_rfl⟩

/-- Continuity of `ψE ↦ exitDist pE0 R ψE` when `‖pE0‖ < R`. -/
theorem continuous_exitDist {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hp : ‖pE0‖ < R) :
    Continuous (fun ψE ↦ exitDist pE0 R ψE) := by
  have _ := hp
  have hinner : Continuous (fun ψE ↦ ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ) :=
    continuous_const.inner continuous_unitDir
  unfold exitDist
  exact hinner.neg.add (Real.continuous_sqrt.comp (continuous_const.add (hinner.pow 2)))

/-- Continuity of `ψE ↦ exitTime pE0 R vE ψE` when `‖pE0‖ < R` and `0 < vE`. -/
theorem continuous_exitTime {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE : ℝ} (hp : ‖pE0‖ < R)
    (hvE : 0 < vE) :
    Continuous (fun ψE ↦ exitTime pE0 R vE ψE) := by
  have _ := hvE
  exact (continuous_exitDist hp).div_const vE

/-- Continuity of `ψE ↦ exitPoint pE0 R ψE` when `‖pE0‖ < R`. -/
theorem continuous_exitPoint {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hp : ‖pE0‖ < R) :
    Continuous (fun ψE ↦ exitPoint pE0 R ψE) :=
  continuous_const.add ((continuous_exitDist hp).smul continuous_unitDir)

/-- Closed-form specialization of `exitDist` for an initial position `evaderAxisInit r = (r, 0)` on
the horizontal axis: $-r \cos \psi_E + \sqrt{R^2 - r^2 \sin^2 \psi_E}$. -/
theorem exitDist_evaderAxisInit (r R ψE : ℝ) :
    exitDist (evaderAxisInit r) R ψE =
      -r * Real.cos ψE + Real.sqrt (R ^ 2 - r ^ 2 * Real.sin ψE ^ 2) := by
  have hinner : ⟪evaderAxisInit r, EuclideanGeometry.unitDir ψE⟫_ℝ = r * Real.cos ψE := by
    rw [inner_fin2]; simp
  have hrad : R ^ 2 - ‖evaderAxisInit r‖ ^ 2 + (r * Real.cos ψE) ^ 2 =
      R ^ 2 - r ^ 2 * Real.sin ψE ^ 2 := by
    rw [norm_evaderAxisInit, sq_abs]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq ψE
  rw [exitDist_def, hinner, hrad]; ring_nf

/-- Closed-form specialization of `exitTime` for `evaderAxisInit r = (r, 0)`. -/
theorem exitTime_evaderAxisInit (r R vE ψE : ℝ) :
    exitTime (evaderAxisInit r) R vE ψE =
      (-r * Real.cos ψE + Real.sqrt (R ^ 2 - r ^ 2 * Real.sin ψE ^ 2)) / vE := by
  rw [exitTime_def, exitDist_evaderAxisInit]

/-- First coordinate of `exitPoint` for arbitrary `pE0`. -/
@[simp, grind =]
theorem exitPoint_apply_zero (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    exitPoint pE0 R ψE 0 = pE0 0 + exitDist pE0 R ψE * Real.cos ψE := by
  simp [exitPoint_def]

/-- Second coordinate of `exitPoint` for arbitrary `pE0`. -/
@[simp, grind =]
theorem exitPoint_apply_one (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    exitPoint pE0 R ψE 1 = pE0 1 + exitDist pE0 R ψE * Real.sin ψE := by
  simp [exitPoint_def]

/-! ### Section 4: Circle Chord Angle and Capture Predicates -/

/-- Central angle $2 \arcsin \frac{c}{2 R}$ subtended by a chord of length `c` on a circle of
radius `R`. -/
noncomputable def chordOffsetAngle (R c : ℝ) : ℝ :=
  2 * Real.arcsin (c / (2 * R))

/-- Definitional unfolding of `chordOffsetAngle`. -/
theorem chordOffsetAngle_def (R c : ℝ) : chordOffsetAngle R c = 2 * Real.arcsin (c / (2 * R)) := by
  rw [chordOffsetAngle]

/-- Zero chord length subtends zero offset angle when `R ≠ 0`. -/
@[simp, grind =]
theorem chordOffsetAngle_zero {R : ℝ} (hR : R ≠ 0) : chordOffsetAngle R 0 = 0 := by
  have _ := hR
  simp [chordOffsetAngle_def]

/-- Nonnegativity of `chordOffsetAngle R c` for `0 < R` and `0 ≤ c ≤ 2 * R`. -/
theorem chordOffsetAngle_nonneg {R c : ℝ} (hR : 0 < R) (hc0 : 0 ≤ c) (hc2 : c ≤ 2 * R) :
    0 ≤ chordOffsetAngle R c := by
  have _ := hc2
  rw [chordOffsetAngle_def]
  have harc : 0 ≤ Real.arcsin (c / (2 * R)) :=
    Real.arcsin_nonneg.mpr (div_nonneg hc0 (by positivity))
  linarith

/-- Upper bound `chordOffsetAngle R c ≤ π` for `0 < R` and `0 ≤ c ≤ 2 * R`. -/
theorem chordOffsetAngle_le_pi {R c : ℝ} (hR : 0 < R) (hc0 : 0 ≤ c) (hc2 : c ≤ 2 * R) :
    chordOffsetAngle R c ≤ Real.pi := by
  have _ := hc0
  have harc : Real.arcsin (c / (2 * R)) ≤ Real.arcsin 1 :=
    Real.monotone_arcsin ((div_le_one (by positivity)).mpr hc2)
  rw [Real.arcsin_one] at harc
  rw [chordOffsetAngle_def]; linarith

/-- Strict monotonicity of `c ↦ chordOffsetAngle R c` on `[0, 2 * R]` for `0 < R`. -/
theorem strictMonoOn_chordOffsetAngle {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (chordOffsetAngle R) (Set.Icc 0 (2 * R)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h2R : 0 < 2 * R := by positivity
  have hm₁ : c₁ / (2 * R) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg hc₁.1 h2R.le], (div_le_one h2R).mpr hc₁.2⟩
  have hm₂ : c₂ / (2 * R) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg hc₂.1 h2R.le], (div_le_one h2R).mpr hc₂.2⟩
  have harc := Real.strictMonoOn_arcsin hm₁ hm₂ (div_lt_div_of_pos_right hlt h2R)
  rw [chordOffsetAngle_def, chordOffsetAngle_def]; linarith

/-- Euclidean chord-length identity on a circle of radius `R ≥ 0`:
`dist (R • unitDir θ₁) (R • unitDir θ₂) = 2 * R * |sin ((θ₁ - θ₂) / 2)|`. -/
theorem dist_smul_unitDir {R : ℝ} (hR : 0 ≤ R) (θ₁ θ₂ : ℝ) :
    dist (R • EuclideanGeometry.unitDir θ₁) (R • EuclideanGeometry.unitDir θ₂) =
      2 * R * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hunit_sq : ‖EuclideanGeometry.unitDir θ₁ - EuclideanGeometry.unitDir θ₂‖ ^ 2 =
      (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
    have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have htwo : θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) := by ring
      conv_lhs => rw [htwo, Real.cos_two_mul']
      linear_combination Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
    rw [norm_sub_sq_real, EuclideanGeometry.norm_unitDir, EuclideanGeometry.norm_unitDir,
      EuclideanGeometry.inner_unitDir_unitDir, hcos, mul_pow, sq_abs]
    ring
  have hunit : ‖EuclideanGeometry.unitDir θ₁ - EuclideanGeometry.unitDir θ₂‖ =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
    nlinarith [norm_nonneg (EuclideanGeometry.unitDir θ₁ - EuclideanGeometry.unitDir θ₂),
      abs_nonneg (Real.sin ((θ₁ - θ₂) / 2))]
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR, hunit]; ring

/-- Shifting an angle on the circle of radius `R > 0` by `-a * chordOffsetAngle R c` with
`0 ≤ c ≤ 2 * R` and `a ^ 2 = 1` produces a chord of exact Euclidean length `c`. -/
theorem dist_smul_unitDir_sub_chordOffsetAngle {R c a : ℝ} (hR : 0 < R) (hc0 : 0 ≤ c)
    (hc : c ≤ 2 * R) (ha : a ^ 2 = 1) (θ : ℝ) :
    dist (R • EuclideanGeometry.unitDir (θ - a * chordOffsetAngle R c))
      (R • EuclideanGeometry.unitDir θ) = c := by
  have h2R : 0 < 2 * R := by positivity
  have hdiv0 : 0 ≤ c / (2 * R) := div_nonneg hc0 h2R.le
  have hdiv1 : c / (2 * R) ≤ 1 := (div_le_one h2R).mpr hc
  rw [dist_smul_unitDir hR.le]
  have hang : (θ - a * chordOffsetAngle R c - θ) / 2 = -a * Real.arcsin (c / (2 * R)) := by
    rw [chordOffsetAngle_def]; ring
  rw [hang]
  have habs : |Real.sin (-a * Real.arcsin (c / (2 * R)))| = c / (2 * R) := by
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
      simp [Real.sin_arcsin (by linarith) hdiv1, abs_of_nonneg hdiv0]
  rw [habs]; field_simp [hR.ne']

/-- Euclidean line-of-sight distance $R_{PE} = \|p_E - p_P\|$ between pursuer `pP` and evader
`pE`. -/
noncomputable def losDist (pP pE : EuclideanSpace ℝ (Fin 2)) : ℝ := dist pE pP

/-- Definitional unfolding of `losDist`. -/
theorem losDist_def (pP pE : EuclideanSpace ℝ (Fin 2)) : losDist pP pE = dist pE pP := by
  rw [losDist]

/-- Nonnegativity of `losDist pP pE`. -/
theorem losDist_nonneg (pP pE : EuclideanSpace ℝ (Fin 2)) : 0 ≤ losDist pP pE := dist_nonneg

/-- At coinciding positions, `losDist p p = 0`. -/
@[simp, grind =]
theorem losDist_self (p : EuclideanSpace ℝ (Fin 2)) : losDist p p = 0 := dist_self p

/-- `losDist pP pE = 0` holds if and only if `pE = pP`. -/
theorem losDist_eq_zero_iff {pP pE : EuclideanSpace ℝ (Fin 2)} : losDist pP pE = 0 ↔ pE = pP :=
  dist_eq_zero

/-- Capture at time `t`: `t` lies in `[0, exitTime pE0 R vE ψE]` and the line-of-sight distance
between pursuer and evader is at most `ρ`. -/
def CapturesAt (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE θP0 t : ℝ) : Prop :=
  t ∈ Set.Icc 0 (exitTime pE0 R vE ψE) ∧
    losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≤ ρ

/-- Definitional unfolding of `CapturesAt`. -/
theorem capturesAt_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE θP0 t : ℝ) :
    CapturesAt pE0 R ρ vP vE a ψE θP0 t =
      (t ∈ Set.Icc 0 (exitTime pE0 R vE ψE) ∧
        losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≤ ρ) := by rw [CapturesAt]

/-- Characterization of `CapturesAt` in terms of `Set.Icc` and `losDist`. -/
@[grind =]
theorem capturesAt_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE θP0 t : ℝ} :
    CapturesAt pE0 R ρ vP vE a ψE θP0 t ↔
      t ∈ Set.Icc 0 (exitTime pE0 R vE ψE) ∧
        losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≤ ρ := by
  rw [capturesAt_def]

/-- Characterization of `CapturesAt` via membership in `captureZone`. -/
theorem capturesAt_iff_mem_captureZone {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 t : ℝ} :
    CapturesAt pE0 R ρ vP vE a ψE θP0 t ↔
      t ∈ Set.Icc 0 (exitTime pE0 R vE ψE) ∧
        evaderPos pE0 vE ψE t ∈ captureZone (pursuerPos R vP a θP0 t) ρ := by
  rw [capturesAt_def, captureZone_def]; rfl

/-- Time-rescaling equivalence for `CapturesAt` when `R ≠ 0` and `0 < vE`. -/
theorem capturesAt_iff_normalized {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE θP0 t : ℝ}
    (hR : R ≠ 0) (hvE : 0 < vE) :
    CapturesAt pE0 R ρ vP vE a ψE θP0 t ↔
      CapturesAt pE0 R ρ (speedRatio vP vE) 1 a ψE θP0 (vE * t) := by
  rw [capturesAt_iff, capturesAt_iff, Set.mem_Icc, Set.mem_Icc, exitTime_def, exitTime_def,
    div_one, pursuerPos_normalized hR hvE.ne', ← evaderPos_normalized]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨ht0, hte⟩
    exact ⟨mul_nonneg hvE.le ht0, by rwa [le_div_iff₀ hvE, mul_comm] at hte⟩
  · rintro ⟨ht0, hte⟩
    exact ⟨nonneg_of_mul_nonneg_right ht0 hvE, by rwa [le_div_iff₀ hvE, mul_comm]⟩

/-- Capture before escape: there exists a time `t ∈ [0, exitTime pE0 R vE ψE]` at which the
pursuer captures the evader. -/
def CapturesBeforeEscape (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE θP0 : ℝ) : Prop :=
  ∃ t, CapturesAt pE0 R ρ vP vE a ψE θP0 t

/-- Definitional unfolding of `CapturesBeforeEscape`. -/
theorem capturesBeforeEscape_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE θP0 : ℝ) :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 = ∃ t, CapturesAt pE0 R ρ vP vE a ψE θP0 t := by
  rw [CapturesBeforeEscape]

/-- Characterization of `CapturesBeforeEscape`. -/
theorem capturesBeforeEscape_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE θP0 : ℝ} :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 ↔ ∃ t, CapturesAt pE0 R ρ vP vE a ψE θP0 t := by
  rw [capturesBeforeEscape_def]

/-- Speed-normalization equivalence: for `R ≠ 0` and `0 < vE`, capture before escape with speeds
`(vP, vE)` is equivalent to capture before escape with normalized speeds `(speedRatio vP vE, 1)`. -/
theorem capturesBeforeEscape_iff_normalized {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 : ℝ} (hR : R ≠ 0) (hvE : 0 < vE) :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 ↔
      CapturesBeforeEscape pE0 R ρ (speedRatio vP vE) 1 a ψE θP0 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨vE * t, (capturesAt_iff_normalized hR hvE).mp ht⟩
  · rintro ⟨s, hs⟩
    refine ⟨s / vE, (capturesAt_iff_normalized hR hvE).mpr ?_⟩
    rwa [mul_div_cancel₀ s hvE.ne']

/-! ### Section 5: Relative Polar Coordinates and State-Space ODEs -/

/-- Coordinate square-root formula for `losDist pP pE`:
$\sqrt{(x_E - x_P)^2 + (y_E - y_P)^2}$. -/
theorem losDist_eq_sqrt (pP pE : EuclideanSpace ℝ (Fin 2)) :
    losDist pP pE = Real.sqrt ((pE 0 - pP 0) ^ 2 + (pE 1 - pP 1) ^ 2) := by
  rw [losDist_def, ← Real.sqrt_sq dist_nonneg, EuclideanGeometry.dist_sq_eq]

/-- Four-quadrant line-of-sight angle $\lambda = \mathrm{arctan2}(y_E - y_P, x_E - x_P) \in
(-\pi, \pi]$ from pursuer `pP` to evader `pE`. -/
noncomputable def losAngle (pP pE : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan2 (pE 1 - pP 1) (pE 0 - pP 0)

/-- Definitional unfolding of `losAngle`. -/
theorem losAngle_def (pP pE : EuclideanSpace ℝ (Fin 2)) :
    losAngle pP pE = Real.arctan2 (pE 1 - pP 1) (pE 0 - pP 0) := by rw [losAngle]

/-- Values of `losAngle pP pE` lie in `(-π, π]`. -/
theorem losAngle_mem_Ioc (pP pE : EuclideanSpace ℝ (Fin 2)) :
    losAngle pP pE ∈ Set.Ioc (-Real.pi) Real.pi :=
  Real.arctan2_mem_Ioc _ _

/-- Exact polar decomposition of the relative displacement vector:
`pE - pP = losDist pP pE • unitDir (losAngle pP pE)`. -/
theorem sub_eq_losDist_smul_unitDir_losAngle (pP pE : EuclideanSpace ℝ (Fin 2)) :
    pE - pP = losDist pP pE • EuclideanGeometry.unitDir (losAngle pP pE) := by
  apply planar_ext
  · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_zero,
      losDist_eq_sqrt, losAngle_def, Real.norm_mul_cos_arctan2]
  · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_one,
      losDist_eq_sqrt, losAngle_def, Real.norm_mul_sin_arctan2]

/-- On the open right half-plane `pP 0 < pE 0`, `losAngle pP pE` reduces to
`Real.arctan ((pE 1 - pP 1) / (pE 0 - pP 0))`. -/
theorem losAngle_eq_arctan_of_lt {pP pE : EuclideanSpace ℝ (Fin 2)} (h : pP 0 < pE 0) :
    losAngle pP pE = Real.arctan ((pE 1 - pP 1) / (pE 0 - pP 0)) :=
  Real.arctan2_of_pos (sub_pos.mpr h)

/-- Angle $\phi_E = \psi_E - \lambda$ between the evader velocity direction and the line of
sight. -/
def evaderRelAngle (ψE lam : ℝ) : ℝ := ψE - lam

/-- Definitional unfolding of `evaderRelAngle`. -/
theorem evaderRelAngle_def (ψE lam : ℝ) : evaderRelAngle ψE lam = ψE - lam := by
  rw [evaderRelAngle]

/-- When `ψE = lam`, `evaderRelAngle lam lam = 0`. -/
@[simp, grind =]
theorem evaderRelAngle_self (lam : ℝ) : evaderRelAngle lam lam = 0 := sub_self lam

/-- Angle $\sigma_P = \psi_P - \lambda$ between the pursuer velocity direction and the line of
sight. -/
def pursuerRelAngle (ψP lam : ℝ) : ℝ := ψP - lam

/-- Definitional unfolding of `pursuerRelAngle`. -/
theorem pursuerRelAngle_def (ψP lam : ℝ) : pursuerRelAngle ψP lam = ψP - lam := by
  rw [pursuerRelAngle]

/-- When `ψP = lam`, `pursuerRelAngle lam lam = 0`. -/
@[simp, grind =]
theorem pursuerRelAngle_self (lam : ℝ) : pursuerRelAngle lam lam = 0 := sub_self lam

/-- Line-of-sight distance rate for any polar angle `lam` satisfying
`evaderPos pE0 vE ψE t - pursuerPos R vP a θP0 t = losDist ... • unitDir lam` when `R ≠ 0`,
`a ^ 2 = 1`, and `losDist ... ≠ 0`. -/
theorem hasDerivAt_losDist_of_polar {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE θP0 t lam : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0)
    (hpolar : evaderPos pE0 vE ψE t - pursuerPos R vP a θP0 t =
      losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) •
        EuclideanGeometry.unitDir lam) :
    HasDerivAt (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s))
      (vE * Real.cos (evaderRelAngle ψE lam) -
        vP * Real.cos (pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a) lam)) t := by
  set pP := pursuerPos R vP a θP0
  set pE := evaderPos pE0 vE ψE
  set ψP := pursuerHeading (pursuerAngle R vP a θP0 t) a
  set r := losDist (pP t) (pE t)
  have hdx : HasDerivAt (fun s ↦ pE s 0 - pP s 0) (vE * Real.cos ψE - vP * Real.cos ψP) t :=
    (hasDerivAt_evaderPos_zero pE0 vE ψE t).sub (hasDerivAt_pursuerPos_zero hR ha)
  have hdy : HasDerivAt (fun s ↦ pE s 1 - pP s 1) (vE * Real.sin ψE - vP * Real.sin ψP) t :=
    (hasDerivAt_evaderPos_one pE0 vE ψE t).sub (hasDerivAt_pursuerPos_one hR ha)
  have hsq : HasDerivAt (fun s ↦ (pE s 0 - pP s 0) ^ 2 + (pE s 1 - pP s 1) ^ 2)
      (2 * (pE t 0 - pP t 0) * (vE * Real.cos ψE - vP * Real.cos ψP) +
        2 * (pE t 1 - pP t 1) * (vE * Real.sin ψE - vP * Real.sin ψP)) t := by
    convert (hdx.pow 2).add (hdy.pow 2) using 1; ring
  have hrad_eq : (pE t 0 - pP t 0) ^ 2 + (pE t 1 - pP t 1) ^ 2 = r ^ 2 :=
    (EuclideanGeometry.dist_sq_eq (pE t) (pP t)).symm
  have hrad_ne : (pE t 0 - pP t 0) ^ 2 + (pE t 1 - pP t 1) ^ 2 ≠ 0 := by
    rw [hrad_eq]; exact pow_ne_zero 2 hne
  have hsqrt := hsq.sqrt hrad_ne
  have hfun : (fun s ↦ losDist (pP s) (pE s)) =
      fun s ↦ Real.sqrt ((pE s 0 - pP s 0) ^ 2 + (pE s 1 - pP s 1) ^ 2) :=
    funext fun s ↦ losDist_eq_sqrt (pP s) (pE s)
  rw [hfun]
  have hx0 : pE t 0 - pP t 0 = r * Real.cos lam := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpolar
  have hy0 : pE t 1 - pP t 1 = r * Real.sin lam := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpolar
  have hsqrt_r : Real.sqrt ((pE t 0 - pP t 0) ^ 2 + (pE t 1 - pP t 1) ^ 2) = r :=
    (losDist_eq_sqrt (pP t) (pE t)).symm
  have hval : (2 * (pE t 0 - pP t 0) * (vE * Real.cos ψE - vP * Real.cos ψP) +
      2 * (pE t 1 - pP t 1) * (vE * Real.sin ψE - vP * Real.sin ψP)) /
      (2 * Real.sqrt ((pE t 0 - pP t 0) ^ 2 + (pE t 1 - pP t 1) ^ 2)) =
      vE * Real.cos (evaderRelAngle ψE lam) - vP * Real.cos (pursuerRelAngle ψP lam) := by
    rw [hsqrt_r, hx0, hy0, evaderRelAngle_def, pursuerRelAngle_def, Real.cos_sub, Real.cos_sub]
    field_simp [hne]; ring
  rwa [hval] at hsqrt

/-- Line-of-sight distance rate $\dot{R}_{PE} = v_E \cos \phi_E - v_P \cos \sigma_P$ valid at
every non-collocated state (`losDist ≠ 0`), including across the negative horizontal ray. -/
theorem hasDerivAt_losDist {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE a ψE θP0 t : ℝ}
    (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0) :
    HasDerivAt (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s))
      (vE * Real.cos (evaderRelAngle ψE
          (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t))) -
        vP * Real.cos (pursuerRelAngle
          (pursuerHeading (pursuerAngle R vP a θP0 t) a)
          (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)))) t :=
  hasDerivAt_losDist_of_polar hR ha hne (sub_eq_losDist_smul_unitDir_losAngle _ _)

/-- Angular rate $\dot{\lambda} = (v_E \sin \phi_E - v_P \sin \sigma_P) / R_{PE}$ of the line of
sight. -/
noncomputable def losAngleRate (rPE vP vE ϕE σP : ℝ) : ℝ :=
  (vE * Real.sin ϕE - vP * Real.sin σP) / rPE

/-- Definitional unfolding of `losAngleRate`. -/
theorem losAngleRate_def (rPE vP vE ϕE σP : ℝ) :
    losAngleRate rPE vP vE ϕE σP = (vE * Real.sin ϕE - vP * Real.sin σP) / rPE := by
  rw [losAngleRate]

/-- Four-component relative polar state vector $[R_{PE}(t), \theta_P(t), \phi_E(t), \sigma_P(t)]^T$
associated with a line-of-sight angle trajectory `lam : ℝ → ℝ`. -/
noncomputable def relativePolarState (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t),
    pursuerAngle R vP a θP0 t,
    evaderRelAngle ψE (lam t),
    pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a) (lam t)]

/-- Definitional unfolding of `relativePolarState`. -/
theorem relativePolarState_def (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    relativePolarState R vP a θP0 pE0 vE ψE lam t =
      ![losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t),
        pursuerAngle R vP a θP0 t,
        evaderRelAngle ψE (lam t),
        pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a) (lam t)] := by
  rw [relativePolarState]

/-- Component `0` of `relativePolarState` is `losDist`. -/
@[simp, grind =]
theorem relativePolarState_apply_zero (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    relativePolarState R vP a θP0 pE0 vE ψE lam t 0 =
      losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) := by
  rw [relativePolarState_def]; rfl

/-- Component `1` of `relativePolarState` is `pursuerAngle`. -/
@[simp, grind =]
theorem relativePolarState_apply_one (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    relativePolarState R vP a θP0 pE0 vE ψE lam t 1 = pursuerAngle R vP a θP0 t := by
  rw [relativePolarState_def]; rfl

/-- Component `2` of `relativePolarState` is `evaderRelAngle`. -/
@[simp, grind =]
theorem relativePolarState_apply_two (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    relativePolarState R vP a θP0 pE0 vE ψE lam t 2 = evaderRelAngle ψE (lam t) := by
  rw [relativePolarState_def]; rfl

/-- Component `3` of `relativePolarState` is `pursuerRelAngle`. -/
@[simp, grind =]
theorem relativePolarState_apply_three (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    relativePolarState R vP a θP0 pE0 vE ψE lam t 3 =
      pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a) (lam t) := by
  rw [relativePolarState_def]; rfl

/-- Algebraic redundancy relation among the components of `relativePolarState`:
$\sigma_P - \phi_E = \theta_P + a \frac{\pi}{2} - \psi_E$. -/
theorem relativePolarState_redundancy (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    relativePolarState R vP a θP0 pE0 vE ψE lam t 3 -
      relativePolarState R vP a θP0 pE0 vE ψE lam t 2 =
      relativePolarState R vP a θP0 pE0 vE ψE lam t 1 + a * (Real.pi / 2) - ψE := by
  simp only [relativePolarState_apply_three, relativePolarState_apply_two,
    relativePolarState_apply_one, pursuerRelAngle_def, evaderRelAngle_def, pursuerHeading_def]
  ring

/-- Right-hand side vector field of the four-state relative polar differential system:
$[v_E \cos x_2 - v_P \cos x_3, (a / R) v_P, -\dot{\lambda}, (a / R) v_P - \dot{\lambda}]^T$. -/
noncomputable def relativePolarRHS (R vP vE a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![vE * Real.cos (x 2) - vP * Real.cos (x 3),
    (a / R) * vP,
    -losAngleRate (x 0) vP vE (x 2) (x 3),
    (a / R) * vP - losAngleRate (x 0) vP vE (x 2) (x 3)]

/-- Definitional unfolding of `relativePolarRHS`. -/
theorem relativePolarRHS_def (R vP vE a : ℝ) (x : Fin 4 → ℝ) :
    relativePolarRHS R vP vE a x =
      ![vE * Real.cos (x 2) - vP * Real.cos (x 3),
        (a / R) * vP,
        -losAngleRate (x 0) vP vE (x 2) (x 3),
        (a / R) * vP - losAngleRate (x 0) vP vE (x 2) (x 3)] := by rw [relativePolarRHS]

/-- Component `0` of `relativePolarRHS`. -/
@[simp, grind =]
theorem relativePolarRHS_apply_zero (R vP vE a : ℝ) (x : Fin 4 → ℝ) :
    relativePolarRHS R vP vE a x 0 = vE * Real.cos (x 2) - vP * Real.cos (x 3) := by
  rw [relativePolarRHS_def]; rfl

/-- Component `1` of `relativePolarRHS`. -/
@[simp, grind =]
theorem relativePolarRHS_apply_one (R vP vE a : ℝ) (x : Fin 4 → ℝ) :
    relativePolarRHS R vP vE a x 1 = (a / R) * vP := by rw [relativePolarRHS_def]; rfl

/-- Component `2` of `relativePolarRHS`. -/
@[simp, grind =]
theorem relativePolarRHS_apply_two (R vP vE a : ℝ) (x : Fin 4 → ℝ) :
    relativePolarRHS R vP vE a x 2 = -losAngleRate (x 0) vP vE (x 2) (x 3) := by
  rw [relativePolarRHS_def]; rfl

/-- Component `3` of `relativePolarRHS`. -/
@[simp, grind =]
theorem relativePolarRHS_apply_three (R vP vE a : ℝ) (x : Fin 4 → ℝ) :
    relativePolarRHS R vP vE a x 3 = (a / R) * vP - losAngleRate (x 0) vP vE (x 2) (x 3) := by
  rw [relativePolarRHS_def]; rfl

/-- Universal angular rate theorem: any polar angle lift `lam : ℝ → ℝ` differentiable at `t` that
locally represents `evaderPos - pursuerPos = losDist • unitDir (lam s)` around `t` with
`losDist ≠ 0` has derivative `losAngleRate` at `t` (including along the negative horizontal
ray). -/
theorem hasDerivAt_polarLift {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE a ψE θP0 t : ℝ}
    {lam : ℝ → ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0)
    (hdiff : DifferentiableAt ℝ lam t)
    (hlift : ∀ᶠ s in 𝓝 t,
      evaderPos pE0 vE ψE s - pursuerPos R vP a θP0 s =
        losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) •
          EuclideanGeometry.unitDir (lam s)) :
    HasDerivAt lam
      (losAngleRate (losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)) vP vE
        (evaderRelAngle ψE (lam t))
        (pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a) (lam t))) t := by
  set pP := pursuerPos R vP a θP0
  set pE := evaderPos pE0 vE ψE
  set ψP := pursuerHeading (pursuerAngle R vP a θP0 t) a
  set r := fun s ↦ losDist (pP s) (pE s)
  set r' := vE * Real.cos (evaderRelAngle ψE (lam t)) - vP * Real.cos (pursuerRelAngle ψP (lam t))
  set dlam := deriv lam t
  have hlam : HasDerivAt lam dlam t := hdiff.hasDerivAt
  have hr : HasDerivAt r r' t := hasDerivAt_losDist_of_polar hR ha hne hlift.self_of_nhds
  have hcos : HasDerivAt (fun s ↦ Real.cos (lam s)) (-Real.sin (lam t) * dlam) t :=
    (Real.hasDerivAt_cos (lam t)).comp t hlam
  have hsin : HasDerivAt (fun s ↦ Real.sin (lam s)) (Real.cos (lam t) * dlam) t :=
    (Real.hasDerivAt_sin (lam t)).comp t hlam
  have hrcos : HasDerivAt (fun s ↦ r s * Real.cos (lam s))
      (r' * Real.cos (lam t) + r t * (-Real.sin (lam t) * dlam)) t := hr.mul hcos
  have hrsin : HasDerivAt (fun s ↦ r s * Real.sin (lam s))
      (r' * Real.sin (lam t) + r t * (Real.cos (lam t) * dlam)) t := hr.mul hsin
  have hdx_ev : (fun s ↦ pE s 0 - pP s 0) =ᶠ[𝓝 t] fun s ↦ r s * Real.cos (lam s) :=
    hlift.mono fun s hs ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs
  have hdy_ev : (fun s ↦ pE s 1 - pP s 1) =ᶠ[𝓝 t] fun s ↦ r s * Real.sin (lam s) :=
    hlift.mono fun s hs ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
  have hdx : HasDerivAt (fun s ↦ pE s 0 - pP s 0) (vE * Real.cos ψE - vP * Real.cos ψP) t :=
    (hasDerivAt_evaderPos_zero pE0 vE ψE t).sub (hasDerivAt_pursuerPos_zero hR ha)
  have hdy : HasDerivAt (fun s ↦ pE s 1 - pP s 1) (vE * Real.sin ψE - vP * Real.sin ψP) t :=
    (hasDerivAt_evaderPos_one pE0 vE ψE t).sub (hasDerivAt_pursuerPos_one hR ha)
  have eqx : vE * Real.cos ψE - vP * Real.cos ψP =
      r' * Real.cos (lam t) + r t * (-Real.sin (lam t) * dlam) :=
    hdx.unique (hrcos.congr_of_eventuallyEq hdx_ev)
  have eqy : vE * Real.sin ψE - vP * Real.sin ψP =
      r' * Real.sin (lam t) + r t * (Real.cos (lam t) * dlam) :=
    hdy.unique (hrsin.congr_of_eventuallyEq hdy_ev)
  have hlin : r t * dlam =
      vE * Real.sin (evaderRelAngle ψE (lam t)) -
        vP * Real.sin (pursuerRelAngle ψP (lam t)) := by
    have hcs := Real.cos_sq_add_sin_sq (lam t)
    rw [evaderRelAngle_def, pursuerRelAngle_def, Real.sin_sub, Real.sin_sub]
    linear_combination -Real.cos (lam t) * eqy + Real.sin (lam t) * eqx - r t * dlam * hcs
  have hdlam_eq : dlam = losAngleRate (r t) vP vE (evaderRelAngle ψE (lam t))
      (pursuerRelAngle ψP (lam t)) := by
    rw [losAngleRate_def, eq_div_iff hne, mul_comm, hlin]
  rwa [← hdlam_eq]

/-- Time derivative of `evaderRelAngle ψE (lam s)` for any differentiable polar lift `lam`. -/
theorem hasDerivAt_evaderRelAngle_polarLift {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE θP0 t : ℝ} {lam : ℝ → ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0)
    (hdiff : DifferentiableAt ℝ lam t)
    (hlift : ∀ᶠ s in 𝓝 t,
      evaderPos pE0 vE ψE s - pursuerPos R vP a θP0 s =
        losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) •
          EuclideanGeometry.unitDir (lam s)) :
    HasDerivAt (fun s ↦ evaderRelAngle ψE (lam s))
      (-losAngleRate (losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)) vP vE
        (evaderRelAngle ψE (lam t))
        (pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a) (lam t))) t := by
  have hd := (hasDerivAt_polarLift hR ha hne hdiff hlift).const_sub ψE
  exact hd

/-- Time derivative of `pursuerRelAngle (pursuerHeading (pursuerAngle ...) a) (lam s)` for any
differentiable polar lift `lam`. -/
theorem hasDerivAt_pursuerRelAngle_polarLift {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE θP0 t : ℝ} {lam : ℝ → ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0)
    (hdiff : DifferentiableAt ℝ lam t)
    (hlift : ∀ᶠ s in 𝓝 t,
      evaderPos pE0 vE ψE s - pursuerPos R vP a θP0 s =
        losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) •
          EuclideanGeometry.unitDir (lam s)) :
    HasDerivAt
      (fun s ↦ pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 s) a) (lam s))
      (a * (vP / R) -
        losAngleRate (losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)) vP vE
          (evaderRelAngle ψE (lam t))
          (pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a) (lam t))) t := by
  have hhead : HasDerivAt (fun s ↦ pursuerHeading (pursuerAngle R vP a θP0 s) a)
      (a * (vP / R)) t := by
    unfold pursuerHeading
    exact (hasDerivAt_pursuerAngle R vP a θP0 t).add_const (a * (Real.pi / 2))
  exact hhead.sub (hasDerivAt_polarLift hR ha hne hdiff hlift)

/-- Universal four-state relative polar ODE system `ẋ = relativePolarRHS R vP vE a x` for any
differentiable polar lift `lam : ℝ → ℝ` (valid across the negative horizontal ray as well). -/
theorem hasDerivAt_relativePolarState {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE θP0 t : ℝ} {lam : ℝ → ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0)
    (hdiff : DifferentiableAt ℝ lam t)
    (hlift : ∀ᶠ s in 𝓝 t,
      evaderPos pE0 vE ψE s - pursuerPos R vP a θP0 s =
        losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) •
          EuclideanGeometry.unitDir (lam s)) :
    HasDerivAt (relativePolarState R vP a θP0 pE0 vE ψE lam)
      (relativePolarRHS R vP vE a (relativePolarState R vP a θP0 pE0 vE ψE lam t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_losDist_of_polar hR ha hne hlift.self_of_nhds
  · have hd := hasDerivAt_pursuerAngle R vP a θP0 t
    have heq : a * (vP / R) = (a / R) * vP := by ring
    simpa [heq] using hd
  · simpa using hasDerivAt_evaderRelAngle_polarLift hR ha hne hdiff hlift
  · have hd := hasDerivAt_pursuerRelAngle_polarLift hR ha hne hdiff hlift
    have heq : a * (vP / R) = (a / R) * vP := by ring
    simpa [heq] using hd

/-- Coordinate characterization of membership of the complex relative displacement
`(pE 0 - pP 0 : ℂ) + (pE 1 - pP 1 : ℂ) * I` in `Complex.slitPlane`. -/
theorem mem_slitPlane_los_iff (pP pE : EuclideanSpace ℝ (Fin 2)) :
    ((pE 0 - pP 0 : ℂ) + (pE 1 - pP 1 : ℂ) * Complex.I ∈ Complex.slitPlane) ↔
      pP 0 < pE 0 ∨ pE 1 ≠ pP 1 := by
  rw [Complex.mem_slitPlane_iff]
  simp [sub_pos, sub_ne_zero]

private lemma losDist_ne_zero_of_slitPlane {pP pE : EuclideanSpace ℝ (Fin 2)}
    (hslit : (pE 0 - pP 0 : ℂ) + (pE 1 - pP 1 : ℂ) * Complex.I ∈ Complex.slitPlane) :
    losDist pP pE ≠ 0 := by
  intro hzero
  have heq : pE = pP := losDist_eq_zero_iff.mp hzero
  rw [heq] at hslit
  exact Complex.slitPlane_ne_zero hslit (by simp)

private lemma differentiableAt_losAngle_of_slitPlane {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hslit : (evaderPos pE0 vE ψE t 0 - pursuerPos R vP a θP0 t 0 : ℂ) +
      (evaderPos pE0 vE ψE t 1 - pursuerPos R vP a θP0 t 1 : ℂ) * Complex.I ∈
        Complex.slitPlane) :
    DifferentiableAt ℝ
      (fun s ↦ losAngle (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) t := by
  have hdx : HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 0 - pursuerPos R vP a θP0 s 0)
      (vE * Real.cos ψE -
        vP * Real.cos (pursuerHeading (pursuerAngle R vP a θP0 t) a)) t :=
    (hasDerivAt_evaderPos_zero pE0 vE ψE t).sub (hasDerivAt_pursuerPos_zero hR ha)
  have hdy : HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 1 - pursuerPos R vP a θP0 s 1)
      (vE * Real.sin ψE -
        vP * Real.sin (pursuerHeading (pursuerAngle R vP a θP0 t) a)) t :=
    (hasDerivAt_evaderPos_one pE0 vE ψE t).sub (hasDerivAt_pursuerPos_one hR ha)
  let z : ℝ → ℂ := fun s ↦
    ((evaderPos pE0 vE ψE s 0 - pursuerPos R vP a θP0 s 0 : ℝ) : ℂ) +
      ((evaderPos pE0 vE ψE s 1 - pursuerPos R vP a θP0 s 1 : ℝ) : ℂ) * Complex.I
  have hz_eq : ((fun s ↦ ((evaderPos pE0 vE ψE s 0 - pursuerPos R vP a θP0 s 0 : ℝ) : ℂ)) +
      fun s ↦ ((evaderPos pE0 vE ψE s 1 - pursuerPos R vP a θP0 s 1 : ℝ) : ℂ) * Complex.I) = z :=
    rfl
  have hz : HasDerivAt z
      (((vE * Real.cos ψE -
          vP * Real.cos (pursuerHeading (pursuerAngle R vP a θP0 t) a) : ℝ) : ℂ) +
        ((vE * Real.sin ψE -
          vP * Real.sin (pursuerHeading (pursuerAngle R vP a θP0 t) a) : ℝ) : ℂ) *
          Complex.I) t := by
    rw [← hz_eq]
    exact hdx.ofReal_comp.add (hdy.ofReal_comp.mul_const Complex.I)
  have hslit' : z t ∈ Complex.slitPlane := by simpa [z] using hslit
  have hlog := hz.clog_real hslit'
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hfun : (fun s ↦ losAngle (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) =
      Complex.imCLM ∘ fun s ↦ Complex.log (z s) := by
    ext s
    change Real.arctan2 _ _ = (Complex.log (z s)).im
    rw [Complex.log_im, Real.arctan2_def]
  rw [hfun]
  exact him.differentiableAt

/-- Direct time derivative of `losAngle` on `Complex.slitPlane`:
$\dot{\lambda} = (v_E \sin \phi_E - v_P \sin \sigma_P) / R_{PE}$. -/
theorem hasDerivAt_losAngle {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE a ψE θP0 t : ℝ}
    (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hslit : (evaderPos pE0 vE ψE t 0 - pursuerPos R vP a θP0 t 0 : ℂ) +
      (evaderPos pE0 vE ψE t 1 - pursuerPos R vP a θP0 t 1 : ℂ) * Complex.I ∈
        Complex.slitPlane) :
    HasDerivAt (fun s ↦ losAngle (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s))
      (losAngleRate (losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)) vP vE
        (evaderRelAngle ψE (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)))
        (pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a)
          (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)))) t :=
  hasDerivAt_polarLift hR ha (losDist_ne_zero_of_slitPlane hslit)
    (differentiableAt_losAngle_of_slitPlane hR ha hslit)
    (Eventually.of_forall fun _ ↦ sub_eq_losDist_smul_unitDir_losAngle _ _)

/-- Direct time derivative of `evaderRelAngle` with `losAngle` on `Complex.slitPlane`:
$\dot{\phi}_E = -\dot{\lambda}$. -/
theorem hasDerivAt_evaderRelAngle {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE a ψE θP0 t : ℝ}
    (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hslit : (evaderPos pE0 vE ψE t 0 - pursuerPos R vP a θP0 t 0 : ℂ) +
      (evaderPos pE0 vE ψE t 1 - pursuerPos R vP a θP0 t 1 : ℂ) * Complex.I ∈
        Complex.slitPlane) :
    HasDerivAt
      (fun s ↦ evaderRelAngle ψE
        (losAngle (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)))
      (-losAngleRate (losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)) vP vE
        (evaderRelAngle ψE (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)))
        (pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a)
          (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)))) t :=
  hasDerivAt_evaderRelAngle_polarLift hR ha (losDist_ne_zero_of_slitPlane hslit)
    (differentiableAt_losAngle_of_slitPlane hR ha hslit)
    (Eventually.of_forall fun _ ↦ sub_eq_losDist_smul_unitDir_losAngle _ _)

/-- Direct time derivative of `pursuerRelAngle` with `losAngle` on `Complex.slitPlane`:
$\dot{\sigma}_P = \dot{\theta}_P - \dot{\lambda}$. -/
theorem hasDerivAt_pursuerRelAngle {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE a ψE θP0 t : ℝ}
    (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hslit : (evaderPos pE0 vE ψE t 0 - pursuerPos R vP a θP0 t 0 : ℂ) +
      (evaderPos pE0 vE ψE t 1 - pursuerPos R vP a θP0 t 1 : ℂ) * Complex.I ∈
        Complex.slitPlane) :
    HasDerivAt
      (fun s ↦ pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 s) a)
        (losAngle (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)))
      (a * (vP / R) -
        losAngleRate (losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)) vP vE
          (evaderRelAngle ψE (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)))
          (pursuerRelAngle (pursuerHeading (pursuerAngle R vP a θP0 t) a)
            (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t)))) t :=
  hasDerivAt_pursuerRelAngle_polarLift hR ha (losDist_ne_zero_of_slitPlane hslit)
    (differentiableAt_losAngle_of_slitPlane hR ha hslit)
    (Eventually.of_forall fun _ ↦ sub_eq_losDist_smul_unitDir_losAngle _ _)

/-- Direct four-state relative polar ODE system for `losAngle` on `Complex.slitPlane`. -/
theorem hasDerivAt_relativePolarState_losAngle {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1)
    (hslit : (evaderPos pE0 vE ψE t 0 - pursuerPos R vP a θP0 t 0 : ℂ) +
      (evaderPos pE0 vE ψE t 1 - pursuerPos R vP a θP0 t 1 : ℂ) * Complex.I ∈
        Complex.slitPlane) :
    HasDerivAt
      (relativePolarState R vP a θP0 pE0 vE ψE
        (fun s ↦ losAngle (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)))
      (relativePolarRHS R vP vE a
        (relativePolarState R vP a θP0 pE0 vE ψE
          (fun s ↦ losAngle (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) t)) t :=
  hasDerivAt_relativePolarState hR ha (losDist_ne_zero_of_slitPlane hslit)
    (differentiableAt_losAngle_of_slitPlane hR ha hslit)
    (Eventually.of_forall fun _ ↦ sub_eq_losDist_smul_unitDir_losAngle _ _)

/-! ### Concrete Intended-Domain Benchmark Witnesses -/

/-- Joint non-vacuity witness on the benchmark parameter configuration `R = 1`, `ρ = 1 / 2`,
`vP = 1 / 2`, `vE = 1`, `a = -1`, `r = 2 / 5`: the evader starts strictly inside
`containmentInterior 1`, has positive exit time `3 / 5`, is captured before escape for initial
pursuer angle `3 / 10`, and satisfies the slit-plane relative polar ODE at `θP0 = π / 2, t = 0`. -/
theorem benchmark_kinematics_witness :
    evaderAxisInit (2 / 5) ∈ containmentInterior 1 ∧
      speedRatio (1 / 2) 1 < 1 ∧
      exitTime (evaderAxisInit (2 / 5)) 1 1 0 = 3 / 5 ∧
      CapturesBeforeEscape (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) 0 (3 / 10) ∧
      HasDerivAt
        (relativePolarState 1 (1 / 2) (-1) (Real.pi / 2) (evaderAxisInit (2 / 5)) 1 0
          (fun s ↦ losAngle (pursuerPos 1 (1 / 2) (-1) (Real.pi / 2) s)
            (evaderPos (evaderAxisInit (2 / 5)) 1 0 s)))
        (relativePolarRHS 1 (1 / 2) 1 (-1)
          (relativePolarState 1 (1 / 2) (-1) (Real.pi / 2) (evaderAxisInit (2 / 5)) 1 0
            (fun s ↦ losAngle (pursuerPos 1 (1 / 2) (-1) (Real.pi / 2) s)
              (evaderPos (evaderAxisInit (2 / 5)) 1 0 s)) 0)) 0 := by
  have hexit : exitTime (evaderAxisInit (2 / 5)) 1 1 0 = 3 / 5 := by
    rw [exitTime_def, exitDist_evaderAxisInit]; norm_num
  refine ⟨?_, ?_, hexit, ?_, ?_⟩
  · rw [mem_containmentInterior_iff, norm_evaderAxisInit]; norm_num
  · rw [speedRatio_def]; norm_num
  · refine ⟨3 / 5, ?_, ?_⟩
    · rw [hexit]; exact ⟨by norm_num, le_rfl⟩
    · have hp : pursuerPos 1 (1 / 2) (-1) (3 / 10) (3 / 5) = EuclideanGeometry.unitDir 0 := by
        rw [pursuerPos_def, one_smul]; congr 1; rw [pursuerAngle_def]; norm_num
      have he : evaderPos (evaderAxisInit (2 / 5)) 1 0 (3 / 5) = EuclideanGeometry.unitDir 0 := by
        apply planar_ext
        · simp; norm_num
        · simp
      rw [hp, he, losDist_self]; norm_num
  · refine hasDerivAt_relativePolarState_losAngle one_ne_zero (by norm_num) ?_
    rw [mem_slitPlane_los_iff]; left; simp

end Papers.arxiv_2310_01203
