module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Caleb, Gianmario Merisio, Pierluigi
   Di Lizia, Francesco Topputo, "Stable sets mapping with Taylor differential algebra with
   application to ballistic capture orbits around Mars", arXiv:2307.15129,
   https://arxiv.org/abs/2307.15129v1, DOI: https://doi.org/10.1007/s10569-022-10090-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2307_15129.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Osculating Keplerian Search Space, Crown Geometry, and Revolution Period Regressions

Three-dimensional osculating Keplerian periapsis initial conditions at zero mean anomaly, Lebesgue
measure and polar-to-Cartesian radial distortion of the circular periapsis-crown search space,
square-root and logarithmic revolution period regression models, cumulative multi-period
propagation epochs, and ordinary-least-squares normal-equation global optimality for ballistic
capture mapping around Mars.

## Main declarations

* `Dynamics.BallisticCapture.OrbitalPlaneElements.nodeX`,
  `Dynamics.BallisticCapture.OrbitalPlaneElements.nodeY`,
  `Dynamics.BallisticCapture.OrbitalPlaneElements.planeNormal`,
  `Dynamics.BallisticCapture.OrbitalPlaneElements.orthonormal_frame`:
  orthonormal orbital-plane basis aligned with the line of nodes and angular-momentum normal.
* `Dynamics.BallisticCapture.periapsisPosition`,
  `Dynamics.BallisticCapture.periapsisVelocity`,
  `Dynamics.BallisticCapture.osculatingSemiMajorAxis`,
  `Dynamics.BallisticCapture.specificOrbitalEnergy`,
  `Dynamics.BallisticCapture.laplaceRungeLenz`,
  `Dynamics.BallisticCapture.specificOrbitalEnergy_periapsis`,
  `Dynamics.BallisticCapture.cross3_periapsisPosition_velocity`,
  `Dynamics.BallisticCapture.norm_laplaceRungeLenz_periapsis`:
  3D periapsis initial state (`M = 0`) and exact Keplerian energy, specific angular momentum, and
  Laplace-Runge-Lenz eccentricity vector identities, instantiated on `marsCapturePlane`.
* `Dynamics.BallisticCapture.volume_periapsisSearchSpace`,
  `Dynamics.BallisticCapture.volume_marsPeriapsisCrown`,
  `Dynamics.BallisticCapture.crownPolarMap`,
  `Dynamics.BallisticCapture.crownCartesianToPolar`,
  `Dynamics.BallisticCapture.cartesianCrown`,
  `Dynamics.BallisticCapture.bijOn_crownPolarMap`,
  `Dynamics.BallisticCapture.crownJacobianDet`,
  `Dynamics.BallisticCapture.hasFDerivAt_crownPolarCoord`,
  `Dynamics.BallisticCapture.crownJacobianDet_mars_inner_lt_outer`:
  nonemptiness, exact planar Lebesgue measure, polar-to-Cartesian crown bijection, Fréchet
  derivative and Jacobian determinant `r_p`, and radial area magnification across Mars's crown.
* `Dynamics.BallisticCapture.hasDerivAt_sqrtPeriodModel`,
  `Dynamics.BallisticCapture.hasDerivAt_lnPeriodModel`,
  `Dynamics.BallisticCapture.strictConcaveOn_sqrtPeriodModel`,
  `Dynamics.BallisticCapture.strictConcaveOn_lnPeriodModel`,
  `Dynamics.BallisticCapture.marsSqrtPeriod_pos_of_mem_marsPeriapsisCrown`,
  `Dynamics.BallisticCapture.marsLnPeriod_pos_of_mem_marsPeriapsisCrown`,
  `Dynamics.BallisticCapture.periodEpoch`,
  `Dynamics.BallisticCapture.strictMono_periodEpoch_marsLnPeriod`:
  calculus, strict monotonicity, concavity, and strict positivity of the Mars period regressions,
  together with signed cumulative propagation epochs.
* `Dynamics.BallisticCapture.olsSSE`,
  `Dynamics.BallisticCapture.olsSlope`,
  `Dynamics.BallisticCapture.olsIntercept`,
  `Dynamics.BallisticCapture.olsSSE_le_of_normal_eq`,
  `Dynamics.BallisticCapture.olsSSE_olsIntercept_olsSlope_le`,
  `Dynamics.BallisticCapture.olsSSE_olsIntercept_olsSlope_lt_of_ne`:
  ordinary-least-squares sum of squared residuals, orthogonal residual decomposition, normal
  equations, and unique global optimality of the closed-form estimator.

## Source correspondence

Formalizes the osculating Keplerian periapsis search space, polar-to-Cartesian crown geometry and
representation distortion, revolution period regression models, cumulative propagation epochs, and
least-squares fitting optimality of T. Caleb, G. Merisio, P. Di Lizia, and F. Topputo, *Stable sets
mapping with Taylor differential algebra with application to ballistic capture orbits around Mars*,
`arXiv:2307.15129v1`: , , ,
, , .

## Formalization Notes

None.
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace

namespace Dynamics.BallisticCapture

/-! ### Osculating Orbital-Plane Frame and Periapsis Initial Conditions -/

private lemma inner_space3D (u v : Space3D) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma norm_sq_space3D (u : Space3D) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_space3D]; ring

private lemma norm_sq_space2D (q : Space2D) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

/-- Strict positivity of `1 - E.ecc` for an elliptic `OrbitalPlaneElements` (`e < 1`). -/
theorem OrbitalPlaneElements.one_sub_ecc_pos (E : OrbitalPlaneElements) : 0 < 1 - E.ecc :=
  sub_pos.mpr E.ecc_lt_one

/-- Strict positivity of `1 + E.ecc` for `OrbitalPlaneElements` (`0 ≤ e`). -/
theorem OrbitalPlaneElements.one_add_ecc_pos (E : OrbitalPlaneElements) : 0 < 1 + E.ecc :=
  by linarith [E.ecc_nonneg]

/-- Unit ascending-node vector $(\cos \Omega, \sin \Omega, 0)$ in `Space3D`. -/
noncomputable def OrbitalPlaneElements.nodeX (E : OrbitalPlaneElements) : Space3D :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos E.raan, Real.sin E.raan, 0]
theorem OrbitalPlaneElements.nodeX_def (E : OrbitalPlaneElements) :
    E.nodeX = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos E.raan, Real.sin E.raan, 0] := rfl
@[simp, grind =] theorem OrbitalPlaneElements.nodeX_apply_zero (E : OrbitalPlaneElements) :
    E.nodeX 0 = Real.cos E.raan := rfl
@[simp, grind =] theorem OrbitalPlaneElements.nodeX_apply_one (E : OrbitalPlaneElements) :
    E.nodeX 1 = Real.sin E.raan := rfl
@[simp, grind =] theorem OrbitalPlaneElements.nodeX_apply_two (E : OrbitalPlaneElements) :
    E.nodeX 2 = 0 := rfl

/-- Unit in-plane transverse node vector $(-\sin \Omega \cos i, \cos \Omega \cos i, \sin i)$ in
`Space3D`, orthogonal to `E.nodeX` within the osculating orbital plane. -/
noncomputable def OrbitalPlaneElements.nodeY (E : OrbitalPlaneElements) : Space3D :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![-Real.sin E.raan * Real.cos E.inc, Real.cos E.raan * Real.cos E.inc, Real.sin E.inc]
theorem OrbitalPlaneElements.nodeY_def (E : OrbitalPlaneElements) :
    E.nodeY = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![-Real.sin E.raan * Real.cos E.inc, Real.cos E.raan * Real.cos E.inc, Real.sin E.inc] := rfl
@[simp, grind =] theorem OrbitalPlaneElements.nodeY_apply_zero (E : OrbitalPlaneElements) :
    E.nodeY 0 = -Real.sin E.raan * Real.cos E.inc := rfl
@[simp, grind =] theorem OrbitalPlaneElements.nodeY_apply_one (E : OrbitalPlaneElements) :
    E.nodeY 1 = Real.cos E.raan * Real.cos E.inc := rfl
@[simp, grind =] theorem OrbitalPlaneElements.nodeY_apply_two (E : OrbitalPlaneElements) :
    E.nodeY 2 = Real.sin E.inc := rfl

/-- Unit normal vector `cross3 E.nodeX E.nodeY` to the osculating orbital plane. -/
noncomputable def OrbitalPlaneElements.planeNormal (E : OrbitalPlaneElements) : Space3D :=
  cross3 E.nodeX E.nodeY
theorem OrbitalPlaneElements.planeNormal_def (E : OrbitalPlaneElements) :
    E.planeNormal = cross3 E.nodeX E.nodeY := rfl

@[simp, grind =] theorem OrbitalPlaneElements.planeNormal_apply_zero (E : OrbitalPlaneElements) :
    E.planeNormal 0 = Real.sin E.raan * Real.sin E.inc := by
  rw [E.planeNormal_def, cross3_apply_zero, E.nodeX_apply_one, E.nodeX_apply_two,
    E.nodeY_apply_one, E.nodeY_apply_two]
  ring

@[simp, grind =] theorem OrbitalPlaneElements.planeNormal_apply_one (E : OrbitalPlaneElements) :
    E.planeNormal 1 = -Real.cos E.raan * Real.sin E.inc := by
  rw [E.planeNormal_def, cross3_apply_one, E.nodeX_apply_zero, E.nodeX_apply_two,
    E.nodeY_apply_zero, E.nodeY_apply_two]
  ring

/-- The vertical component of the orbital-plane normal `E.planeNormal` equals $\cos i$. -/
@[simp, grind =] theorem OrbitalPlaneElements.planeNormal_apply_two (E : OrbitalPlaneElements) :
    E.planeNormal 2 = Real.cos E.inc := by
  rw [E.planeNormal_def, cross3_apply_two, E.nodeX_apply_zero, E.nodeX_apply_one,
    E.nodeY_apply_zero, E.nodeY_apply_one]
  linear_combination Real.cos E.inc * Real.cos_sq_add_sin_sq E.raan

/-- The ascending-node vector `E.nodeX` has unit Euclidean norm. -/
@[simp, grind =] theorem OrbitalPlaneElements.norm_nodeX (E : OrbitalPlaneElements) :
    ‖E.nodeX‖ = 1 := by
  have hsq : ‖E.nodeX‖ ^ 2 = 1 := by
    rw [norm_sq_space3D, E.nodeX_apply_zero, E.nodeX_apply_one, E.nodeX_apply_two]
    linear_combination Real.cos_sq_add_sin_sq E.raan
  nlinarith [norm_nonneg E.nodeX]

/-- The in-plane transverse vector `E.nodeY` has unit Euclidean norm. -/
@[simp, grind =] theorem OrbitalPlaneElements.norm_nodeY (E : OrbitalPlaneElements) :
    ‖E.nodeY‖ = 1 := by
  have hsq : ‖E.nodeY‖ ^ 2 = 1 := by
    rw [norm_sq_space3D, E.nodeY_apply_zero, E.nodeY_apply_one, E.nodeY_apply_two]
    linear_combination (Real.cos E.inc ^ 2) * Real.cos_sq_add_sin_sq E.raan +
      Real.cos_sq_add_sin_sq E.inc
  nlinarith [norm_nonneg E.nodeY]

/-- Orthogonality of `E.nodeX` and `E.nodeY`. -/
@[simp, grind =] theorem OrbitalPlaneElements.inner_nodeX_nodeY (E : OrbitalPlaneElements) :
    ⟪E.nodeX, E.nodeY⟫_ℝ = 0 := by
  rw [inner_space3D, E.nodeX_apply_zero, E.nodeX_apply_one, E.nodeX_apply_two,
    E.nodeY_apply_zero, E.nodeY_apply_one, E.nodeY_apply_two]
  ring

@[simp, grind =] theorem OrbitalPlaneElements.inner_nodeY_nodeX (E : OrbitalPlaneElements) :
    ⟪E.nodeY, E.nodeX⟫_ℝ = 0 := by
  rw [real_inner_comm, E.inner_nodeX_nodeY]

/-- The orbital-plane normal `E.planeNormal` has unit Euclidean norm. -/
@[simp, grind =] theorem OrbitalPlaneElements.norm_planeNormal (E : OrbitalPlaneElements) :
    ‖E.planeNormal‖ = 1 := by
  have hsq : ‖E.planeNormal‖ ^ 2 = 1 := by
    have hlag := norm_cross3_sq_add_inner_sq E.nodeX E.nodeY
    rw [← E.planeNormal_def, E.inner_nodeX_nodeY, E.norm_nodeX, E.norm_nodeY] at hlag
    linarith
  nlinarith [norm_nonneg E.planeNormal]

@[simp, grind =] theorem OrbitalPlaneElements.inner_nodeX_planeNormal (E : OrbitalPlaneElements) :
    ⟪E.nodeX, E.planeNormal⟫_ℝ = 0 := by
  rw [E.planeNormal_def, inner_self_cross3]

@[simp, grind =] theorem OrbitalPlaneElements.inner_planeNormal_nodeX (E : OrbitalPlaneElements) :
    ⟪E.planeNormal, E.nodeX⟫_ℝ = 0 := by
  rw [real_inner_comm, E.inner_nodeX_planeNormal]

@[simp, grind =] theorem OrbitalPlaneElements.inner_nodeY_planeNormal (E : OrbitalPlaneElements) :
    ⟪E.nodeY, E.planeNormal⟫_ℝ = 0 := by
  rw [E.planeNormal_def, inner_cross3_self]

@[simp, grind =] theorem OrbitalPlaneElements.inner_planeNormal_nodeY (E : OrbitalPlaneElements) :
    ⟪E.planeNormal, E.nodeY⟫_ℝ = 0 := by
  rw [real_inner_comm, E.inner_nodeY_planeNormal]

/-- Orthonormality of the orbital-plane triad `![E.nodeX, E.nodeY, E.planeNormal]` in `Space3D`. -/
theorem OrbitalPlaneElements.orthonormal_frame (E : OrbitalPlaneElements) :
    Orthonormal ℝ ![E.nodeX, E.nodeY, E.planeNormal] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp

private lemma norm_sq_linear_comb_node (E : OrbitalPlaneElements) (a b : ℝ) :
    ‖a • E.nodeX + b • E.nodeY‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, E.norm_nodeX, E.norm_nodeY,
    real_inner_smul_left, real_inner_smul_right, E.inner_nodeX_nodeY]
  simp [Real.norm_eq_abs, sq_abs]

/-- Three-dimensional target-centered periapsis position vector at mean anomaly $M = 0$ (true
anomaly $0$) for periapsis radius `rp` and argument of periapsis `omega`. -/
noncomputable def periapsisPosition (E : OrbitalPlaneElements) (rp omega : ℝ) : Space3D :=
  (rp * Real.cos omega) • E.nodeX + (rp * Real.sin omega) • E.nodeY
theorem periapsisPosition_def (E : OrbitalPlaneElements) (rp omega : ℝ) :
    periapsisPosition E rp omega =
      (rp * Real.cos omega) • E.nodeX + (rp * Real.sin omega) • E.nodeY := rfl

/-- Three-dimensional target-centered periapsis velocity vector at mean anomaly $M = 0$ (true
anomaly $0$) under central gravitational parameter `muTarget`, periapsis radius `rp`, and argument
of periapsis `omega`. -/
noncomputable def periapsisVelocity (E : OrbitalPlaneElements) (muTarget rp omega : ℝ) : Space3D :=
  Real.sqrt (muTarget * (1 + E.ecc) / rp) •
    ((-Real.sin omega) • E.nodeX + (Real.cos omega) • E.nodeY)
theorem periapsisVelocity_def (E : OrbitalPlaneElements) (muTarget rp omega : ℝ) :
    periapsisVelocity E muTarget rp omega =
      Real.sqrt (muTarget * (1 + E.ecc) / rp) •
        ((-Real.sin omega) • E.nodeX + (Real.cos omega) • E.nodeY) := rfl

/-- Osculating Keplerian semi-major axis $a = r_p / (1 - e)$ associated to periapsis radius `rp`. -/
noncomputable def osculatingSemiMajorAxis (E : OrbitalPlaneElements) (rp : ℝ) : ℝ :=
  rp / (1 - E.ecc)
theorem osculatingSemiMajorAxis_def (E : OrbitalPlaneElements) (rp : ℝ) :
    osculatingSemiMajorAxis E rp = rp / (1 - E.ecc) := rfl

/-- Strict positivity of `osculatingSemiMajorAxis E rp` for positive periapsis radius `rp`. -/
theorem osculatingSemiMajorAxis_pos (E : OrbitalPlaneElements) {rp : ℝ} (hrp : 0 < rp) :
    0 < osculatingSemiMajorAxis E rp := by
  rw [osculatingSemiMajorAxis_def]; exact div_pos hrp E.one_sub_ecc_pos

/-- Specific two-body Keplerian orbital energy $\mathcal{E} = \|v\|^2 / 2 - \mu_t / \|r\|$. -/
noncomputable def specificOrbitalEnergy (muTarget : ℝ) (r v : Space3D) : ℝ :=
  ‖v‖ ^ 2 / 2 - muTarget / ‖r‖
theorem specificOrbitalEnergy_def (muTarget : ℝ) (r v : Space3D) :
    specificOrbitalEnergy muTarget r v = ‖v‖ ^ 2 / 2 - muTarget / ‖r‖ := rfl

/-- Dimensionless Laplace-Runge-Lenz (eccentricity) vector
$\mathbf{e} = \mu_t^{-1}(\mathbf{v} \times (\mathbf{r} \times \mathbf{v})) - \mathbf{r}/\|r\|$. -/
noncomputable def laplaceRungeLenz (muTarget : ℝ) (r v : Space3D) : Space3D :=
  (1 / muTarget) • cross3 v (cross3 r v) - (1 / ‖r‖) • r
theorem laplaceRungeLenz_def (muTarget : ℝ) (r v : Space3D) :
    laplaceRungeLenz muTarget r v = (1 / muTarget) • cross3 v (cross3 r v) - (1 / ‖r‖) • r := rfl

/-- Every `periapsisPosition` lies in the osculating orbital plane orthogonal to `E.planeNormal`. -/
@[simp, grind =] theorem inner_periapsisPosition_planeNormal (E : OrbitalPlaneElements)
    (rp omega : ℝ) : ⟪periapsisPosition E rp omega, E.planeNormal⟫_ℝ = 0 := by
  rw [periapsisPosition_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    E.inner_nodeX_planeNormal, E.inner_nodeY_planeNormal]
  simp

/-- Every `periapsisVelocity` lies in the osculating orbital plane orthogonal to `E.planeNormal`. -/
@[simp, grind =] theorem inner_periapsisVelocity_planeNormal (E : OrbitalPlaneElements)
    (muTarget rp omega : ℝ) : ⟪periapsisVelocity E muTarget rp omega, E.planeNormal⟫_ℝ = 0 := by
  rw [periapsisVelocity_def, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, E.inner_nodeX_planeNormal, E.inner_nodeY_planeNormal]
  simp

/-- Unconditional Euclidean norm `‖periapsisPosition E rp omega‖ = |rp|`. -/
@[simp, grind =] theorem norm_periapsisPosition_eq_abs (E : OrbitalPlaneElements) (rp omega : ℝ) :
    ‖periapsisPosition E rp omega‖ = |rp| := by
  have hsq : ‖periapsisPosition E rp omega‖ ^ 2 = |rp| ^ 2 := by
    rw [periapsisPosition_def, norm_sq_linear_comb_node, sq_abs]
    linear_combination rp ^ 2 * Real.cos_sq_add_sin_sq omega
  nlinarith [norm_nonneg (periapsisPosition E rp omega), abs_nonneg rp]

/-- For nonnegative periapsis radius `rp`, `‖periapsisPosition E rp omega‖ = rp`. -/
theorem norm_periapsisPosition (E : OrbitalPlaneElements) {rp : ℝ} (hrp : 0 ≤ rp) (omega : ℝ) :
    ‖periapsisPosition E rp omega‖ = rp := by
  rw [norm_periapsisPosition_eq_abs, abs_of_nonneg hrp]

/-- Exact flight-path-angle orthogonality `⟪r, v⟫ = 0` at periapsis (`M = 0`). -/
@[simp, grind =] theorem inner_periapsisPosition_velocity (E : OrbitalPlaneElements)
    (muTarget rp omega : ℝ) :
    ⟪periapsisPosition E rp omega, periapsisVelocity E muTarget rp omega⟫_ℝ = 0 := by
  rw [periapsisPosition_def, periapsisVelocity_def, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    E.norm_nodeX, E.norm_nodeY, E.inner_nodeX_nodeY, E.inner_nodeY_nodeX]
  ring

/-- Squared speed at periapsis `‖v‖^2 = muTarget * (1 + E.ecc) / rp` for `0 ≤ muTarget` and
`0 < rp`. -/
theorem norm_periapsisVelocity_sq (E : OrbitalPlaneElements) {muTarget rp : ℝ}
    (hmu : 0 ≤ muTarget) (hrp : 0 < rp) (omega : ℝ) :
    ‖periapsisVelocity E muTarget rp omega‖ ^ 2 = muTarget * (1 + E.ecc) / rp := by
  have hunit : ‖(-Real.sin omega) • E.nodeX + (Real.cos omega) • E.nodeY‖ ^ 2 = 1 := by
    rw [norm_sq_linear_comb_node]
    linear_combination Real.cos_sq_add_sin_sq omega
  have hnonneg : 0 ≤ muTarget * (1 + E.ecc) / rp :=
    div_nonneg (mul_nonneg hmu E.one_add_ecc_pos.le) hrp.le
  rw [periapsisVelocity_def, norm_smul, mul_pow, hunit, mul_one, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hnonneg]

/-- Vis-viva identity at periapsis: the specific orbital energy equals
`-muTarget / (2 * osculatingSemiMajorAxis E rp)`. -/
theorem specificOrbitalEnergy_periapsis (E : OrbitalPlaneElements) {muTarget rp : ℝ}
    (hmu : 0 < muTarget) (hrp : 0 < rp) (omega : ℝ) :
    specificOrbitalEnergy muTarget (periapsisPosition E rp omega)
        (periapsisVelocity E muTarget rp omega) =
      -muTarget / (2 * osculatingSemiMajorAxis E rp) := by
  rw [specificOrbitalEnergy_def, norm_periapsisVelocity_sq E hmu.le hrp,
    norm_periapsisPosition E hrp.le, osculatingSemiMajorAxis_def]
  have hecc : 1 - E.ecc ≠ 0 := E.one_sub_ecc_pos.ne'
  field_simp [hrp.ne', hecc]
  ring

/-- Every periapsis state generated by `E : OrbitalPlaneElements` (`e < 1`) with `0 < muTarget` and
`0 < rp` has strictly negative specific Keplerian orbital energy (bound elliptic orbit). -/
theorem specificOrbitalEnergy_periapsis_neg (E : OrbitalPlaneElements) {muTarget rp : ℝ}
    (hmu : 0 < muTarget) (hrp : 0 < rp) (omega : ℝ) :
    specificOrbitalEnergy muTarget (periapsisPosition E rp omega)
        (periapsisVelocity E muTarget rp omega) < 0 := by
  rw [specificOrbitalEnergy_periapsis E hmu hrp]
  have ha : 0 < 2 * osculatingSemiMajorAxis E rp :=
    mul_pos two_pos (osculatingSemiMajorAxis_pos E hrp)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hmu) ha

/-- Specific orbital angular momentum vector at periapsis:
`cross3 r v = √(muTarget * rp * (1 + E.ecc)) • E.planeNormal`. -/
theorem cross3_periapsisPosition_velocity (E : OrbitalPlaneElements) {muTarget rp : ℝ}
    (hmu : 0 < muTarget) (hrp : 0 < rp) (omega : ℝ) :
    cross3 (periapsisPosition E rp omega) (periapsisVelocity E muTarget rp omega) =
      Real.sqrt (muTarget * rp * (1 + E.ecc)) • E.planeNormal := by
  have hplane : cross3 ((rp * Real.cos omega) • E.nodeX + (rp * Real.sin omega) • E.nodeY)
      ((-Real.sin omega) • E.nodeX + (Real.cos omega) • E.nodeY) = rp • E.planeNormal := by
    rw [cross3_add_left, cross3_add_right, cross3_add_right]
    simp only [cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, add_zero, zero_add,
      cross3_anticomm E.nodeY E.nodeX, ← E.planeNormal_def]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    linear_combination rp * E.planeNormal i * Real.cos_sq_add_sin_sq omega
  rw [periapsisPosition_def, periapsisVelocity_def, cross3_smul_right, hplane, smul_smul]
  congr 1
  rw [mul_comm]
  calc
    rp * Real.sqrt (muTarget * (1 + E.ecc) / rp)
      = Real.sqrt (rp ^ 2) * Real.sqrt (muTarget * (1 + E.ecc) / rp) := by
          rw [Real.sqrt_sq hrp.le]
    _ = Real.sqrt (rp ^ 2 * (muTarget * (1 + E.ecc) / rp)) := by
          rw [← Real.sqrt_mul (sq_nonneg rp)]
    _ = Real.sqrt (muTarget * rp * (1 + E.ecc)) := by
          congr 1; field_simp [hrp.ne']

/-- Norm of the specific orbital angular momentum at periapsis:
`‖cross3 r v‖ = √(muTarget * rp * (1 + E.ecc))`. -/
theorem norm_cross3_periapsisPosition_velocity (E : OrbitalPlaneElements) {muTarget rp : ℝ}
    (hmu : 0 < muTarget) (hrp : 0 < rp) (omega : ℝ) :
    ‖cross3 (periapsisPosition E rp omega) (periapsisVelocity E muTarget rp omega)‖ =
      Real.sqrt (muTarget * rp * (1 + E.ecc)) := by
  rw [cross3_periapsisPosition_velocity E hmu hrp, norm_smul, E.norm_planeNormal, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Vector evaluation of `laplaceRungeLenz` at periapsis (`M = 0`), confirming alignment with the
unit periapsis direction `cos ω • E.nodeX + sin ω • E.nodeY` scaled by `E.ecc`. -/
theorem laplaceRungeLenz_periapsis (E : OrbitalPlaneElements) {muTarget rp : ℝ}
    (hmu : 0 < muTarget) (hrp : 0 < rp) (omega : ℝ) :
    laplaceRungeLenz muTarget (periapsisPosition E rp omega)
        (periapsisVelocity E muTarget rp omega) =
      E.ecc • (Real.cos omega • E.nodeX + Real.sin omega • E.nodeY) := by
  rw [laplaceRungeLenz_def, cross3_cross3_right, real_inner_self_eq_norm_sq,
    real_inner_comm (periapsisPosition E rp omega) (periapsisVelocity E muTarget rp omega),
    inner_periapsisPosition_velocity, zero_smul, sub_zero, norm_periapsisVelocity_sq E hmu.le hrp,
    norm_periapsisPosition E hrp.le, smul_smul, ← sub_smul]
  have hscalar : 1 / muTarget * (muTarget * (1 + E.ecc) / rp) - 1 / rp = E.ecc / rp := by
    field_simp [hmu.ne', hrp.ne']; ring
  rw [hscalar, periapsisPosition_def, smul_add, smul_smul, smul_smul, smul_add, smul_smul,
    smul_smul]
  have hc : E.ecc / rp * (rp * Real.cos omega) = E.ecc * Real.cos omega := by
    field_simp [hrp.ne']
  have hs : E.ecc / rp * (rp * Real.sin omega) = E.ecc * Real.sin omega := by
    field_simp [hrp.ne']
  rw [hc, hs]

/-- Norm of the Laplace-Runge-Lenz vector at periapsis recovers `E.ecc`. -/
theorem norm_laplaceRungeLenz_periapsis (E : OrbitalPlaneElements) {muTarget rp : ℝ}
    (hmu : 0 < muTarget) (hrp : 0 < rp) (omega : ℝ) :
    ‖laplaceRungeLenz muTarget (periapsisPosition E rp omega)
        (periapsisVelocity E muTarget rp omega)‖ = E.ecc := by
  have hunit : ‖Real.cos omega • E.nodeX + Real.sin omega • E.nodeY‖ = 1 := by
    have hsq : ‖Real.cos omega • E.nodeX + Real.sin omega • E.nodeY‖ ^ 2 = 1 := by
      rw [norm_sq_linear_comb_node]
      linear_combination Real.cos_sq_add_sin_sq omega
    nlinarith [norm_nonneg (Real.cos omega • E.nodeX + Real.sin omega • E.nodeY)]
  rw [laplaceRungeLenz_periapsis E hmu hrp, norm_smul, hunit, mul_one, Real.norm_eq_abs,
    abs_of_nonneg E.ecc_nonneg]

/-- For `marsCapturePlane` (`e = 0.99`), the osculating semi-major axis satisfies `a = 100 * rp`. -/
@[simp, grind =] theorem osculatingSemiMajorAxis_marsCapturePlane (rp : ℝ) :
    osculatingSemiMajorAxis marsCapturePlane rp = 100 * rp := by
  rw [osculatingSemiMajorAxis_def, marsCapturePlane_ecc]; ring

/-- Specific orbital energy on `marsCapturePlane` under Mars's gravitational parameter. -/
theorem specificOrbitalEnergy_marsCapturePlane {rp : ℝ} (hrp : 0 < rp) (omega : ℝ) :
    specificOrbitalEnergy marsGravParamKm3S2 (periapsisPosition marsCapturePlane rp omega)
        (periapsisVelocity marsCapturePlane marsGravParamKm3S2 rp omega) =
      -marsGravParamKm3S2 / (200 * rp) := by
  rw [specificOrbitalEnergy_periapsis marsCapturePlane marsGravParamKm3S2_pos hrp,
    osculatingSemiMajorAxis_marsCapturePlane]
  ring

/-- Laplace-Runge-Lenz eccentricity norm on `marsCapturePlane` under `marsGravParamKm3S2`. -/
theorem norm_laplaceRungeLenz_marsCapturePlane {rp : ℝ} (hrp : 0 < rp) (omega : ℝ) :
    ‖laplaceRungeLenz marsGravParamKm3S2 (periapsisPosition marsCapturePlane rp omega)
        (periapsisVelocity marsCapturePlane marsGravParamKm3S2 rp omega)‖ = 99 / 100 := by
  rw [norm_laplaceRungeLenz_periapsis marsCapturePlane marsGravParamKm3S2_pos hrp,
    marsCapturePlane_ecc]

/-! ### Geometry, Lebesgue Measure, and Polar-to-Cartesian Crown Distortion -/

/-- Exact characterization of when `periapsisSearchSpace rMars` is nonempty (`25 ≤ rMars`,
i.e., `rMars + 100 ≤ 5 * rMars`). -/
@[simp] theorem periapsisSearchSpace_nonempty_iff {rMars : ℝ} :
    (periapsisSearchSpace rMars).Nonempty ↔ 25 ≤ rMars := by
  rw [periapsisSearchSpace_def, Set.prod_nonempty_iff, Set.nonempty_Icc, Set.nonempty_Ioc]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith [Real.pi_pos]⟩⟩

/-- Nonemptiness of `periapsisSearchSpace rMars` whenever `25 ≤ rMars`. -/
theorem periapsisSearchSpace_nonempty {rMars : ℝ} (hr : 25 ≤ rMars) :
    (periapsisSearchSpace rMars).Nonempty :=
  periapsisSearchSpace_nonempty_iff.mpr hr

/-- Nonemptiness of the Mars periapsis crown `marsPeriapsisCrown` (`R_Mars = 3396` km). -/
theorem marsPeriapsisCrown_nonempty : marsPeriapsisCrown.Nonempty := by
  rw [marsPeriapsisCrown_def]
  refine periapsisSearchSpace_nonempty ?_
  rw [marsRadiusKm_def]; norm_num

/-- Explicit radial bounds `3496 ≤ p.1 ∧ p.1 ≤ 16980` for every point in `marsPeriapsisCrown`. -/
theorem rp_bounds_of_mem_marsPeriapsisCrown {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) :
    3496 ≤ p.1 ∧ p.1 ≤ 16980 := by
  rw [marsPeriapsisCrown_def, mem_periapsisSearchSpace_iff, marsRadiusKm_def] at hp
  exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩

/-- Strict positivity of the periapsis radius `p.1` across `marsPeriapsisCrown`. -/
theorem rp_pos_of_mem_marsPeriapsisCrown {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) : 0 < p.1 := by
  linarith [(rp_bounds_of_mem_marsPeriapsisCrown hp).1]

/-- Exact planar Lebesgue measure of `periapsisSearchSpace rMars` in $(r_p, \omega)$ Keplerian
coordinates for `25 ≤ rMars`. -/
theorem volume_periapsisSearchSpace {rMars : ℝ} (hr : 25 ≤ rMars) :
    MeasureTheory.volume (periapsisSearchSpace rMars) =
      ENNReal.ofReal ((4 * rMars - 100) * (2 * Real.pi)) := by
  rw [periapsisSearchSpace_def, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- Exact planar Lebesgue measure `13484 * (2 * π)` of `marsPeriapsisCrown` in $(r_p, \omega)$
coordinates. -/
theorem volume_marsPeriapsisCrown :
    MeasureTheory.volume marsPeriapsisCrown = ENNReal.ofReal (13484 * (2 * Real.pi)) := by
  rw [marsPeriapsisCrown_def, volume_periapsisSearchSpace (by rw [marsRadiusKm_def]; norm_num),
    marsRadiusKm_def]
  norm_num

/-- Strict positivity of the Lebesgue measure of `marsPeriapsisCrown`. -/
theorem volume_marsPeriapsisCrown_pos : 0 < MeasureTheory.volume marsPeriapsisCrown := by
  rw [volume_marsPeriapsisCrown, ENNReal.ofReal_pos]
  positivity

/-- Finiteness of the Lebesgue measure of `marsPeriapsisCrown`. -/
theorem volume_marsPeriapsisCrown_lt_top : MeasureTheory.volume marsPeriapsisCrown < ⊤ := by
  rw [volume_marsPeriapsisCrown]
  exact ENNReal.ofReal_lt_top

/-- Planar polar-to-Cartesian coordinate pair `(rp * cos ω, rp * sin ω)` on `ℝ × ℝ`. -/
noncomputable def crownPolarCoord (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
theorem crownPolarCoord_def (p : ℝ × ℝ) :
    crownPolarCoord p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl
@[simp, grind =] theorem crownPolarCoord_fst (p : ℝ × ℝ) :
    (crownPolarCoord p).1 = p.1 * Real.cos p.2 := rfl
@[simp, grind =] theorem crownPolarCoord_snd (p : ℝ × ℝ) :
    (crownPolarCoord p).2 = p.1 * Real.sin p.2 := rfl

/-- Planar polar-to-Cartesian map sending `(rp, ω)` to `(rp cos ω, rp sin ω)` in `Space2D`. -/
noncomputable def crownPolarMap (p : ℝ × ℝ) : Space2D :=
  toSpace2D (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
theorem crownPolarMap_def (p : ℝ × ℝ) :
    crownPolarMap p = toSpace2D (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl
@[simp, grind =] theorem crownPolarMap_apply_zero (p : ℝ × ℝ) :
    crownPolarMap p 0 = p.1 * Real.cos p.2 := rfl
@[simp, grind =] theorem crownPolarMap_apply_one (p : ℝ × ℝ) :
    crownPolarMap p 1 = p.1 * Real.sin p.2 := rfl

/-- Factorization of `crownPolarMap` through `crownPolarCoord` and `toSpace2D`. -/
theorem crownPolarMap_eq_toSpace2D_crownPolarCoord (p : ℝ × ℝ) :
    crownPolarMap p = toSpace2D (crownPolarCoord p) := rfl

/-- Planar circular crown (closed annulus) `{q ∈ Space2D | rMin ≤ ‖q‖ ∧ ‖q‖ ≤ rMax}`. -/
def cartesianCrown (rMin rMax : ℝ) : Set Space2D := {q | rMin ≤ ‖q‖ ∧ ‖q‖ ≤ rMax}
theorem cartesianCrown_def (rMin rMax : ℝ) :
    cartesianCrown rMin rMax = {q | rMin ≤ ‖q‖ ∧ ‖q‖ ≤ rMax} := rfl
@[simp, grind =] theorem mem_cartesianCrown_iff {rMin rMax : ℝ} {q : Space2D} :
    q ∈ cartesianCrown rMin rMax ↔ rMin ≤ ‖q‖ ∧ ‖q‖ ≤ rMax := Iff.rfl

/-- Euclidean norm identity `‖crownPolarMap p‖ = |p.1|`. -/
@[simp, grind =] theorem norm_crownPolarMap (p : ℝ × ℝ) : ‖crownPolarMap p‖ = |p.1| := by
  have hsq : ‖crownPolarMap p‖ ^ 2 = |p.1| ^ 2 := by
    rw [norm_sq_space2D, crownPolarMap_apply_zero, crownPolarMap_apply_one, sq_abs]
    linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
  nlinarith [norm_nonneg (crownPolarMap p), abs_nonneg p.1]

/-- Inverse Cartesian-to-polar coordinate map `q ↦ (‖q‖, arg(q_0 + i q_1))` taking values in
`[0, ∞) × (-π, π]`. -/
noncomputable def crownCartesianToPolar (q : Space2D) : ℝ × ℝ :=
  (‖q‖, Complex.arg ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I))
theorem crownCartesianToPolar_def (q : Space2D) :
    crownCartesianToPolar q = (‖q‖, Complex.arg ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)) := rfl

private lemma norm_complex_of_space2D (q : Space2D) :
    ‖((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)‖ = ‖q‖ := by
  have hsq : ‖q‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
    rw [← norm_sq_space2D, Real.sqrt_sq (norm_nonneg q)]
  rw [Complex.norm_add_mul_I, hsq]

/-- Right-inverse identity `crownPolarMap (crownCartesianToPolar q) = q` for every `q : Space2D`. -/
@[simp, grind =] theorem crownPolarMap_crownCartesianToPolar (q : Space2D) :
    crownPolarMap (crownCartesianToPolar q) = q := by
  have hnorm := norm_complex_of_space2D q
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, crownPolarMap_apply_zero, crownCartesianToPolar_def,
      ← hnorm, Complex.norm_mul_cos_arg]
    simp
  · simp only [Fin.mk_one, Fin.isValue, crownPolarMap_apply_one, crownCartesianToPolar_def,
      ← hnorm, Complex.norm_mul_sin_arg]
    simp

/-- Left-inverse identity `crownCartesianToPolar (crownPolarMap p) = p` on `(0, ∞) × (-π, π]`. -/
theorem crownCartesianToPolar_crownPolarMap {p : ℝ × ℝ} (hrp : 0 < p.1)
    (homega : p.2 ∈ Set.Ioc (-Real.pi) Real.pi) :
    crownCartesianToPolar (crownPolarMap p) = p := by
  ext
  · simp [crownCartesianToPolar_def, abs_of_pos hrp]
  · simp only [crownCartesianToPolar_def, crownPolarMap_apply_zero, crownPolarMap_apply_one]
    have hcomplex : ((p.1 * Real.cos p.2 : ℝ) : ℂ) + ((p.1 * Real.sin p.2 : ℝ) : ℂ) * Complex.I =
        (p.1 : ℂ) * (Complex.cos p.2 + Complex.sin p.2 * Complex.I) := by
      push_cast; ring
    rw [hcomplex, Complex.arg_mul_cos_add_sin_mul_I hrp homega]

/-- Bijection of `crownPolarMap` from any positive-inner-radius polar rectangle
`[rMin, rMax] × (-π, π]` (`0 < rMin`) onto the planar annulus `cartesianCrown rMin rMax`. -/
theorem bijOn_crownPolarMap_Icc_prod_Ioc {rMin rMax : ℝ} (hr : 0 < rMin) :
    Set.BijOn crownPolarMap (Set.Icc rMin rMax ×ˢ Set.Ioc (-Real.pi) Real.pi)
      (cartesianCrown rMin rMax) := by
  refine Set.InvOn.bijOn (f' := crownCartesianToPolar) ⟨?_, ?_⟩ ?_ ?_
  · intro p hp
    exact crownCartesianToPolar_crownPolarMap (lt_of_lt_of_le hr hp.1.1) hp.2
  · intro q _
    exact crownPolarMap_crownCartesianToPolar q
  · intro p hp
    rw [mem_cartesianCrown_iff, norm_crownPolarMap,
      abs_of_pos (lt_of_lt_of_le hr hp.1.1)]
    exact hp.1
  · intro q hq
    rw [mem_cartesianCrown_iff] at hq
    exact ⟨hq, Complex.arg_mem_Ioc _⟩

/-- For `0 ≤ rMars`, `crownPolarMap` restricts to a bijection from `periapsisSearchSpace rMars`
onto the circular annulus `cartesianCrown (rMars + 100) (5 * rMars)`. -/
theorem bijOn_crownPolarMap {rMars : ℝ} (hr : 0 ≤ rMars) :
    Set.BijOn crownPolarMap (periapsisSearchSpace rMars)
      (cartesianCrown (rMars + 100) (5 * rMars)) := by
  rw [periapsisSearchSpace_def]
  exact bijOn_crownPolarMap_Icc_prod_Ioc (by linarith)

/-- Specialization of `bijOn_crownPolarMap` to `marsPeriapsisCrown`. -/
theorem bijOn_crownPolarMap_marsPeriapsisCrown :
    Set.BijOn crownPolarMap marsPeriapsisCrown
      (cartesianCrown (marsRadiusKm + 100) (5 * marsRadiusKm)) := by
  rw [marsPeriapsisCrown_def]
  exact bijOn_crownPolarMap marsRadiusKm_pos.le

/-- Continuous linear Fréchet derivative of `crownPolarCoord` at `(rp, omega)`. -/
noncomputable def crownJacobianCLM (rp omega : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod
    (Real.cos omega • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-rp * Real.sin omega) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (Real.sin omega • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (rp * Real.cos omega) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem crownJacobianCLM_def (rp omega : ℝ) :
    crownJacobianCLM rp omega =
      ContinuousLinearMap.prod
        (Real.cos omega • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-rp * Real.sin omega) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Real.sin omega • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (rp * Real.cos omega) • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp, grind =] theorem crownJacobianCLM_apply (rp omega : ℝ) (h : ℝ × ℝ) :
    crownJacobianCLM rp omega h =
      (Real.cos omega * h.1 + (-rp * Real.sin omega) * h.2,
        Real.sin omega * h.1 + (rp * Real.cos omega) * h.2) := by
  simp [crownJacobianCLM_def, mul_comm]

/-- Exact Fréchet derivative `HasFDerivAt` of `(rp, omega) ↦ (rp * cos omega, rp * sin omega)` on
`ℝ × ℝ`. -/
theorem hasFDerivAt_crownPolarCoord (p : ℝ × ℝ) :
    HasFDerivAt crownPolarCoord (crownJacobianCLM p.1 p.2) p := by
  have hcos : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.cos x.2)
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd
  have hsin : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.sin x.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd
  have h1 := hasFDerivAt_fst.mul hcos
  have h2 := hasFDerivAt_fst.mul hsin
  refine (h1.prodMk h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ Prod.ext ?_ ?_
  · simp [crownJacobianCLM_apply]; ring
  · simp [crownJacobianCLM_apply]; ring

/-- Jacobian determinant of `(rp, omega) ↦ (rp * cos omega, rp * sin omega)`. -/
noncomputable def crownJacobianDet (rp omega : ℝ) : ℝ :=
  Matrix.det ![![Real.cos omega, -rp * Real.sin omega], ![Real.sin omega, rp * Real.cos omega]]

theorem crownJacobianDet_def (rp omega : ℝ) :
    crownJacobianDet rp omega =
      Matrix.det
        ![![Real.cos omega, -rp * Real.sin omega], ![Real.sin omega, rp * Real.cos omega]] := rfl

/-- The $2 \times 2$ matrix in `crownJacobianDet rp omega` agrees entrywise with the Fréchet
derivative `crownJacobianCLM rp omega` evaluated on the standard basis `(1, 0)` and `(0, 1)`. -/
theorem crownJacobianDet_eq_det_fderiv (rp omega : ℝ) :
    crownJacobianDet rp omega =
      Matrix.det ![![(crownJacobianCLM rp omega (1, 0)).1, (crownJacobianCLM rp omega (0, 1)).1],
        ![(crownJacobianCLM rp omega (1, 0)).2, (crownJacobianCLM rp omega (0, 1)).2]] := by
  simp [crownJacobianDet_def]

/-- The polar-to-Cartesian Jacobian determinant equals the periapsis radius `rp` identically. -/
@[simp, grind =] theorem crownJacobianDet_eq (rp omega : ℝ) :
    crownJacobianDet rp omega = rp := by
  rw [crownJacobianDet_def]
  refine (Matrix.det_fin_two _).trans ?_
  dsimp
  linear_combination rp * Real.cos_sq_add_sin_sq omega

/-- Radial area distortion across the Mars search crown: the Cartesian area-element magnification
at the outer radius `5 * marsRadiusKm` strictly exceeds that at the inner radius
`marsRadiusKm + 100` for every argument of periapsis `omega`. -/
theorem crownJacobianDet_mars_inner_lt_outer (omega : ℝ) :
    crownJacobianDet (marsRadiusKm + 100) omega < crownJacobianDet (5 * marsRadiusKm) omega := by
  rw [crownJacobianDet_eq, crownJacobianDet_eq, marsRadiusKm_def]
  norm_num

/-- Exact ratio `4245 / 874` (`> 4`) between outer and inner Cartesian area magnification across
`marsPeriapsisCrown`. -/
theorem crownJacobianDet_mars_outer_div_inner (omega : ℝ) :
    crownJacobianDet (5 * marsRadiusKm) omega / crownJacobianDet (marsRadiusKm + 100) omega =
      4245 / 874 := by
  rw [crownJacobianDet_eq, crownJacobianDet_eq, marsRadiusKm_def]
  norm_num

/-! ### Revolution Period Regressions and Cumulative Propagation Epochs -/

/-- Derivative `b / (2 * √rp)` of `sqrtPeriodModel a b` at any `0 < rp`. -/
theorem hasDerivAt_sqrtPeriodModel (a b : ℝ) {rp : ℝ} (hrp : 0 < rp) :
    HasDerivAt (sqrtPeriodModel a b) (b / (2 * Real.sqrt rp)) rp := by
  have hfn : sqrtPeriodModel a b = fun x ↦ a + b * Real.sqrt x :=
    funext (sqrtPeriodModel_def a b)
  rw [hfn]
  simpa [div_eq_mul_inv, mul_assoc] using ((Real.hasDerivAt_sqrt hrp.ne').const_mul b).const_add a

/-- Derivative `b / rp` of `lnPeriodModel a b` at any `0 < rp`. -/
theorem hasDerivAt_lnPeriodModel (a b : ℝ) {rp : ℝ} (hrp : 0 < rp) :
    HasDerivAt (lnPeriodModel a b) (b / rp) rp := by
  have hfn : lnPeriodModel a b = fun x ↦ a + b * Real.log x :=
    funext (lnPeriodModel_def a b)
  rw [hfn]
  simpa [div_eq_mul_inv] using ((Real.hasDerivAt_log hrp.ne').const_mul b).const_add a

/-- Strict monotonicity of `sqrtPeriodModel a b` on `[0, ∞)` when `0 < b`. -/
theorem strictMonoOn_sqrtPeriodModel (a : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (sqrtPeriodModel a b) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [sqrtPeriodModel_def, sqrtPeriodModel_def]
  linarith [mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hxy) hb]

/-- Strict monotonicity of `lnPeriodModel a b` on `(0, ∞)` when `0 < b`. -/
theorem strictMonoOn_lnPeriodModel (a : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (lnPeriodModel a b) (Set.Ioi 0) := by
  intro x hx y _ hxy
  rw [lnPeriodModel_def, lnPeriodModel_def]
  linarith [mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy) hb]

/-- Strict concavity of `sqrtPeriodModel a b` on `(0, ∞)` when `0 < b`. -/
theorem strictConcaveOn_sqrtPeriodModel (a : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictConcaveOn ℝ (Set.Ioi 0) (sqrtPeriodModel a b) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  simp only [sqrtPeriodModel_def, smul_eq_mul]
  have hconc := Real.strictConcaveOn_sqrt.2 (Set.Ioi_subset_Ici_self hx)
    (Set.Ioi_subset_Ici_self hy) hxy hu hv huv
  simp only [smul_eq_mul] at hconc
  calc
    u * (a + b * Real.sqrt x) + v * (a + b * Real.sqrt y)
      = (u + v) * a + b * (u * Real.sqrt x + v * Real.sqrt y) := by ring
    _ = a + b * (u * Real.sqrt x + v * Real.sqrt y) := by rw [huv, one_mul]
    _ < a + b * Real.sqrt (u * x + v * y) := by
      linarith [mul_lt_mul_of_pos_left hconc hb]

/-- Strict concavity of `lnPeriodModel a b` on `(0, ∞)` when `0 < b`. -/
theorem strictConcaveOn_lnPeriodModel (a : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictConcaveOn ℝ (Set.Ioi 0) (lnPeriodModel a b) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  simp only [lnPeriodModel_def, smul_eq_mul]
  have hconc := strictConcaveOn_log_Ioi.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at hconc
  calc
    u * (a + b * Real.log x) + v * (a + b * Real.log y)
      = (u + v) * a + b * (u * Real.log x + v * Real.log y) := by ring
    _ = a + b * (u * Real.log x + v * Real.log y) := by rw [huv, one_mul]
    _ < a + b * Real.log (u * x + v * y) := by
      linarith [mul_lt_mul_of_pos_left hconc hb]

/-- Uniform lower bound `124 < marsSqrtPeriod p.1` across `marsPeriapsisCrown`. -/
theorem marsSqrtPeriod_gt_of_mem_marsPeriapsisCrown {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) :
    124 < marsSqrtPeriod p.1 := by
  have hrp : 3496 ≤ p.1 := (rp_bounds_of_mem_marsPeriapsisCrown hp).1
  have hsqrt : 59 ≤ Real.sqrt p.1 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 59)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [marsSqrtPeriod_def, sqrtPeriodModel_def]
  linarith

/-- Strict positivity `0 < marsSqrtPeriod p.1` across the entire Mars search space
`marsPeriapsisCrown`. -/
theorem marsSqrtPeriod_pos_of_mem_marsPeriapsisCrown {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) :
    0 < marsSqrtPeriod p.1 :=
  lt_trans (by norm_num) (marsSqrtPeriod_gt_of_mem_marsPeriapsisCrown hp)

/-- Uniform lower bound `4 < marsLnPeriod p.1` across `marsPeriapsisCrown`. -/
theorem four_lt_marsLnPeriod_of_mem_marsPeriapsisCrown {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) :
    4 < marsLnPeriod p.1 := by
  have hrp : 3496 ≤ p.1 := (rp_bounds_of_mem_marsPeriapsisCrown hp).1
  have hexp1 : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp8 : Real.exp 8 < p.1 := by
    have hpow : (Real.exp 1) ^ 8 < (11 / 4 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [show (11 / 4 : ℝ) ^ 8 < 3496 by norm_num]
  have hlog : 8 < Real.log p.1 := by
    rw [← Real.log_exp 8]
    exact Real.log_lt_log (Real.exp_pos 8) hexp8
  rw [marsLnPeriod_def, lnPeriodModel_def]
  linarith

/-- Strict positivity `0 < marsLnPeriod p.1` across the entire Mars search space
`marsPeriapsisCrown`. -/
theorem marsLnPeriod_pos_of_mem_marsPeriapsisCrown {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) :
    0 < marsLnPeriod p.1 :=
  lt_trans (by norm_num) (four_lt_marsLnPeriod_of_mem_marsPeriapsisCrown hp)

/-- Cumulative propagation epoch $T_i(r_p) = t_0 + i \cdot T(r_p)$ after signed integer step `i`
from initial capture epoch `t0`. -/
def periodEpoch (t0 : ℝ) (periodFn : ℝ → ℝ) (i : ℤ) (rp : ℝ) : ℝ :=
  t0 + (i : ℝ) * periodFn rp

theorem periodEpoch_def (t0 : ℝ) (periodFn : ℝ → ℝ) (i : ℤ) (rp : ℝ) :
    periodEpoch t0 periodFn i rp = t0 + (i : ℝ) * periodFn rp := rfl

@[simp, grind =] theorem periodEpoch_zero (t0 : ℝ) (periodFn : ℝ → ℝ) (rp : ℝ) :
    periodEpoch t0 periodFn 0 rp = t0 := by
  simp [periodEpoch_def]

/-- Signed per-step propagation duration `T_i(r_p) - T_{i - sgn(i)}(r_p) = sgn(i) * T(r_p)`. -/
theorem periodEpoch_sub_prevStep (t0 : ℝ) (periodFn : ℝ → ℝ) (i : ℤ) (rp : ℝ) :
    periodEpoch t0 periodFn i rp - periodEpoch t0 periodFn (prevStep i) rp =
      (intSign i : ℝ) * periodFn rp := by
  rw [periodEpoch_def, periodEpoch_def, prevStep_def]
  push_cast
  ring

/-- For every nonzero step `i ≠ 0` and nonnegative period `0 ≤ periodFn rp`, the absolute step
duration between `prevStep i` and `i` equals `periodFn rp`. -/
theorem abs_periodEpoch_sub_prevStep (t0 : ℝ) {periodFn : ℝ → ℝ} {rp : ℝ}
    (hperiod : 0 ≤ periodFn rp) {i : ℤ} (hi : i ≠ 0) :
    |periodEpoch t0 periodFn i rp - periodEpoch t0 periodFn (prevStep i) rp| = periodFn rp := by
  rw [periodEpoch_sub_prevStep, abs_mul, abs_of_nonneg hperiod]
  rcases hi.lt_or_gt with h | h
  · simp [intSign_of_neg h]
  · simp [intSign_of_pos h]

/-- Strict monotonicity of `i ↦ periodEpoch t0 periodFn i rp` whenever `0 < periodFn rp`. -/
theorem strictMono_periodEpoch_of_pos (t0 : ℝ) {periodFn : ℝ → ℝ} {rp : ℝ}
    (hpos : 0 < periodFn rp) : StrictMono (fun i : ℤ ↦ periodEpoch t0 periodFn i rp) := by
  intro i j hij
  dsimp only
  rw [periodEpoch_def, periodEpoch_def]
  linarith [mul_lt_mul_of_pos_right (Int.cast_lt.mpr hij) hpos]

/-- Strict monotonicity of the Mars logarithmic cumulative epoch `i ↦ periodEpoch t0 marsLnPeriod
i p.1` at every point `p ∈ marsPeriapsisCrown`. -/
theorem strictMono_periodEpoch_marsLnPeriod (t0 : ℝ) {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) :
    StrictMono (fun i : ℤ ↦ periodEpoch t0 marsLnPeriod i p.1) :=
  strictMono_periodEpoch_of_pos t0 (marsLnPeriod_pos_of_mem_marsPeriapsisCrown hp)

/-- Strict monotonicity of the Mars square-root cumulative epoch
`i ↦ periodEpoch t0 marsSqrtPeriod i p.1` at every point `p ∈ marsPeriapsisCrown`. -/
theorem strictMono_periodEpoch_marsSqrtPeriod (t0 : ℝ) {p : ℝ × ℝ} (hp : p ∈ marsPeriapsisCrown) :
    StrictMono (fun i : ℤ ↦ periodEpoch t0 marsSqrtPeriod i p.1) :=
  strictMono_periodEpoch_of_pos t0 (marsSqrtPeriod_pos_of_mem_marsPeriapsisCrown hp)

/-! ### Ordinary-Least-Squares Optimality for Transformed Period Regressions -/

/-- Sum of squared residuals $\sum_{(x, y) \in \mathrm{pts}} (y - (a + b \varphi(x)))^2$ for the
affine-in-parameters regression model $x \mapsto a + b \varphi(x)$ on a finite dataset `pts`. -/
def olsSSE (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) (a b : ℝ) : ℝ :=
  ∑ d ∈ pts, (d.2 - (a + b * φ d.1)) ^ 2

theorem olsSSE_def (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) (a b : ℝ) :
    olsSSE φ pts a b = ∑ d ∈ pts, (d.2 - (a + b * φ d.1)) ^ 2 := rfl

/-- Nonnegativity of the sum of squared residuals `olsSSE`. -/
theorem olsSSE_nonneg (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) (a b : ℝ) : 0 ≤ olsSSE φ pts a b :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact Pythagorean residual decomposition: when `(a, b)` satisfies the two OLS normal equations
on `pts`, every alternative parameter pair `(a', b')` has squared error equal to `olsSSE φ pts a b`
plus the squared discrepancy sum `∑ d ∈ pts, ((a - a') + (b - b') * φ d.1) ^ 2`. -/
theorem olsSSE_eq_add_sq_of_normal_eq {φ : ℝ → ℝ} {pts : Finset (ℝ × ℝ)} {a b : ℝ}
    (hsum : ∑ d ∈ pts, (d.2 - (a + b * φ d.1)) = 0)
    (hfsum : ∑ d ∈ pts, φ d.1 * (d.2 - (a + b * φ d.1)) = 0) (a' b' : ℝ) :
    olsSSE φ pts a' b' =
      olsSSE φ pts a b + ∑ d ∈ pts, ((a - a') + (b - b') * φ d.1) ^ 2 := by
  rw [olsSSE_def, olsSSE_def]
  have hterm : ∀ d : ℝ × ℝ,
      (d.2 - (a' + b' * φ d.1)) ^ 2 =
        (d.2 - (a + b * φ d.1)) ^ 2 +
          ((a - a') + (b - b') * φ d.1) ^ 2 +
          (2 * (a - a') * (d.2 - (a + b * φ d.1)) +
            2 * (b - b') * (φ d.1 * (d.2 - (a + b * φ d.1)))) := fun d ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hfsum, mul_zero, add_zero]

/-- Normal-equation global optimality: if `(a, b)` satisfies the two OLS normal equations on `pts`,
then `(a, b)` globally minimizes `olsSSE φ pts` over all `(a', b') : ℝ × ℝ`. -/
theorem olsSSE_le_of_normal_eq {φ : ℝ → ℝ} {pts : Finset (ℝ × ℝ)} {a b : ℝ}
    (hsum : ∑ d ∈ pts, (d.2 - (a + b * φ d.1)) = 0)
    (hfsum : ∑ d ∈ pts, φ d.1 * (d.2 - (a + b * φ d.1)) = 0) (a' b' : ℝ) :
    olsSSE φ pts a b ≤ olsSSE φ pts a' b' := by
  rw [olsSSE_eq_add_sq_of_normal_eq hsum hfsum a' b']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sample mean $\bar{\varphi} = |S|^{-1} \sum_{(x, y) \in S} \varphi(x)$ of the transformed
predictor on `pts`. -/
noncomputable def olsMeanX (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) : ℝ :=
  (∑ d ∈ pts, φ d.1) / (pts.card : ℝ)
theorem olsMeanX_def (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) :
    olsMeanX φ pts = (∑ d ∈ pts, φ d.1) / (pts.card : ℝ) := rfl

/-- Sample mean $\bar{y} = |S|^{-1} \sum_{(x, y) \in S} y$ of the response on `pts`. -/
noncomputable def olsMeanY (pts : Finset (ℝ × ℝ)) : ℝ := (∑ d ∈ pts, d.2) / (pts.card : ℝ)
theorem olsMeanY_def (pts : Finset (ℝ × ℝ)) :
    olsMeanY pts = (∑ d ∈ pts, d.2) / (pts.card : ℝ) := rfl

/-- Centered sum of squares $S_{\varphi\varphi} = \sum (\varphi(x) - \bar{\varphi})^2$ of the
transformed predictor on `pts`. -/
noncomputable def olsSxx (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) : ℝ :=
  ∑ d ∈ pts, (φ d.1 - olsMeanX φ pts) ^ 2
theorem olsSxx_def (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) :
    olsSxx φ pts = ∑ d ∈ pts, (φ d.1 - olsMeanX φ pts) ^ 2 := rfl

/-- Nonnegativity of `olsSxx φ pts`. -/
theorem olsSxx_nonneg (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) : 0 ≤ olsSxx φ pts :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Centered cross-product
$S_{\varphi y} = \sum_{(x, y) \in S} (\varphi(x) - \bar{\varphi})(y - \bar{y})$ on `pts`. -/
noncomputable def olsSxy (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) : ℝ :=
  ∑ d ∈ pts, (φ d.1 - olsMeanX φ pts) * (d.2 - olsMeanY pts)
theorem olsSxy_def (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) :
    olsSxy φ pts = ∑ d ∈ pts, (φ d.1 - olsMeanX φ pts) * (d.2 - olsMeanY pts) := rfl

/-- Closed-form ordinary-least-squares slope $\hat{b} = S_{\varphi y} / S_{\varphi\varphi}$. -/
noncomputable def olsSlope (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) : ℝ :=
  olsSxy φ pts / olsSxx φ pts
theorem olsSlope_def (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) :
    olsSlope φ pts = olsSxy φ pts / olsSxx φ pts := rfl

/-- Closed-form ordinary-least-squares intercept $\hat{a} = \bar{y} - \hat{b} \bar{\varphi}$. -/
noncomputable def olsIntercept (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) : ℝ :=
  olsMeanY pts - olsSlope φ pts * olsMeanX φ pts
theorem olsIntercept_def (φ : ℝ → ℝ) (pts : Finset (ℝ × ℝ)) :
    olsIntercept φ pts = olsMeanY pts - olsSlope φ pts * olsMeanX φ pts := rfl

private lemma sum_sub_olsMeanX (φ : ℝ → ℝ) {pts : Finset (ℝ × ℝ)} (hne : pts.Nonempty) :
    ∑ d ∈ pts, (φ d.1 - olsMeanX φ pts) = 0 := by
  have hcard : (pts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, olsMeanX_def,
    mul_div_cancel₀ _ hcard, sub_self]

private lemma sum_sub_olsMeanY {pts : Finset (ℝ × ℝ)} (hne : pts.Nonempty) :
    ∑ d ∈ pts, (d.2 - olsMeanY pts) = 0 := by
  have hcard : (pts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, olsMeanY_def,
    mul_div_cancel₀ _ hcard, sub_self]

/-- Exact characterization of non-vanishing feature variance `olsSxx φ pts ≠ 0`: `pts` contains at
least two data points with distinct transformed predictor values `φ d₁.1 ≠ φ d₂.1`. -/
theorem olsSxx_ne_zero_iff {φ : ℝ → ℝ} {pts : Finset (ℝ × ℝ)} :
    olsSxx φ pts ≠ 0 ↔ ∃ d₁ ∈ pts, ∃ d₂ ∈ pts, φ d₁.1 ≠ φ d₂.1 := by
  refine ⟨fun hne ↦ ?_, fun ⟨d₁, hd₁, d₂, hd₂, hdiff⟩ hzero ↦ ?_⟩
  · contrapose! hne
    rcases pts.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
    · simp [olsSxx_def]
    · have hcard : (pts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨d₀, hd₀⟩).ne'
      have hmean : olsMeanX φ pts = φ d₀.1 := by
        rw [olsMeanX_def, Finset.sum_congr rfl fun d hd ↦ hne d hd d₀ hd₀, Finset.sum_const,
          nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
      rw [olsSxx_def]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [hmean, hne d hd d₀ hd₀, sub_self, sq, mul_zero]
  · rw [olsSxx_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hzero
    have h1 : φ d₁.1 = olsMeanX φ pts := sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero d₁ hd₁))
    have h2 : φ d₂.1 = olsMeanX φ pts := sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero d₂ hd₂))
    exact hdiff (h1.trans h2.symm)

/-- First OLS normal equation for `olsIntercept` and `olsSlope` whenever `olsSxx φ pts ≠ 0`. -/
theorem ols_normal_eq_sum {φ : ℝ → ℝ} {pts : Finset (ℝ × ℝ)} (hSxx : olsSxx φ pts ≠ 0) :
    ∑ d ∈ pts, (d.2 - (olsIntercept φ pts + olsSlope φ pts * φ d.1)) = 0 := by
  obtain ⟨d₁, hd₁, -⟩ := olsSxx_ne_zero_iff.mp hSxx
  have hne : pts.Nonempty := ⟨d₁, hd₁⟩
  have hrew : ∀ d : ℝ × ℝ,
      d.2 - (olsIntercept φ pts + olsSlope φ pts * φ d.1) =
        (d.2 - olsMeanY pts) - olsSlope φ pts * (φ d.1 - olsMeanX φ pts) := fun d ↦ by
    rw [olsIntercept_def]; ring
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_olsMeanY hne,
    sum_sub_olsMeanX φ hne, mul_zero, sub_zero]

/-- Second OLS normal equation for `olsIntercept` and `olsSlope` whenever `olsSxx φ pts ≠ 0`. -/
theorem ols_normal_eq_feature_sum {φ : ℝ → ℝ} {pts : Finset (ℝ × ℝ)} (hSxx : olsSxx φ pts ≠ 0) :
    ∑ d ∈ pts, φ d.1 * (d.2 - (olsIntercept φ pts + olsSlope φ pts * φ d.1)) = 0 := by
  have hsum := ols_normal_eq_sum hSxx
  have hsplit : ∀ d : ℝ × ℝ,
      φ d.1 * (d.2 - (olsIntercept φ pts + olsSlope φ pts * φ d.1)) =
        ((φ d.1 - olsMeanX φ pts) * (d.2 - olsMeanY pts) -
          olsSlope φ pts * (φ d.1 - olsMeanX φ pts) ^ 2) +
          olsMeanX φ pts * (d.2 - (olsIntercept φ pts + olsSlope φ pts * φ d.1)) := fun d ↦ by
    rw [olsIntercept_def]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← olsSxy_def, ← olsSxx_def, olsSlope_def,
    div_mul_cancel₀ _ hSxx, sub_self]

/-- Closed-form OLS global optimality: when `olsSxx φ pts ≠ 0`, `(olsIntercept φ pts,
olsSlope φ pts)` minimizes `olsSSE φ pts` over all `(a', b') : ℝ × ℝ`. -/
theorem olsSSE_olsIntercept_olsSlope_le {φ : ℝ → ℝ} {pts : Finset (ℝ × ℝ)}
    (hSxx : olsSxx φ pts ≠ 0) (a' b' : ℝ) :
    olsSSE φ pts (olsIntercept φ pts) (olsSlope φ pts) ≤ olsSSE φ pts a' b' :=
  olsSSE_le_of_normal_eq (ols_normal_eq_sum hSxx) (ols_normal_eq_feature_sum hSxx) a' b'

/-- Strict global uniqueness of the closed-form OLS minimizer when `olsSxx φ pts ≠ 0`. -/
theorem olsSSE_olsIntercept_olsSlope_lt_of_ne {φ : ℝ → ℝ} {pts : Finset (ℝ × ℝ)}
    (hSxx : olsSxx φ pts ≠ 0) {a' b' : ℝ}
    (hne : (a', b') ≠ (olsIntercept φ pts, olsSlope φ pts)) :
    olsSSE φ pts (olsIntercept φ pts) (olsSlope φ pts) < olsSSE φ pts a' b' := by
  rw [olsSSE_eq_add_sq_of_normal_eq (ols_normal_eq_sum hSxx) (ols_normal_eq_feature_sum hSxx) a' b']
  refine lt_add_of_pos_right _ ?_
  by_contra! hle
  have hzero : ∑ d ∈ pts, ((olsIntercept φ pts - a') + (olsSlope φ pts - b') * φ d.1) ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hzero
  obtain ⟨d₁, hd₁, d₂, hd₂, hdiff⟩ := olsSxx_ne_zero_iff.mp hSxx
  have heq1 : (olsIntercept φ pts - a') + (olsSlope φ pts - b') * φ d₁.1 = 0 :=
    sq_eq_zero_iff.mp (hzero d₁ hd₁)
  have heq2 : (olsIntercept φ pts - a') + (olsSlope φ pts - b') * φ d₂.1 = 0 :=
    sq_eq_zero_iff.mp (hzero d₂ hd₂)
  have hb_sub : (olsSlope φ pts - b') * (φ d₁.1 - φ d₂.1) = 0 := by linarith
  have hb : b' = olsSlope φ pts := by
    rcases mul_eq_zero.mp hb_sub with hb0 | hφ0
    · linarith
    · exact False.elim (hdiff (sub_eq_zero.mp hφ0))
  have ha : a' = olsIntercept φ pts := by subst hb; linarith
  exact hne (Prod.ext ha hb)

/-- Specialization of closed-form OLS optimality to the square-root period regression model
`sqrtPeriodModel`: for any dataset `pts` containing two points with distinct nonnegative periapsis
radii, `(olsIntercept Real.sqrt pts, olsSlope Real.sqrt pts)` globally minimizes the squared
residual sum of `sqrtPeriodModel`. -/
theorem olsSSE_sqrtPeriodModel_optimal {pts : Finset (ℝ × ℝ)} {d₁ d₂ : ℝ × ℝ}
    (hd₁ : d₁ ∈ pts) (hd₂ : d₂ ∈ pts) (hr₁ : 0 ≤ d₁.1) (hr₂ : 0 ≤ d₂.1) (hne : d₁.1 ≠ d₂.1)
    (a' b' : ℝ) :
    ∑ d ∈ pts,
        (d.2 - sqrtPeriodModel (olsIntercept Real.sqrt pts) (olsSlope Real.sqrt pts) d.1) ^ 2 ≤
      ∑ d ∈ pts, (d.2 - sqrtPeriodModel a' b' d.1) ^ 2 := by
  have hsqrt_ne : Real.sqrt d₁.1 ≠ Real.sqrt d₂.1 := fun h ↦
    hne (by rw [← Real.sq_sqrt hr₁, ← Real.sq_sqrt hr₂, h])
  have hSxx : olsSxx Real.sqrt pts ≠ 0 :=
    olsSxx_ne_zero_iff.mpr ⟨d₁, hd₁, d₂, hd₂, hsqrt_ne⟩
  simpa only [sqrtPeriodModel_def, olsSSE_def] using olsSSE_olsIntercept_olsSlope_le hSxx a' b'

end Dynamics.BallisticCapture
