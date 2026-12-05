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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2307_15129.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Target-Centered Reference Frames, Photogravitational N-Body Dynamics, and Nondimensionalization

Orthonormal frame geometry of the frozen radial-tangential-normal inertial triad, cannonball solar
radiation pressure, inertial-to-target-centered derivation and photogravitational decomposition of
the restricted $N$-body equations of motion, scalar potential gradient and real-analytic regularity
on the open non-collision configuration domain, and nondimensionalization scaling calculus for
ballistic capture around Mars.

## Main declarations

* `Dynamics.BallisticCapture.RTNFrame.norm_ex`, `Dynamics.BallisticCapture.RTNFrame.norm_ey`,
  `Dynamics.BallisticCapture.RTNFrame.norm_ez`,
  `Dynamics.BallisticCapture.RTNFrame.det_basisMatrix`:
  unit-norm, pairwise orthogonality, dextral cross-product, and determinant-one orientation
  identities for any `RTNFrame`.
* `Dynamics.BallisticCapture.RTNFrame.orthonormalBasis`,
  `Dynamics.BallisticCapture.RTNFrame.coordEquiv`,
  `Dynamics.BallisticCapture.RTNFrame.hasDerivAt_coordEquiv_second`:
  orthonormal basis and linear isometric coordinate equivalence of a frozen `RTNFrame`, commuting
  with first and second time derivatives, evaluated explicitly on `marsSunRTNFrame`.
* `Dynamics.BallisticCapture.solarRadiationConst_solarLuminosity`,
  `Dynamics.BallisticCapture.marsCubeSatSolarQ_pos`,
  `Dynamics.BallisticCapture.marsCubeSatSRPGain_pos`:
  exact $4\pi$-cancellation and strict positivity of solar radiation pressure constants.
* `Dynamics.BallisticCapture.hasDerivAt_targetCentered_eom`,
  `Dynamics.BallisticCapture.eomAccel_photogravitational_decomp`:
  derivation of the target-centered restricted $N$-body equations of motion from inertial
  spacecraft and target accelerations, and photogravitational direct-solar decomposition.
* `Dynamics.BallisticCapture.nonCollisionSet`, `Dynamics.BallisticCapture.isOpen_nonCollisionSet`,
  `Dynamics.BallisticCapture.eomPotential`, `Dynamics.BallisticCapture.hasFDerivAt_eomPotential`,
  `Dynamics.BallisticCapture.contDiffOn_eomAccel`:
  open non-collision domain, instantaneous scalar potential with negative gradient `eomAccel`, and
  $C^\omega$ / $C^\infty$ / $C^{k+1}$ smoothness on arbitrary and Mars eight-body configurations.
* `Dynamics.BallisticCapture.NondimUnits.tu_sq_mul_mu`,
  `Dynamics.BallisticCapture.nondimTrajectory`, `Dynamics.BallisticCapture.nondimVelocity`,
  `Dynamics.BallisticCapture.eomAccel_nondim_scaling`,
  `Dynamics.BallisticCapture.nondim_eom_trajectory_iff`,
  `Dynamics.BallisticCapture.marsNondimUnits_eom_trajectory_iff`:
  nondimensional unit identities, dimensionless trajectory rescaling, exact acceleration scaling,
  and chain-rule trajectory equivalence instantiated on `marsNondimUnits`.

## Source correspondence

Formalizes the dynamical model and nondimensionalization theory of T. Caleb, G. Merisio,
P. Di Lizia, and F. Topputo, *Stable sets mapping with Taylor differential algebra with application
to ballistic capture orbits around Mars*, `arXiv:2307.15129v1`: ,
, , , .

## Formalization Notes

None.
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace

namespace Dynamics.BallisticCapture

/-! ### Frozen RTN Orthonormal Triad, Dextral Orientation, and Coordinate Isometry -/

private lemma inner_space3D (u v : Space3D) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma norm_sq_space3D (u : Space3D) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_space3D]; ring

/-- Scalar triple product identity expressing the determinant of three row vectors in `Space3D`
as the Euclidean inner product with `cross3`. -/
theorem det_triple_eq_inner_cross3 (u v w : Space3D) :
    Matrix.det ![WithLp.equiv 2 (Fin 3 → ℝ) u, WithLp.equiv 2 (Fin 3 → ℝ) v,
      WithLp.equiv 2 (Fin 3 → ℝ) w] = ⟪u, cross3 v w⟫_ℝ := by
  have hof : ∀ x : Space3D, WithLp.equiv 2 (Fin 3 → ℝ) x = x.ofLp := fun _ ↦ rfl
  refine (Matrix.det_fin_three _).trans ?_
  rw [inner_space3D, cross3_apply_zero, cross3_apply_one, cross3_apply_two, hof, hof, hof]
  dsimp; ring

/-- The radial basis vector `F.ex` of an `RTNFrame` has unit Euclidean norm. -/
@[simp, grind =] theorem RTNFrame.norm_ex (F : RTNFrame) : ‖F.ex‖ = 1 := by
  rw [F.ex_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr F.rPT_ne_zero)]

/-- The normal basis vector `F.ez` of an `RTNFrame` has unit Euclidean norm. -/
@[simp, grind =] theorem RTNFrame.norm_ez (F : RTNFrame) : ‖F.ez‖ = 1 := by
  rw [F.ez_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr F.angMom_ne_zero)]

/-- Orthogonality of the radial and normal basis vectors `F.ex` and `F.ez`. -/
@[simp, grind =] theorem RTNFrame.inner_ex_ez (F : RTNFrame) : ⟪F.ex, F.ez⟫_ℝ = 0 := by
  rw [F.ex_def, F.ez_def, F.angMom_def, real_inner_smul_left, real_inner_smul_right,
    inner_self_cross3, mul_zero, mul_zero]

@[simp, grind =] theorem RTNFrame.inner_ez_ex (F : RTNFrame) : ⟪F.ez, F.ex⟫_ℝ = 0 := by
  rw [real_inner_comm, F.inner_ex_ez]

/-- The tangential basis vector `F.ey = cross3 F.ez F.ex` has unit Euclidean norm. -/
@[simp, grind =] theorem RTNFrame.norm_ey (F : RTNFrame) : ‖F.ey‖ = 1 := by
  have hsq : ‖F.ey‖ ^ 2 = 1 := by
    have hlag := norm_cross3_sq_add_inner_sq F.ez F.ex
    rw [← F.ey_def, F.inner_ez_ex, F.norm_ez, F.norm_ex] at hlag
    linarith
  nlinarith [norm_nonneg F.ey]

/-- Nonzeroness of the radial basis vector `F.ex`. -/
theorem RTNFrame.ex_ne_zero (F : RTNFrame) : F.ex ≠ 0 := norm_ne_zero_iff.mp (by simp)

/-- Nonzeroness of the tangential basis vector `F.ey`. -/
theorem RTNFrame.ey_ne_zero (F : RTNFrame) : F.ey ≠ 0 := norm_ne_zero_iff.mp (by simp)

/-- Nonzeroness of the normal basis vector `F.ez`. -/
theorem RTNFrame.ez_ne_zero (F : RTNFrame) : F.ez ≠ 0 := norm_ne_zero_iff.mp (by simp)

/-- Orthogonality of the radial and tangential basis vectors `F.ex` and `F.ey`. -/
@[simp, grind =] theorem RTNFrame.inner_ex_ey (F : RTNFrame) : ⟪F.ex, F.ey⟫_ℝ = 0 := by
  rw [F.ey_def, inner_cross3_self]

@[simp, grind =] theorem RTNFrame.inner_ey_ex (F : RTNFrame) : ⟪F.ey, F.ex⟫_ℝ = 0 := by
  rw [real_inner_comm, F.inner_ex_ey]

/-- Orthogonality of the tangential and normal basis vectors `F.ey` and `F.ez`. -/
@[simp, grind =] theorem RTNFrame.inner_ey_ez (F : RTNFrame) : ⟪F.ey, F.ez⟫_ℝ = 0 := by
  rw [real_inner_comm, F.ey_def, inner_self_cross3]

@[simp, grind =] theorem RTNFrame.inner_ez_ey (F : RTNFrame) : ⟪F.ez, F.ey⟫_ℝ = 0 := by
  rw [real_inner_comm, F.inner_ey_ez]

/-- Cyclic dextral cross-product identity `cross3 F.ez F.ex = F.ey`. -/
@[simp, grind =] theorem RTNFrame.cross3_ez_ex (F : RTNFrame) : cross3 F.ez F.ex = F.ey :=
  F.ey_def.symm

/-- Cyclic dextral cross-product identity `cross3 F.ex F.ey = F.ez`. -/
@[simp, grind =] theorem RTNFrame.cross3_ex_ey (F : RTNFrame) : cross3 F.ex F.ey = F.ez := by
  rw [F.ey_def, cross3_cross3_right, real_inner_self_eq_norm_sq, F.norm_ex, F.inner_ex_ez]; simp

/-- Cyclic dextral cross-product identity `cross3 F.ey F.ez = F.ex`. -/
@[simp, grind =] theorem RTNFrame.cross3_ey_ez (F : RTNFrame) : cross3 F.ey F.ez = F.ex := by
  rw [cross3_anticomm, F.ey_def, cross3_cross3_right, real_inner_self_eq_norm_sq,
    F.norm_ez, F.inner_ez_ex]
  simp

@[simp, grind =] theorem RTNFrame.cross3_ey_ex (F : RTNFrame) : cross3 F.ey F.ex = -F.ez := by
  rw [cross3_anticomm, F.cross3_ex_ey]

@[simp, grind =] theorem RTNFrame.cross3_ez_ey (F : RTNFrame) : cross3 F.ez F.ey = -F.ex := by
  rw [cross3_anticomm, F.cross3_ey_ez]

@[simp, grind =] theorem RTNFrame.cross3_ex_ez (F : RTNFrame) : cross3 F.ex F.ez = -F.ey := by
  rw [cross3_anticomm, F.cross3_ez_ex]

/-- The basis matrix of `(F.ex, F.ey, F.ez)` has determinant `1`, confirming right-handed
orientation of the frozen `RTNFrame` triad. -/
theorem RTNFrame.det_basisMatrix (F : RTNFrame) :
    Matrix.det ![WithLp.equiv 2 (Fin 3 → ℝ) F.ex, WithLp.equiv 2 (Fin 3 → ℝ) F.ey,
      WithLp.equiv 2 (Fin 3 → ℝ) F.ez] = 1 := by
  rw [det_triple_eq_inner_cross3, F.cross3_ey_ez, real_inner_self_eq_norm_sq, F.norm_ex, one_pow]

/-- Orthonormality of the indexed triad `![F.ex, F.ey, F.ez]` in `Space3D`. -/
theorem RTNFrame.orthonormal_triad (F : RTNFrame) : Orthonormal ℝ ![F.ex, F.ey, F.ez] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- Dextral orthonormal basis `(F.ex, F.ey, F.ez)` of `Space3D` associated to `F : RTNFrame`. -/
noncomputable def RTNFrame.orthonormalBasis (F : RTNFrame) : OrthonormalBasis (Fin 3) ℝ Space3D :=
  (basisOfLinearIndependentOfCardEqFinrank F.orthonormal_triad.linearIndependent
    (by simp)).toOrthonormalBasis
    (by simp [coe_basisOfLinearIndependentOfCardEqFinrank, F.orthonormal_triad])

/-- Underlying vector family of `F.orthonormalBasis`. -/
theorem RTNFrame.coe_orthonormalBasis (F : RTNFrame) :
    ⇑F.orthonormalBasis = ![F.ex, F.ey, F.ez] := by
  rw [RTNFrame.orthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank]

@[simp, grind =] theorem RTNFrame.orthonormalBasis_zero (F : RTNFrame) :
    F.orthonormalBasis 0 = F.ex := by rw [F.coe_orthonormalBasis]; rfl

@[simp, grind =] theorem RTNFrame.orthonormalBasis_one (F : RTNFrame) :
    F.orthonormalBasis 1 = F.ey := by rw [F.coe_orthonormalBasis]; rfl

@[simp, grind =] theorem RTNFrame.orthonormalBasis_two (F : RTNFrame) :
    F.orthonormalBasis 2 = F.ez := by rw [F.coe_orthonormalBasis]; rfl

/-- Linear isometric coordinate map sending a target-centered vector in `Space3D` to its
coordinates `(x, y, z)` in the frozen `RTNFrame` orthonormal basis `(F.ex, F.ey, F.ez)`. -/
noncomputable def RTNFrame.coordEquiv (F : RTNFrame) : Space3D ≃ₗᵢ[ℝ] Space3D :=
  F.orthonormalBasis.repr

theorem RTNFrame.coordEquiv_def (F : RTNFrame) : F.coordEquiv = F.orthonormalBasis.repr := rfl

@[simp, grind =] theorem RTNFrame.coordEquiv_apply_zero (F : RTNFrame) (u : Space3D) :
    F.coordEquiv u 0 = ⟪F.ex, u⟫_ℝ := by
  rw [F.coordEquiv_def, OrthonormalBasis.repr_apply_apply, F.orthonormalBasis_zero]

@[simp, grind =] theorem RTNFrame.coordEquiv_apply_one (F : RTNFrame) (u : Space3D) :
    F.coordEquiv u 1 = ⟪F.ey, u⟫_ℝ := by
  rw [F.coordEquiv_def, OrthonormalBasis.repr_apply_apply, F.orthonormalBasis_one]

@[simp, grind =] theorem RTNFrame.coordEquiv_apply_two (F : RTNFrame) (u : Space3D) :
    F.coordEquiv u 2 = ⟪F.ez, u⟫_ℝ := by
  rw [F.coordEquiv_def, OrthonormalBasis.repr_apply_apply, F.orthonormalBasis_two]

/-- Explicit expansion of `F.coordEquiv.symm` along `(F.ex, F.ey, F.ez)`. -/
theorem RTNFrame.coordEquiv_symm_apply (F : RTNFrame) (c : Space3D) :
    F.coordEquiv.symm c = c 0 • F.ex + c 1 • F.ey + c 2 • F.ez := by
  rw [F.coordEquiv_def, ← F.orthonormalBasis.sum_repr_symm c, Fin.sum_univ_three,
    F.orthonormalBasis_zero, F.orthonormalBasis_one, F.orthonormalBasis_two]

@[simp] theorem RTNFrame.coordEquiv_ex (F : RTNFrame) :
    F.coordEquiv F.ex = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0] := by
  ext i; fin_cases i <;> simp

@[simp] theorem RTNFrame.coordEquiv_ey (F : RTNFrame) :
    F.coordEquiv F.ey = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0] := by
  ext i; fin_cases i <;> simp

@[simp] theorem RTNFrame.coordEquiv_ez (F : RTNFrame) :
    F.coordEquiv F.ez = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1] := by
  ext i; fin_cases i <;> simp

/-- Orientation-preserving equivariance of `cross3` under `F.coordEquiv`. -/
theorem RTNFrame.coordEquiv_cross3 (F : RTNFrame) (u v : Space3D) :
    F.coordEquiv (cross3 u v) = cross3 (F.coordEquiv u) (F.coordEquiv v) := by
  obtain ⟨u', rfl⟩ := F.coordEquiv.symm.surjective u
  obtain ⟨v', rfl⟩ := F.coordEquiv.symm.surjective v
  rw [F.coordEquiv.apply_symm_apply, F.coordEquiv.apply_symm_apply,
    F.coordEquiv_symm_apply u', F.coordEquiv_symm_apply v']
  simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
    cross3_self, smul_zero, add_zero, zero_add, F.cross3_ex_ey, F.cross3_ey_ez, F.cross3_ez_ex,
    F.cross3_ey_ex, F.cross3_ez_ey, F.cross3_ex_ez, smul_neg, map_add, map_smul, map_neg,
    F.coordEquiv_ex, F.coordEquiv_ey, F.coordEquiv_ez]
  ext i; fin_cases i <;> simp <;> ring

/-- Because an `RTNFrame` is frozen at epoch, its coordinate isometry `F.coordEquiv` commutes
with time differentiation. -/
theorem RTNFrame.hasDerivAt_coordEquiv (F : RTNFrame) {r : ℝ → Space3D} {v : Space3D} {t : ℝ}
    (hr : HasDerivAt r v t) :
    HasDerivAt (fun s ↦ F.coordEquiv (r s)) (F.coordEquiv v) t :=
  F.coordEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hr

/-- Equivalence of time differentiability in inertial target-centered coordinates and in frozen
`RTNFrame` coordinates. -/
theorem RTNFrame.hasDerivAt_coordEquiv_iff (F : RTNFrame) {r : ℝ → Space3D} {v : Space3D}
    {t : ℝ} :
    HasDerivAt (fun s ↦ F.coordEquiv (r s)) (F.coordEquiv v) t ↔ HasDerivAt r v t := by
  refine ⟨fun h ↦ ?_, F.hasDerivAt_coordEquiv⟩
  simpa [Function.comp_def] using
    F.coordEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- Frozen-epoch commutation of `F.coordEquiv` with both first and second time derivatives,
expressing the absence of Coriolis and centrifugal terms in the frozen inertial frame. -/
theorem RTNFrame.hasDerivAt_coordEquiv_second (F : RTNFrame) {r v : ℝ → Space3D} {a : Space3D}
    {t : ℝ} (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ F.coordEquiv (r s)) (F.coordEquiv (v t)) t ∧
      HasDerivAt (fun s ↦ F.coordEquiv (v s)) (F.coordEquiv a) t :=
  ⟨F.hasDerivAt_coordEquiv hr, F.hasDerivAt_coordEquiv hv⟩

/-- Specific orbital angular momentum of the concrete `marsSunRTNFrame`. -/
@[simp] theorem marsSunRTNFrame_angMom :
    marsSunRTNFrame.angMom = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 5486496544] := by
  rw [RTNFrame.angMom_def, marsSunRTNFrame_rPT, marsSunRTNFrame_vPT]
  ext i; fin_cases i <;> simp
  norm_num

/-- Radial unit basis vector `ex = (1, 0, 0)` of `marsSunRTNFrame`. -/
@[simp] theorem marsSunRTNFrame_ex :
    marsSunRTNFrame.ex = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0] := by
  have hnorm : ‖marsSunRTNFrame.rPT‖ = 227939200 := by
    have hsq : ‖marsSunRTNFrame.rPT‖ ^ 2 = (227939200 : ℝ) ^ 2 := by
      rw [norm_sq_space3D, marsSunRTNFrame_rPT]; simp
    nlinarith [norm_nonneg marsSunRTNFrame.rPT]
  rw [RTNFrame.ex_def, hnorm, marsSunRTNFrame_rPT]
  ext i; fin_cases i <;> simp

/-- Normal unit basis vector `ez = (0, 0, 1)` of `marsSunRTNFrame`. -/
@[simp] theorem marsSunRTNFrame_ez :
    marsSunRTNFrame.ez = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1] := by
  have hnorm : ‖marsSunRTNFrame.angMom‖ = 5486496544 := by
    have hsq : ‖marsSunRTNFrame.angMom‖ ^ 2 = (5486496544 : ℝ) ^ 2 := by
      rw [norm_sq_space3D, marsSunRTNFrame_angMom]; simp
    nlinarith [norm_nonneg marsSunRTNFrame.angMom]
  rw [RTNFrame.ez_def, hnorm, marsSunRTNFrame_angMom]
  ext i; fin_cases i <;> simp

/-- Tangential unit basis vector `ey = (0, 1, 0)` of `marsSunRTNFrame`. -/
@[simp] theorem marsSunRTNFrame_ey :
    marsSunRTNFrame.ey = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0] := by
  rw [RTNFrame.ey_def, marsSunRTNFrame_ez, marsSunRTNFrame_ex]
  ext i; fin_cases i <;> simp

/-! ### Cannonball Solar Radiation Pressure and Restricted N-Body Equations of Motion -/

/-- Exact cancellation of $4\pi$ when substituting `solarLuminosity` into `solarRadiationConst`. -/
theorem solarRadiationConst_solarLuminosity {sSun dAU cr c : ℝ} (hc : c ≠ 0) :
    solarRadiationConst (solarLuminosity sSun dAU) cr c = sSun * cr * dAU ^ 2 / c := by
  rw [solarRadiationConst_def, solarLuminosity_def]; field_simp [Real.pi_ne_zero, hc]

/-- Closed-form cannonball SRP acceleration gain $S_{\odot} C_r d_{\mathrm{AU}}^2 A / (c m)$
after $4\pi$-cancellation. -/
theorem srpGain_solarRadiationConst_solarLuminosity {sSun dAU c : ℝ} (sc : SpacecraftSpec)
    (hc : c ≠ 0) :
    srpGain (solarRadiationConst (solarLuminosity sSun dAU) sc.cr c) sc =
      sSun * sc.cr * dAU ^ 2 * sc.area / (c * sc.mass) := by
  rw [srpGain_def, solarRadiationConst_solarLuminosity hc, div_mul_eq_mul_div, div_div]

/-- Strict positivity of solar luminosity for positive solar irradiance and astronomical unit. -/
theorem solarLuminosity_pos {sSun dAU : ℝ} (hs : 0 < sSun) (hd : 0 < dAU) :
    0 < solarLuminosity sSun dAU := by rw [solarLuminosity_def]; positivity

/-- Strict positivity of the solar radiation pressure constant $Q = L C_r / (4 \pi c)$. -/
theorem solarRadiationConst_pos {luminosity cr c : ℝ} (hL : 0 < luminosity) (hcr : 0 < cr)
    (hc : 0 < c) : 0 < solarRadiationConst luminosity cr c := by
  rw [solarRadiationConst_def]; positivity

/-- Strict positivity of the cannonball SRP acceleration factor $Q A / m$ for positive $Q$. -/
theorem srpGain_pos {q : ℝ} (hq : 0 < q) (sc : SpacecraftSpec) : 0 < srpGain q sc := by
  rw [srpGain_def]; exact div_pos (mul_pos hq sc.area_pos) sc.mass_pos

/-- Strict positivity of the vacuum speed of light `speedOfLightMS`. -/
theorem speedOfLightMS_pos : 0 < speedOfLightMS := by rw [speedOfLightMS_def]; norm_num

/-- Strict positivity of the solar constant `solarConstantWM2`. -/
theorem solarConstantWM2_pos : 0 < solarConstantWM2 := by rw [solarConstantWM2_def]; norm_num

/-- Strict positivity of the astronomical unit `astronomicalUnitM`. -/
theorem astronomicalUnitM_pos : 0 < astronomicalUnitM := by rw [astronomicalUnitM_def]; norm_num

/-- Closed-form rational expression for `marsCubeSatSolarQ` after $4\pi$-cancellation. -/
theorem marsCubeSatSolarQ_eq :
    marsCubeSatSolarQ =
      solarConstantWM2 * marsCubeSatSpec.cr * astronomicalUnitM ^ 2 / speedOfLightMS := by
  rw [marsCubeSatSolarQ_def]; exact solarRadiationConst_solarLuminosity speedOfLightMS_pos.ne'

/-- Strict positivity of `marsCubeSatSolarQ`. -/
theorem marsCubeSatSolarQ_pos : 0 < marsCubeSatSolarQ := by
  rw [marsCubeSatSolarQ_def]
  exact solarRadiationConst_pos
    (solarLuminosity_pos solarConstantWM2_pos astronomicalUnitM_pos)
    marsCubeSatSpec.cr_pos speedOfLightMS_pos

/-- Strict positivity of `srpGain marsCubeSatSolarQ marsCubeSatSpec` for the Mars 12U CubeSat. -/
theorem marsCubeSatSRPGain_pos : 0 < srpGain marsCubeSatSolarQ marsCubeSatSpec :=
  srpGain_pos marsCubeSatSolarQ_pos marsCubeSatSpec

/-- Equivariance of `eomAccel` under any linear isometric equivalence on `Space3D`. -/
theorem map_eomAccel_linearIsometryEquiv {ι : Type*} (L : Space3D ≃ₗᵢ[ℝ] Space3D)
    (muTarget srpParam : ℝ) (perturbers : Finset ι) (muBody : ι → ℝ) (rBody : ι → Space3D)
    (rSun r : Space3D) :
    L (eomAccel muTarget srpParam perturbers muBody rBody rSun r) =
      eomAccel muTarget srpParam perturbers muBody (fun i ↦ L (rBody i)) (L rSun) (L r) := by
  have hsub : ∀ a b : Space3D, ‖L a - L b‖ = ‖a - b‖ := fun a b ↦ by rw [← map_sub, L.norm_map]
  rw [eomAccel_def, eomAccel_def]
  simp [map_sub, map_add, map_neg, map_smul, map_sum, L.norm_map, hsub]

/-- Frame invariance of the restricted $N$-body acceleration `eomAccel` when expressed in a
frozen `RTNFrame`. -/
theorem RTNFrame.coordEquiv_eomAccel {ι : Type*} (F : RTNFrame) (muTarget srpParam : ℝ)
    (perturbers : Finset ι) (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) :
    F.coordEquiv (eomAccel muTarget srpParam perturbers muBody rBody rSun r) =
      eomAccel muTarget srpParam perturbers muBody (fun i ↦ F.coordEquiv (rBody i))
        (F.coordEquiv rSun) (F.coordEquiv r) :=
  map_eomAccel_linearIsometryEquiv F.coordEquiv muTarget srpParam perturbers muBody rBody rSun r

/-- Algebraic identity expressing the difference between inertial spacecraft acceleration and
inertial target acceleration as the target-centered `eomAccel`. -/
theorem inertial_sub_target_accel_eq_eomAccel {ι : Type*} (muTarget srpParam : ℝ)
    (perturbers : Finset ι) (muBody : ι → ℝ) (rSc rTarget : Space3D)
    (rBodyInertial : ι → Space3D) (rSunInertial : Space3D) :
    (-(muTarget / ‖rSc - rTarget‖ ^ 3) • (rSc - rTarget) -
        ∑ i ∈ perturbers,
          muBody i • ((1 / ‖rSc - rBodyInertial i‖ ^ 3) • (rSc - rBodyInertial i)) +
        (srpParam / ‖rSc - rSunInertial‖ ^ 3) • (rSc - rSunInertial)) -
      (∑ i ∈ perturbers,
        muBody i • ((1 / ‖rBodyInertial i - rTarget‖ ^ 3) • (rBodyInertial i - rTarget))) =
      eomAccel muTarget srpParam perturbers muBody
        (fun i ↦ rBodyInertial i - rTarget) (rSunInertial - rTarget) (rSc - rTarget) := by
  have hrel_body : ∀ i, rSc - rBodyInertial i = (rSc - rTarget) - (rBodyInertial i - rTarget) :=
    fun i ↦ (sub_sub_sub_cancel_right rSc (rBodyInertial i) rTarget).symm
  have hrel_sun : rSc - rSunInertial = (rSc - rTarget) - (rSunInertial - rTarget) :=
    (sub_sub_sub_cancel_right rSc rSunInertial rTarget).symm
  rw [eomAccel_def, hrel_sun]
  simp_rw [hrel_body, smul_add, Finset.sum_add_distrib]
  abel

/-- Inertial-to-target-centered derivation of the restricted $N$-body equations of motion: if
`rSc` and `rTarget` satisfy the inertial Newtonian and cannonball SRP equations of motion at
epoch `t`, then the relative state `rRel = rSc - rTarget` and `vRel = vSc - vTarget` satisfies
the target-centered `eomAccel` equation of motion at `t`. -/
theorem hasDerivAt_targetCentered_eom {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBodyInertial : ι → ℝ → Space3D) (rSunInertial : ℝ → Space3D)
    {rSc rTarget vSc vTarget : ℝ → Space3D} {t : ℝ}
    (hrSc : HasDerivAt rSc (vSc t) t) (hrTarget : HasDerivAt rTarget (vTarget t) t)
    (hvSc : HasDerivAt vSc
      (-(muTarget / ‖rSc t - rTarget t‖ ^ 3) • (rSc t - rTarget t) -
        ∑ i ∈ perturbers,
          muBody i • ((1 / ‖rSc t - rBodyInertial i t‖ ^ 3) • (rSc t - rBodyInertial i t)) +
        (srpParam / ‖rSc t - rSunInertial t‖ ^ 3) • (rSc t - rSunInertial t)) t)
    (hvTarget : HasDerivAt vTarget
      (∑ i ∈ perturbers,
        muBody i • ((1 / ‖rBodyInertial i t - rTarget t‖ ^ 3) •
          (rBodyInertial i t - rTarget t))) t) :
    HasDerivAt (fun s ↦ rSc s - rTarget s) (vSc t - vTarget t) t ∧
      HasDerivAt (fun s ↦ vSc s - vTarget s)
        (eomAccel muTarget srpParam perturbers muBody
          (fun i ↦ rBodyInertial i t - rTarget t) (rSunInertial t - rTarget t)
          (rSc t - rTarget t)) t := by
  refine ⟨hrSc.sub hrTarget, ?_⟩
  rw [← inertial_sub_target_accel_eq_eomAccel]
  exact hvSc.sub hvTarget

/-- Photogravitational direct-solar decomposition of `eomAccel`: when `sunIdx ∈ perturbers` has
position `rBody sunIdx = rSun`, the solar gravitational perturbation and cannonball SRP combine
into the indirect solar tidal term `-(muBody sunIdx / ‖rSun‖ ^ 3) • rSun` and the effective
photogravitational direct term `-((muBody sunIdx - srpParam) / ‖r - rSun‖ ^ 3) • (r - rSun)`. -/
theorem eomAccel_photogravitational_decomp {ι : Type*} [DecidableEq ι] (muTarget srpParam : ℝ)
    (perturbers : Finset ι) (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D)
    {sunIdx : ι} (hSunMem : sunIdx ∈ perturbers) (hSunPos : rBody sunIdx = rSun) :
    eomAccel muTarget srpParam perturbers muBody rBody rSun r =
      -(muTarget / ‖r‖ ^ 3) • r -
        ∑ i ∈ perturbers.erase sunIdx,
          muBody i • ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i)) -
        (muBody sunIdx / ‖rSun‖ ^ 3) • rSun -
        ((muBody sunIdx - srpParam) / ‖r - rSun‖ ^ 3) • (r - rSun) := by
  rw [eomAccel_def, ← Finset.add_sum_erase _ _ hSunMem, hSunPos, smul_add, smul_smul, smul_smul]
  have h1 : muBody sunIdx * (1 / ‖rSun‖ ^ 3) = muBody sunIdx / ‖rSun‖ ^ 3 := mul_one_div _ _
  have h2 : ((muBody sunIdx - srpParam) / ‖r - rSun‖ ^ 3) • (r - rSun) =
      (muBody sunIdx * (1 / ‖r - rSun‖ ^ 3)) • (r - rSun) -
        (srpParam / ‖r - rSun‖ ^ 3) • (r - rSun) := by rw [sub_div, sub_smul, mul_one_div]
  rw [h1, h2]; abel

/-- Specialization of the photogravitational direct-solar decomposition to the eight-body
Mars perturber set `Finset.univ : Finset PerturbingBody` at `PerturbingBody.sun`. -/
theorem eomAccel_perturbingBody_sun_decomp (muTarget srpParam : ℝ)
    (muBody : PerturbingBody → ℝ) (rBody : PerturbingBody → Space3D) (rSun r : Space3D)
    (hSunPos : rBody .sun = rSun) :
    eomAccel muTarget srpParam Finset.univ muBody rBody rSun r =
      -(muTarget / ‖r‖ ^ 3) • r -
        ∑ i ∈ (Finset.univ : Finset PerturbingBody).erase .sun,
          muBody i • ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i)) -
        (muBody .sun / ‖rSun‖ ^ 3) • rSun -
        ((muBody .sun - srpParam) / ‖r - rSun‖ ^ 3) • (r - rSun) :=
  eomAccel_photogravitational_decomp muTarget srpParam Finset.univ muBody rBody rSun r
    (Finset.mem_univ PerturbingBody.sun) hSunPos

/-! ### Non-Collision Open Domain, Instantaneous Scalar Potential, and Smoothness -/

/-- Open non-collision configuration domain in `Space3D` excluding the central target at the
origin, all perturbing bodies in `perturbers`, and the Sun position `rSun`. -/
def nonCollisionSet {ι : Type*} (perturbers : Finset ι) (rBody : ι → Space3D)
    (rSun : Space3D) : Set Space3D :=
  {r | r ≠ 0 ∧ (∀ i ∈ perturbers, r ≠ rBody i) ∧ r ≠ rSun}

theorem nonCollisionSet_def {ι : Type*} (perturbers : Finset ι) (rBody : ι → Space3D)
    (rSun : Space3D) :
    nonCollisionSet perturbers rBody rSun =
      {r | r ≠ 0 ∧ (∀ i ∈ perturbers, r ≠ rBody i) ∧ r ≠ rSun} := rfl

@[simp, grind =] theorem mem_nonCollisionSet_iff {ι : Type*} {perturbers : Finset ι}
    {rBody : ι → Space3D} {rSun r : Space3D} :
    r ∈ nonCollisionSet perturbers rBody rSun ↔
      r ≠ 0 ∧ (∀ i ∈ perturbers, r ≠ rBody i) ∧ r ≠ rSun := Iff.rfl

/-- Openness of the non-collision configuration domain `nonCollisionSet perturbers rBody rSun`
in `Space3D`. -/
theorem isOpen_nonCollisionSet {ι : Type*} (perturbers : Finset ι) (rBody : ι → Space3D)
    (rSun : Space3D) : IsOpen (nonCollisionSet perturbers rBody rSun) := by
  have heq : nonCollisionSet perturbers rBody rSun =
      {r | r ≠ 0} ∩ (⋂ i ∈ perturbers, {r | r ≠ rBody i}) ∩ {r | r ≠ rSun} := by
    ext r; simp [Set.mem_iInter, and_assoc]
  rw [heq]
  exact (isOpen_ne.inter (isOpen_biInter_finset fun _ _ ↦ isOpen_ne)).inter isOpen_ne

/-- Every finite perturber configuration admits non-collision spacecraft positions in `Space3D`. -/
theorem nonCollisionSet_nonempty {ι : Type*} (perturbers : Finset ι) (rBody : ι → Space3D)
    (rSun : Space3D) : (nonCollisionSet perturbers rBody rSun).Nonempty := by
  let bound : ℝ := 1 + ‖rSun‖ + ∑ i ∈ perturbers, ‖rBody i‖
  have hsum_nonneg : 0 ≤ ∑ i ∈ perturbers, ‖rBody i‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg (rBody i)
  have hbound_pos : 0 < bound := by linarith [norm_nonneg rSun]
  let e0 : Space3D := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [norm_sq_space3D]; simp [e0]
    nlinarith [norm_nonneg e0]
  refine ⟨bound • e0, ?_⟩
  have hnorm_pt : ‖bound • e0‖ = bound := by
    rw [norm_smul, Real.norm_of_nonneg hbound_pos.le, he0_norm, mul_one]
  rw [mem_nonCollisionSet_iff]
  refine ⟨fun h0 ↦ ?_, fun i hi hbi ↦ ?_, fun hs ↦ ?_⟩
  · rw [h0, norm_zero] at hnorm_pt; linarith
  · have hle : ‖rBody i‖ ≤ ∑ j ∈ perturbers, ‖rBody j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (rBody j)) hi
    have hlt : ‖rBody i‖ < bound := by linarith [norm_nonneg rSun]
    rw [← hbi, hnorm_pt] at hlt; exact lt_irrefl _ hlt
  · have hlt : ‖rSun‖ < bound := by linarith
    rw [← hs, hnorm_pt] at hlt; exact lt_irrefl _ hlt

/-- Instantaneous target-centered scalar potential $U(\mathbf{r})$ whose negative Euclidean
gradient equals `eomAccel`. -/
noncomputable def eomPotential {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) : ℝ :=
  -muTarget / ‖r‖ +
    ∑ i ∈ perturbers, muBody i * (⟪r, rBody i⟫_ℝ / ‖rBody i‖ ^ 3 - 1 / ‖r - rBody i‖) +
    srpParam / ‖r - rSun‖

theorem eomPotential_def {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) :
    eomPotential muTarget srpParam perturbers muBody rBody rSun r =
      -muTarget / ‖r‖ +
        ∑ i ∈ perturbers, muBody i * (⟪r, rBody i⟫_ℝ / ‖rBody i‖ ^ 3 - 1 / ‖r - rBody i‖) +
        srpParam / ‖r - rSun‖ := rfl

@[simp] theorem eomPotential_empty {ι : Type*} (muTarget srpParam : ℝ) (muBody : ι → ℝ)
    (rBody : ι → Space3D) (rSun r : Space3D) :
    eomPotential muTarget srpParam ∅ muBody rBody rSun r =
      -muTarget / ‖r‖ + srpParam / ‖r - rSun‖ := by simp [eomPotential_def]

@[simp] theorem eomPotential_zero_srp {ι : Type*} (muTarget : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) :
    eomPotential muTarget 0 perturbers muBody rBody rSun r =
      -muTarget / ‖r‖ +
        ∑ i ∈ perturbers, muBody i * (⟪r, rBody i⟫_ℝ / ‖rBody i‖ ^ 3 - 1 / ‖r - rBody i‖) := by
  simp [eomPotential_def]

private lemma hasFDerivAt_norm_sub (c : Space3D) {r : Space3D} (hr : r ≠ c) :
    HasFDerivAt (fun y : Space3D ↦ ‖y - c‖) (‖r - c‖⁻¹ • innerSL ℝ (r - c)) r := by
  have hpos : 0 < ‖r - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hnsq : HasFDerivAt (fun y : Space3D ↦ ‖y - c‖ ^ 2) (2 • innerSL ℝ (r - c)) r := by
    simpa using ((hasFDerivAt_id r).sub_const c).norm_sq
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt r hnsq
  rw [Function.comp_def] at hsqrt
  have heq_fn : (fun y : Space3D ↦ Real.sqrt (‖y - c‖ ^ 2)) = fun y ↦ ‖y - c‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg (y - c))
  rw [heq_fn, Real.sqrt_sq hpos.le] at hsqrt
  convert hsqrt using 1
  ext u
  simp only [FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply,
    coe_innerSL_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp [hpos.ne']; ring

private lemma hasFDerivAt_const_div_norm_sub (k : ℝ) (c : Space3D) {r : Space3D} (hr : r ≠ c) :
    HasFDerivAt (fun y : Space3D ↦ k / ‖y - c‖)
      (-innerSL ℝ ((k / ‖r - c‖ ^ 3) • (r - c))) r := by
  have hpos : 0 < ‖r - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt r (hasFDerivAt_norm_sub c hr)
  rw [Function.comp_def] at hinv
  have hmul := hinv.const_mul k
  have heq_fn : (fun y : Space3D ↦ k * (‖y - c‖)⁻¹) = fun y ↦ k / ‖y - c‖ := by
    ext y; rw [div_eq_mul_inv]
  rw [heq_fn] at hmul
  convert hmul using 1
  ext u
  simp only [FunLike.coe_neg, FunLike.coe_smul, Pi.neg_apply, Pi.smul_apply,
    coe_innerSL_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  field_simp [hpos.ne']

/-- On `nonCollisionSet perturbers rBody rSun`, `eomPotential` is Fréchet differentiable with
derivative `-innerSL ℝ (eomAccel muTarget srpParam perturbers muBody rBody rSun r)`, mapping any
displacement `u` to `-⟪eomAccel muTarget srpParam perturbers muBody rBody rSun r, u⟫_ℝ`. -/
theorem hasFDerivAt_eomPotential {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun : Space3D) {r : Space3D}
    (hr : r ∈ nonCollisionSet perturbers rBody rSun) :
    HasFDerivAt (eomPotential muTarget srpParam perturbers muBody rBody rSun)
      (-innerSL ℝ (eomAccel muTarget srpParam perturbers muBody rBody rSun r)) r := by
  rcases mem_nonCollisionSet_iff.mp hr with ⟨hr0, hrBody, hrSun⟩
  have hTarget : HasFDerivAt (fun y : Space3D ↦ -muTarget / ‖y‖)
      (-innerSL ℝ ((-muTarget / ‖r‖ ^ 3) • r)) r := by
    simpa [sub_zero] using hasFDerivAt_const_div_norm_sub (-muTarget) 0 hr0
  have hSun := hasFDerivAt_const_div_norm_sub srpParam rSun hrSun
  have hBody : ∀ i ∈ perturbers,
      HasFDerivAt (fun y : Space3D ↦
          muBody i * (⟪y, rBody i⟫_ℝ / ‖rBody i‖ ^ 3 - 1 / ‖y - rBody i‖))
        (innerSL ℝ (muBody i •
          ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i)))) r := by
    intro i hi
    have hlin_eq : (fun y : Space3D ↦ ⟪y, rBody i⟫_ℝ / ‖rBody i‖ ^ 3) =
        ⇑(innerSL ℝ ((1 / ‖rBody i‖ ^ 3) • rBody i)) := by
      ext y
      simp only [coe_innerSL_apply, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
    have hlin : HasFDerivAt (fun y : Space3D ↦ ⟪y, rBody i⟫_ℝ / ‖rBody i‖ ^ 3)
        (innerSL ℝ ((1 / ‖rBody i‖ ^ 3) • rBody i)) r := by
      rw [hlin_eq]; exact (innerSL ℝ ((1 / ‖rBody i‖ ^ 3) • rBody i)).hasFDerivAt
    have hdiff := (hlin.sub (hasFDerivAt_const_div_norm_sub 1 (rBody i)
      (hrBody i hi))).const_mul (muBody i)
    convert hdiff using 1
    ext u
    simp only [coe_innerSL_apply, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_neg,
      Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, inner_smul_left, inner_add_left,
      RCLike.conj_to_real, smul_eq_mul]
    ring
  have hAll := (hTarget.add (HasFDerivAt.fun_sum hBody)).add hSun
  have heq_pot : ((fun y : Space3D ↦ -muTarget / ‖y‖) +
      (fun y ↦ ∑ i ∈ perturbers,
        muBody i * (⟪y, rBody i⟫_ℝ / ‖rBody i‖ ^ 3 - 1 / ‖y - rBody i‖)) +
      (fun y ↦ srpParam / ‖y - rSun‖)) =
      eomPotential muTarget srpParam perturbers muBody rBody rSun := by
    ext y; simp [eomPotential_def]
  rw [heq_pot] at hAll
  convert hAll using 1
  ext u
  rw [eomAccel_def]
  simp only [FunLike.coe_neg, FunLike.coe_add, FunLike.coe_sum, Pi.neg_apply, Pi.add_apply,
    Finset.sum_apply, coe_innerSL_apply, inner_add_left, inner_sub_left, inner_smul_left,
    sum_inner, RCLike.conj_to_real, neg_div]
  ring

/-- Directional evaluation of `fderiv ℝ (eomPotential ...)` on `nonCollisionSet` as the negative
Euclidean inner product with `eomAccel`. -/
theorem fderiv_eomPotential_apply {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun : Space3D) {r : Space3D}
    (hr : r ∈ nonCollisionSet perturbers rBody rSun) (u : Space3D) :
    fderiv ℝ (eomPotential muTarget srpParam perturbers muBody rBody rSun) r u =
      -⟪eomAccel muTarget srpParam perturbers muBody rBody rSun r, u⟫_ℝ := by
  rw [(hasFDerivAt_eomPotential muTarget srpParam perturbers muBody rBody rSun hr).fderiv]; simp

/-- Conservation rate of instantaneous specific mechanical energy $\frac{1}{2}\|\mathbf{v}\|^2 +
U(\mathbf{r})$ along a trajectory governed by `eomAccel` with frozen body positions. -/
theorem hasDerivAt_specificMechanicalEnergy_autonomous {ι : Type*} (muTarget srpParam : ℝ)
    (perturbers : Finset ι) (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun : Space3D)
    {r v : ℝ → Space3D} {t : ℝ} (hr_mem : r t ∈ nonCollisionSet perturbers rBody rSun)
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (eomAccel muTarget srpParam perturbers muBody rBody rSun (r t)) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2 +
      eomPotential muTarget srpParam perturbers muBody rBody rSun (r s)) 0 t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      ⟪eomAccel muTarget srpParam perturbers muBody rBody rSun (r t), v t⟫_ℝ t := by
    convert hv.norm_sq.const_mul (1 / 2 : ℝ) using 1
    rw [real_inner_comm]; ring
  have hpot : HasDerivAt (fun s ↦
      eomPotential muTarget srpParam perturbers muBody rBody rSun (r s))
      (-⟪eomAccel muTarget srpParam perturbers muBody rBody rSun (r t), v t⟫_ℝ) t := by
    simpa [Function.comp_def] using
      (hasFDerivAt_eomPotential muTarget srpParam perturbers muBody rBody rSun
        hr_mem).comp_hasDerivAt t hr
  simpa [Pi.add_def] using hkin.add hpot

private lemma contDiffOn_inv_norm_sub_pow (s : Set Space3D) {n : WithTop ℕ∞} (c : Space3D)
    (k : ℕ) (hs : ∀ r ∈ s, r ≠ c) :
    ContDiffOn ℝ n (fun r : Space3D ↦ 1 / ‖r - c‖ ^ k) s := by
  have hnorm : ContDiffOn ℝ n (fun r : Space3D ↦ ‖r - c‖) s :=
    (contDiffOn_id.sub contDiffOn_const).norm ℝ fun r hr ↦ sub_ne_zero.mpr (hs r hr)
  exact contDiffOn_const.div (hnorm.pow k) fun r hr ↦
    pow_ne_zero k (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs r hr)))

/-- Real-analytic ($C^\omega$) regularity of `eomPotential` on the open non-collision domain
`nonCollisionSet perturbers rBody rSun`. -/
theorem contDiffOn_eomPotential {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun : Space3D) :
    ContDiffOn ℝ ⊤ (eomPotential muTarget srpParam perturbers muBody rBody rSun)
      (nonCollisionSet perturbers rBody rSun) := by
  let S := nonCollisionSet perturbers rBody rSun
  have hTarget : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ -muTarget / ‖r‖) S := by
    simpa [div_eq_mul_inv] using (contDiffOn_inv_norm_sub_pow S (n := ⊤) 0 1
      fun r hr ↦ (mem_nonCollisionSet_iff.mp hr).1).const_smul (-muTarget)
  have hSun : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ srpParam / ‖r - rSun‖) S := by
    simpa [div_eq_mul_inv] using (contDiffOn_inv_norm_sub_pow S (n := ⊤) rSun 1
      fun r hr ↦ (mem_nonCollisionSet_iff.mp hr).2.2).const_smul srpParam
  have hSum : ContDiffOn ℝ ⊤
      (fun r : Space3D ↦ ∑ i ∈ perturbers,
        muBody i * (⟪r, rBody i⟫_ℝ / ‖rBody i‖ ^ 3 - 1 / ‖r - rBody i‖)) S := by
    refine ContDiffOn.sum fun i hi ↦ contDiffOn_const.mul ?_
    have hlin : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ ⟪r, rBody i⟫_ℝ / ‖rBody i‖ ^ 3) S :=
      (contDiffOn_id.inner ℝ contDiffOn_const).div_const (‖rBody i‖ ^ 3)
    have hdir : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ 1 / ‖r - rBody i‖) S := by
      simpa using contDiffOn_inv_norm_sub_pow S (n := ⊤) (rBody i) 1
        fun r hr ↦ (mem_nonCollisionSet_iff.mp hr).2.1 i hi
    exact hlin.sub hdir
  exact (hTarget.add hSum).add hSun

/-- Real-analytic ($C^\omega$) smoothness of `eomAccel` on the open non-collision configuration
domain `nonCollisionSet perturbers rBody rSun`. -/
theorem contDiffOn_eomAccel {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun : Space3D) :
    ContDiffOn ℝ ⊤ (eomAccel muTarget srpParam perturbers muBody rBody rSun)
      (nonCollisionSet perturbers rBody rSun) := by
  let S := nonCollisionSet perturbers rBody rSun
  have hTarget : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ -(muTarget / ‖r‖ ^ 3) • r) S := by
    have hsc : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ -(muTarget / ‖r‖ ^ 3)) S := by
      simpa [div_eq_mul_inv] using ((contDiffOn_inv_norm_sub_pow S (n := ⊤) 0 3
        fun r hr ↦ (mem_nonCollisionSet_iff.mp hr).1).const_smul muTarget).neg
    exact hsc.smul contDiffOn_id
  have hSun : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ (srpParam / ‖r - rSun‖ ^ 3) • (r - rSun)) S := by
    have hsc : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ srpParam / ‖r - rSun‖ ^ 3) S := by
      simpa [div_eq_mul_inv] using (contDiffOn_inv_norm_sub_pow S (n := ⊤) rSun 3
        fun r hr ↦ (mem_nonCollisionSet_iff.mp hr).2.2).const_smul srpParam
    exact hsc.smul (contDiffOn_id.sub contDiffOn_const)
  have hSum : ContDiffOn ℝ ⊤
      (fun r : Space3D ↦ ∑ i ∈ perturbers,
        muBody i • ((1 / ‖rBody i‖ ^ 3) • rBody i +
          (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i))) S := by
    refine ContDiffOn.sum fun i hi ↦ ?_
    have hinv := contDiffOn_inv_norm_sub_pow S (n := ⊤) (rBody i) 3
      fun r hr ↦ (mem_nonCollisionSet_iff.mp hr).2.1 i hi
    have hdir : ContDiffOn ℝ ⊤ (fun r : Space3D ↦ (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i)) S :=
      hinv.smul (contDiffOn_id.sub contDiffOn_const)
    exact (contDiffOn_const.add hdir).const_smul (muBody i)
  have heq : eomAccel muTarget srpParam perturbers muBody rBody rSun =
      fun r ↦ -(muTarget / ‖r‖ ^ 3) • r -
        (∑ i ∈ perturbers,
          muBody i • ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i))) +
        (srpParam / ‖r - rSun‖ ^ 3) • (r - rSun) := by ext r; rw [eomAccel_def]
  rw [heq]; exact (hTarget.sub hSum).add hSun

/-- $C^\infty$ smoothness of `eomAccel` on `nonCollisionSet perturbers rBody rSun`. -/
theorem contDiffOn_infty_eomAccel {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun : Space3D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (eomAccel muTarget srpParam perturbers muBody rBody rSun)
      (nonCollisionSet perturbers rBody rSun) :=
  (contDiffOn_eomAccel muTarget srpParam perturbers muBody rBody rSun).of_le le_top

/-- $C^{k+1}$ smoothness of `eomAccel` on `nonCollisionSet perturbers rBody rSun` for every Taylor
truncation order `k : ℕ`, ensuring existence of $(k+1)$-st Taylor remainder derivatives. -/
theorem contDiffOn_succ_eomAccel {ι : Type*} (k : ℕ) (muTarget srpParam : ℝ)
    (perturbers : Finset ι) (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun : Space3D) :
    ContDiffOn ℝ (k + 1 : ℕ) (eomAccel muTarget srpParam perturbers muBody rBody rSun)
      (nonCollisionSet perturbers rBody rSun) :=
  (contDiffOn_eomAccel muTarget srpParam perturbers muBody rBody rSun).of_le le_top

/-- Concrete $C^{21}$ (`marsLowResConfig.daOrder + 1 = 21`) smoothness of the Mars eight-body
restricted equations of motion on `Finset.univ : Finset PerturbingBody` over the non-collision
domain. -/
theorem contDiffOn_marsLowRes_eomAccel (srpParam : ℝ) (muBody : PerturbingBody → ℝ)
    (rBody : PerturbingBody → Space3D) (rSun : Space3D) :
    marsLowResConfig.daOrder = 20 ∧
      ContDiffOn ℝ (marsLowResConfig.daOrder + 1 : ℕ)
        (eomAccel marsGravParamKm3S2 srpParam Finset.univ muBody rBody rSun)
        (nonCollisionSet Finset.univ rBody rSun) :=
  ⟨marsLowResConfig_daOrder,
    contDiffOn_succ_eomAccel marsLowResConfig.daOrder marsGravParamKm3S2 srpParam
      Finset.univ muBody rBody rSun⟩

/-! ### Nondimensionalization Calculus and Trajectory Scaling Equivalence -/

/-- Nonzeroness of the characteristic gravitational parameter unit `U.mu`. -/
theorem NondimUnits.mu_ne_zero (U : NondimUnits) : U.mu ≠ 0 := U.mu_pos.ne'

/-- Nonzeroness of the characteristic length unit `U.lu`. -/
theorem NondimUnits.lu_ne_zero (U : NondimUnits) : U.lu ≠ 0 := U.lu_pos.ne'

/-- Nonzeroness of the derived time unit `U.tu`. -/
theorem NondimUnits.tu_ne_zero (U : NondimUnits) : U.tu ≠ 0 := U.tu_pos.ne'

/-- Nonzeroness of the derived velocity unit `U.vu`. -/
theorem NondimUnits.vu_ne_zero (U : NondimUnits) : U.vu ≠ 0 := U.vu_pos.ne'

/-- Square of the characteristic time unit: $\mathrm{TU}^2 = \mathrm{LU}^3 / \mathrm{MU}$. -/
theorem NondimUnits.tu_sq (U : NondimUnits) : U.tu ^ 2 = U.lu ^ 3 / U.mu := by
  rw [U.tu_def, Real.sq_sqrt (div_nonneg (pow_nonneg U.lu_pos.le 3) U.mu_pos.le)]

/-- Keplerian scaling law $\mathrm{TU}^2 \cdot \mathrm{MU} = \mathrm{LU}^3$ for `NondimUnits`. -/
theorem NondimUnits.tu_sq_mul_mu (U : NondimUnits) : U.tu ^ 2 * U.mu = U.lu ^ 3 := by
  rw [U.tu_sq, div_mul_cancel₀ _ U.mu_ne_zero]

/-- Kinematic unit identity $\mathrm{VU} \cdot \mathrm{TU} = \mathrm{LU}$. -/
theorem NondimUnits.vu_mul_tu (U : NondimUnits) : U.vu * U.tu = U.lu := by
  rw [U.vu_def, div_mul_cancel₀ _ U.tu_ne_zero]

/-- Circular-velocity scaling law $\mathrm{VU}^2 \cdot \mathrm{LU} = \mathrm{MU}$. -/
theorem NondimUnits.vu_sq_mul_lu (U : NondimUnits) : U.vu ^ 2 * U.lu = U.mu := by
  rw [U.vu_def, div_pow, U.tu_sq]; field_simp [U.lu_ne_zero, U.mu_ne_zero]

/-- Characteristic acceleration identity $\mathrm{LU} / \mathrm{TU}^2 = \mathrm{MU} /
\mathrm{LU}^2$. -/
theorem NondimUnits.lu_div_tu_sq (U : NondimUnits) : U.lu / U.tu ^ 2 = U.mu / U.lu ^ 2 := by
  rw [U.tu_sq]; field_simp [U.lu_ne_zero, U.mu_ne_zero]

/-- Inverse velocity unit identity $\mathrm{TU} / \mathrm{LU} = \mathrm{VU}^{-1}$. -/
theorem NondimUnits.tu_div_lu (U : NondimUnits) : U.tu / U.lu = U.vu⁻¹ := by
  rw [U.vu_def, inv_div]

/-- Acceleration rescaling ratio $\mathrm{TU} / \mathrm{VU} = \mathrm{TU}^2 / \mathrm{LU}$. -/
theorem NondimUnits.tu_div_vu (U : NondimUnits) : U.tu / U.vu = U.tu ^ 2 / U.lu := by
  rw [U.vu_def]; field_simp [U.lu_ne_zero, U.tu_ne_zero]

/-- Dimensionless position trajectory $\mathbf{r}^*(\tau) = \mathrm{LU}^{-1} \mathbf{r}(t_0 +
\mathrm{TU}\,\tau)$ relative to initial epoch `t0` and `U : NondimUnits`. -/
noncomputable def nondimTrajectory (U : NondimUnits) (t0 : ℝ) (r : ℝ → Space3D) (τ : ℝ) :
    Space3D := U.lu⁻¹ • r (t0 + U.tu * τ)

theorem nondimTrajectory_def (U : NondimUnits) (t0 : ℝ) (r : ℝ → Space3D) (τ : ℝ) :
    nondimTrajectory U t0 r τ = U.lu⁻¹ • r (t0 + U.tu * τ) := rfl

@[simp, grind =] theorem nondimTrajectory_zero (U : NondimUnits) (t0 : ℝ) (r : ℝ → Space3D) :
    nondimTrajectory U t0 r 0 = U.lu⁻¹ • r t0 := by simp [nondimTrajectory_def]

/-- Dimensionless velocity trajectory $\mathbf{v}^*(\tau) = \mathrm{VU}^{-1} \mathbf{v}(t_0 +
\mathrm{TU}\,\tau)$ relative to initial epoch `t0` and `U : NondimUnits`. -/
noncomputable def nondimVelocity (U : NondimUnits) (t0 : ℝ) (v : ℝ → Space3D) (τ : ℝ) :
    Space3D := U.vu⁻¹ • v (t0 + U.tu * τ)

theorem nondimVelocity_def (U : NondimUnits) (t0 : ℝ) (v : ℝ → Space3D) (τ : ℝ) :
    nondimVelocity U t0 v τ = U.vu⁻¹ • v (t0 + U.tu * τ) := rfl

@[simp, grind =] theorem nondimVelocity_zero (U : NondimUnits) (t0 : ℝ) (v : ℝ → Space3D) :
    nondimVelocity U t0 v 0 = U.vu⁻¹ • v t0 := by simp [nondimVelocity_def]

/-- Rescaling by `U.lu⁻¹` preserves membership in `nonCollisionSet`. -/
theorem nondim_mem_nonCollisionSet_iff {ι : Type*} (U : NondimUnits) (perturbers : Finset ι)
    (rBody : ι → Space3D) (rSun r : Space3D) :
    U.lu⁻¹ • r ∈ nonCollisionSet perturbers (fun i ↦ U.lu⁻¹ • rBody i) (U.lu⁻¹ • rSun) ↔
      r ∈ nonCollisionSet perturbers rBody rSun := by
  have hinj : Function.Injective (fun x : Space3D ↦ U.lu⁻¹ • x) :=
    smul_right_injective Space3D (inv_ne_zero U.lu_ne_zero)
  simp [hinj.ne_iff, U.lu_ne_zero]

private lemma inv_cube_smul_nondim (U : NondimUnits) (k : ℝ) (x : Space3D) :
    ((k / U.mu) / ‖U.lu⁻¹ • x‖ ^ 3) • (U.lu⁻¹ • x) =
      (U.tu ^ 2 / U.lu) • ((k / ‖x‖ ^ 3) • x) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr U.lu_pos.le), smul_smul, smul_smul,
      U.tu_sq]
    congr 1; field_simp [U.lu_ne_zero, U.mu_ne_zero, hnx]

private lemma body_term_nondim (U : NondimUnits) (m : ℝ) (x : Space3D) :
    (m / U.mu) • ((1 / ‖U.lu⁻¹ • x‖ ^ 3) • (U.lu⁻¹ • x)) =
      (U.tu ^ 2 / U.lu) • (m • ((1 / ‖x‖ ^ 3) • x)) := by
  have hr : m • ((1 / ‖x‖ ^ 3) • x) = (m / ‖x‖ ^ 3) • x := by rw [smul_smul, mul_one_div]
  rw [smul_smul, mul_one_div, inv_cube_smul_nondim, hr]

/-- Exact nondimensional scaling identity for `eomAccel`: under length unit `U.lu` and gravity
parameter unit `U.mu`, the normalized acceleration with unit central gravity `1`, rescaled SRP
`srpParam / U.mu`, and rescaled body parameters `muBody i / U.mu` equals `(U.tu ^ 2 / U.lu)`
times the dimensional acceleration. -/
theorem eomAccel_nondim_scaling {ι : Type*} (U : NondimUnits) (srpParam : ℝ)
    (perturbers : Finset ι) (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) :
    eomAccel 1 (srpParam / U.mu) perturbers (fun i ↦ muBody i / U.mu)
        (fun i ↦ U.lu⁻¹ • rBody i) (U.lu⁻¹ • rSun) (U.lu⁻¹ • r) =
      (U.tu ^ 2 / U.lu) • eomAccel U.mu srpParam perturbers muBody rBody rSun r := by
  rw [eomAccel_def, eomAccel_def]
  have h1 : (1 : ℝ) / ‖U.lu⁻¹ • r‖ ^ 3 = (U.mu / U.mu) / ‖U.lu⁻¹ • r‖ ^ 3 := by
    rw [div_self U.mu_ne_zero]
  have hTarget : -((1 / ‖U.lu⁻¹ • r‖ ^ 3) • (U.lu⁻¹ • r)) =
      (U.tu ^ 2 / U.lu) • (-(U.mu / ‖r‖ ^ 3) • r) := by
    rw [h1, inv_cube_smul_nondim, neg_smul, smul_neg]
  have hSun : ((srpParam / U.mu) / ‖U.lu⁻¹ • r - U.lu⁻¹ • rSun‖ ^ 3) •
        (U.lu⁻¹ • r - U.lu⁻¹ • rSun) =
      (U.tu ^ 2 / U.lu) • ((srpParam / ‖r - rSun‖ ^ 3) • (r - rSun)) := by
    rw [← smul_sub, inv_cube_smul_nondim]
  have hBody : ∀ i ∈ perturbers,
      (muBody i / U.mu) • ((1 / ‖U.lu⁻¹ • rBody i‖ ^ 3) • (U.lu⁻¹ • rBody i) +
          (1 / ‖U.lu⁻¹ • r - U.lu⁻¹ • rBody i‖ ^ 3) • (U.lu⁻¹ • r - U.lu⁻¹ • rBody i)) =
        (U.tu ^ 2 / U.lu) • (muBody i •
          ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i))) := by
    intro i _
    rw [← smul_sub, smul_add, body_term_nondim, body_term_nondim, ← smul_add, ← smul_add]
  rw [neg_smul, hTarget, hSun, Finset.sum_congr rfl hBody, ← Finset.smul_sum, ← smul_sub,
    ← smul_add]

private lemma hasDerivAt_invSmul_timeShift_iff {c : ℝ} (hc : c ≠ 0) (U : NondimUnits) (t0 : ℝ)
    (f : ℝ → Space3D) (w : Space3D) (τ : ℝ) :
    HasDerivAt (fun s ↦ c⁻¹ • f (t0 + U.tu * s)) ((U.tu / c) • w) τ ↔
      HasDerivAt f w (t0 + U.tu * τ) := by
  have htime : HasDerivAt (fun s : ℝ ↦ t0 + U.tu * s) U.tu τ := by
    simpa using ((hasDerivAt_id τ).const_mul U.tu).const_add t0
  constructor
  · intro hnd
    have hinv_time : HasDerivAt (fun t : ℝ ↦ (t - t0) / U.tu) U.tu⁻¹ (t0 + U.tu * τ) := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id (t0 + U.tu * τ)).sub_const t0).mul_const U.tu⁻¹
    have htau : ((t0 + U.tu * τ) - t0) / U.tu = τ := by field_simp [U.tu_ne_zero]; ring
    have hnd_at : HasDerivAt (fun s ↦ c⁻¹ • f (t0 + U.tu * s)) ((U.tu / c) • w)
        (((t0 + U.tu * τ) - t0) / U.tu) := by rwa [htau]
    have hcomp : HasDerivAt (fun t : ℝ ↦ c • (c⁻¹ • f (t0 + U.tu * ((t - t0) / U.tu))))
        (c • U.tu⁻¹ • (U.tu / c) • w) (t0 + U.tu * τ) :=
      (hnd_at.scomp (t0 + U.tu * τ) hinv_time).const_smul c
    have heq_fn : (fun t : ℝ ↦ c • (c⁻¹ • f (t0 + U.tu * ((t - t0) / U.tu)))) = f := by
      ext t
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul, mul_div_cancel₀ _ U.tu_ne_zero, add_sub_cancel]
    rw [heq_fn] at hcomp
    convert hcomp using 1
    rw [smul_smul, smul_smul]
    have hsc : c * U.tu⁻¹ * (U.tu / c) = 1 := by field_simp [hc, U.tu_ne_zero]
    rw [hsc, one_smul]
  · intro hf
    have hcomp : HasDerivAt (fun s ↦ c⁻¹ • f (t0 + U.tu * s)) (c⁻¹ • U.tu • w) τ :=
      (hf.scomp τ htime).const_smul c⁻¹
    convert hcomp using 1
    rw [smul_smul, div_eq_inv_mul, mul_comm]

/-- Chain-rule equivalence between the dimensionless derivative of `nondimTrajectory` at `τ` and
the physical time derivative of `r` at epoch `t0 + U.tu * τ`. -/
theorem hasDerivAt_nondimTrajectory_iff (U : NondimUnits) (t0 : ℝ) (r v : ℝ → Space3D)
    (τ : ℝ) :
    HasDerivAt (nondimTrajectory U t0 r) (nondimVelocity U t0 v τ) τ ↔
      HasDerivAt r (v (t0 + U.tu * τ)) (t0 + U.tu * τ) := by
  have hvel : nondimVelocity U t0 v τ = (U.tu / U.lu) • v (t0 + U.tu * τ) := by
    rw [nondimVelocity_def, U.tu_div_lu]
  rw [hvel]; exact hasDerivAt_invSmul_timeShift_iff U.lu_ne_zero U t0 r (v (t0 + U.tu * τ)) τ

/-- Chain-rule equivalence between the dimensionless derivative of `nondimVelocity` at `τ` and
the physical acceleration `a` of `v` at epoch `t0 + U.tu * τ`. -/
theorem hasDerivAt_nondimVelocity_iff (U : NondimUnits) (t0 : ℝ) (v : ℝ → Space3D)
    (a : Space3D) (τ : ℝ) :
    HasDerivAt (nondimVelocity U t0 v) ((U.tu ^ 2 / U.lu) • a) τ ↔
      HasDerivAt v a (t0 + U.tu * τ) := by
  rw [← U.tu_div_vu]; exact hasDerivAt_invSmul_timeShift_iff U.vu_ne_zero U t0 v a τ

/-- Full nondimensional trajectory equivalence: `(nondimTrajectory U t0 r, nondimVelocity U t0 v)`
satisfies the normalized restricted $N$-body equations of motion with unit central gravity at
dimensionless time `τ` if and only if `(r, v)` satisfies the physical equations of motion at
dimensional epoch `t0 + U.tu * τ`. -/
theorem nondim_eom_trajectory_iff {ι : Type*} (U : NondimUnits) (t0 srpParam : ℝ)
    (perturbers : Finset ι) (muBody : ι → ℝ) (rBody : ℝ → ι → Space3D)
    (rSun r v : ℝ → Space3D) (τ : ℝ) :
    (HasDerivAt (nondimTrajectory U t0 r) (nondimVelocity U t0 v τ) τ ∧
      HasDerivAt (nondimVelocity U t0 v)
        (eomAccel 1 (srpParam / U.mu) perturbers (fun i ↦ muBody i / U.mu)
          (fun i ↦ nondimTrajectory U t0 (fun s ↦ rBody s i) τ)
          (nondimTrajectory U t0 rSun τ)
          (nondimTrajectory U t0 r τ)) τ) ↔
    (HasDerivAt r (v (t0 + U.tu * τ)) (t0 + U.tu * τ) ∧
      HasDerivAt v
        (eomAccel U.mu srpParam perturbers muBody
          (fun i ↦ rBody (t0 + U.tu * τ) i)
          (rSun (t0 + U.tu * τ))
          (r (t0 + U.tu * τ))) (t0 + U.tu * τ)) := by
  simp only [nondimTrajectory_def]
  rw [eomAccel_nondim_scaling]
  exact and_congr (hasDerivAt_nondimTrajectory_iff U t0 r v τ)
    (hasDerivAt_nondimVelocity_iff U t0 v _ τ)

/-- Concrete Mars nondimensional trajectory equivalence instantiated on `marsNondimUnits` and the
eight-body perturber set `Finset.univ : Finset PerturbingBody`. -/
theorem marsNondimUnits_eom_trajectory_iff (t0 srpParam : ℝ) (muBody : PerturbingBody → ℝ)
    (rBody : ℝ → PerturbingBody → Space3D) (rSun r v : ℝ → Space3D) (τ : ℝ) :
    (HasDerivAt (nondimTrajectory marsNondimUnits t0 r)
        (nondimVelocity marsNondimUnits t0 v τ) τ ∧
      HasDerivAt (nondimVelocity marsNondimUnits t0 v)
        (eomAccel 1 (srpParam / marsGravParamKm3S2) Finset.univ
          (fun i ↦ muBody i / marsGravParamKm3S2)
          (fun i ↦ nondimTrajectory marsNondimUnits t0 (fun s ↦ rBody s i) τ)
          (nondimTrajectory marsNondimUnits t0 rSun τ)
          (nondimTrajectory marsNondimUnits t0 r τ)) τ) ↔
    (HasDerivAt r (v (t0 + marsNondimUnits.tu * τ)) (t0 + marsNondimUnits.tu * τ) ∧
      HasDerivAt v
        (eomAccel marsGravParamKm3S2 srpParam Finset.univ muBody
          (fun i ↦ rBody (t0 + marsNondimUnits.tu * τ) i)
          (rSun (t0 + marsNondimUnits.tu * τ))
          (r (t0 + marsNondimUnits.tu * τ))) (t0 + marsNondimUnits.tu * τ)) := by
  simpa [marsNondimUnits_mu] using
    nondim_eom_trajectory_iff marsNondimUnits t0 srpParam Finset.univ muBody rBody rSun r v τ

private lemma marsNondimUnits_tu_bounds :
    (95628142 : ℝ) / 100000 < marsNondimUnits.tu ∧
      marsNondimUnits.tu < (95628143 : ℝ) / 100000 := by
  constructor
  · rw [NondimUnits.tu_def, marsNondimUnits_lu, marsNondimUnits_mu,
      marsRadiusKm_def, marsGravParamKm3S2_def, Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [NondimUnits.tu_def, marsNondimUnits_lu, marsNondimUnits_mu,
      marsRadiusKm_def, marsGravParamKm3S2_def, Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Numerical enclosure verifying the Mars characteristic time unit `marsNondimUnits.tu ≈
956.28142` seconds to within $10^{-5}$ seconds. -/
theorem marsNondimUnits_tu_approx :
    |marsNondimUnits.tu - 95628142 / 100000| < 1 / 100000 := by
  rcases marsNondimUnits_tu_bounds with ⟨hlo, hhi⟩
  rw [abs_lt]; constructor <;> linarith

/-- Numerical enclosure verifying the Mars characteristic velocity unit `marsNondimUnits.vu ≈
3.5512558` km/s to within $10^{-7}$ km/s. -/
theorem marsNondimUnits_vu_approx :
    |marsNondimUnits.vu - 35512558 / 10000000| < 1 / 10000000 := by
  rcases marsNondimUnits_tu_bounds with ⟨htu_lo, htu_hi⟩
  have htu_pos : 0 < marsNondimUnits.tu := marsNondimUnits.tu_pos
  have hvu_lo : (35512558 : ℝ) / 10000000 < marsNondimUnits.vu := by
    rw [NondimUnits.vu_def, marsNondimUnits_lu, marsRadiusKm_def, lt_div_iff₀ htu_pos]
    nlinarith
  have hvu_hi : marsNondimUnits.vu < (35512559 : ℝ) / 10000000 := by
    rw [NondimUnits.vu_def, marsNondimUnits_lu, marsRadiusKm_def, div_lt_iff₀ htu_pos]
    nlinarith
  rw [abs_lt]; constructor <;> linarith

end Dynamics.BallisticCapture
