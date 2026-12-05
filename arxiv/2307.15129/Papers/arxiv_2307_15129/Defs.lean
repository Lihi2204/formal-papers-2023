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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Foundational Definitions for Ballistic Capture Mapping via Taylor Differential Algebra

Foundational structures, physical models, reference frames, truncated Taylor differential algebras,
automatic domain splitting trees, and stability set hierarchies for mapping ballistic capture
orbits around Mars.

## Main declarations

* `Dynamics.BallisticCapture.Space3D`, `Dynamics.BallisticCapture.Space2D`,
  `Dynamics.BallisticCapture.cross3`, `Dynamics.BallisticCapture.norm_cross3_sq_add_inner_sq`.
* `Dynamics.BallisticCapture.RTNFrame`, `Dynamics.BallisticCapture.marsSunRTNFrame`.
* `Dynamics.BallisticCapture.PerturbingBody`, `Dynamics.BallisticCapture.SpacecraftSpec`,
  `Dynamics.BallisticCapture.marsCubeSatSpec`, `Dynamics.BallisticCapture.solarLuminosity`,
  `Dynamics.BallisticCapture.solarRadiationConst`, `Dynamics.BallisticCapture.srpGain`,
  `Dynamics.BallisticCapture.eomAccel`, `Dynamics.BallisticCapture.NondimUnits`,
  `Dynamics.BallisticCapture.marsNondimUnits`.
* `Dynamics.BallisticCapture.OrbitalPlaneElements`, `Dynamics.BallisticCapture.marsCapturePlane`,
  `Dynamics.BallisticCapture.periapsisSearchSpace`, `Dynamics.BallisticCapture.marsPeriapsisCrown`,
  `Dynamics.BallisticCapture.sqrtPeriodModel`, `Dynamics.BallisticCapture.marsSqrtPeriod`,
  `Dynamics.BallisticCapture.lnPeriodModel`, `Dynamics.BallisticCapture.marsLnPeriod`.
* `Dynamics.BallisticCapture.truncIdeal`, `Dynamics.BallisticCapture.TaylorDA`,
  `Dynamics.BallisticCapture.BoxDomain`, `Dynamics.BallisticCapture.marsSearchBox`,
  `Dynamics.BallisticCapture.ADSTree`, `Dynamics.BallisticCapture.ADSResolutionConfig`,
  `Dynamics.BallisticCapture.marsLowResConfig`, `Dynamics.BallisticCapture.marsHighResConfig`.
* `Dynamics.BallisticCapture.intSign`, `Dynamics.BallisticCapture.prevStep`,
  `Dynamics.BallisticCapture.nextStep`, `Dynamics.BallisticCapture.stepIndex`,
  `Dynamics.BallisticCapture.TrajectoryStepTag`, `Dynamics.BallisticCapture.PointwiseHierarchy`,
  `Dynamics.BallisticCapture.DAStepTag`, `Dynamics.BallisticCapture.DAHierarchy`,
  `Dynamics.BallisticCapture.BridgeClass`, `Dynamics.BallisticCapture.AlgoStepClassifier`,
  `Dynamics.BallisticCapture.CelestialTargetEnv`, `Dynamics.BallisticCapture.marsTargetEnv`.

## Source correspondence

Formalizes the definitions of T. Caleb, G. Merisio, P. Di Lizia, and F. Topputo, *Stable sets
mapping with Taylor differential algebra with application to ballistic capture orbits around Mars*,
`arXiv:2307.15129v1`: , , ,
, , , ,
, , , ,
, , ,
, , ,
, .

## Formalization Notes

None.
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace

namespace Dynamics.BallisticCapture

/-! ### Euclidean Spaces and Three-Dimensional Cross Product -/

/-- Three-dimensional real Euclidean space equipped with the $L^2$ inner product and norm. -/
abbrev Space3D := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional real Euclidean space equipped with the $L^2$ inner product and norm. -/
abbrev Space2D := EuclideanSpace ℝ (Fin 2)

/-- Maps a planar coordinate pair `(x, y)` to a vector in `Space2D`. -/
noncomputable def toSpace2D (p : ℝ × ℝ) : Space2D := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]

@[simp, grind =] theorem toSpace2D_apply_zero (p : ℝ × ℝ) : toSpace2D p 0 = p.1 := rfl
@[simp, grind =] theorem toSpace2D_apply_one (p : ℝ × ℝ) : toSpace2D p 1 = p.2 := rfl

/-- Standard vector cross product on `Space3D`, transported across `WithLp.equiv 2 (Fin 3 → ℝ)`. -/
noncomputable def cross3 (u v : Space3D) : Space3D :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (crossProduct (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v))

theorem cross3_def (u v : Space3D) :
    cross3 u v = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (crossProduct (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v)) := rfl

@[simp, grind =] theorem cross3_apply_zero (u v : Space3D) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 :=
  rfl
@[simp, grind =] theorem cross3_apply_one (u v : Space3D) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 :=
  rfl
@[simp, grind =] theorem cross3_apply_two (u v : Space3D) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 :=
  rfl
@[simp, grind =] theorem cross3_self (u : Space3D) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Antisymmetry of the three-dimensional Euclidean cross product. -/
theorem cross3_anticomm (u v : Space3D) : cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem neg_cross3 (u v : Space3D) : -cross3 u v = cross3 v u := by
  rw [cross3_anticomm, neg_neg]
@[simp, grind =] theorem cross3_zero_left (v : Space3D) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem cross3_zero_right (u : Space3D) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Left additivity of `cross3`. -/
theorem cross3_add_left (u₁ u₂ v : Space3D) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of `cross3`. -/
theorem cross3_add_right (u v₁ v₂ : Space3D) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by ext i; fin_cases i <;> simp <;> ring

/-- Left scalar linearity of `cross3`. -/
@[simp, grind =] theorem cross3_smul_left (c : ℝ) (u v : Space3D) :
    cross3 (c • u) v = c • cross3 u v := by ext i; fin_cases i <;> simp <;> ring

/-- Right scalar linearity of `cross3`. -/
@[simp, grind =] theorem cross3_smul_right (c : ℝ) (u v : Space3D) :
    cross3 u (c • v) = c • cross3 u v := by ext i; fin_cases i <;> simp <;> ring

private lemma inner_space3D_eq (u v : Space3D) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma norm_sq_space3D_eq (u : Space3D) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_space3D_eq]; ring

/-- Orthogonality of `cross3 u v` to its first argument `u`. -/
@[simp, grind =] theorem inner_self_cross3 (u v : Space3D) : ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [inner_space3D_eq]
  simp only [Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Orthogonality of `cross3 u v` to its second argument `v`. -/
@[simp, grind =] theorem inner_cross3_self (u v : Space3D) : ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_space3D_eq]
  simp only [Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Lagrange's identity for the Euclidean cross and inner products on `Space3D`. -/
theorem norm_cross3_sq_add_inner_sq (u v : Space3D) :
    ‖cross3 u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_space3D_eq, norm_sq_space3D_eq, norm_sq_space3D_eq, inner_space3D_eq]
  simp only [Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Vector triple product identity `cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w`. -/
theorem cross3_cross3_right (u v w : Space3D) :
    cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  rw [inner_space3D_eq, inner_space3D_eq]; ext i; fin_cases i <;> simp <;> ring

/-! ### Frozen Radial-Tangential-Normal Reference Frame -/

/-- Frozen radial-tangential-normal inertial reference frame centered at the target body. -/
@[ext]
structure RTNFrame where
  /-- Relative position vector from the primary body to the target body at the frozen epoch. -/
  rPT : Space3D
  /-- Relative velocity vector of the target body with respect to the primary body at epoch. -/
  vPT : Space3D
  /-- Non-collinearity of `rPT` and `vPT`, ensuring a well-defined orbital plane normal. -/
  cross_ne_zero : cross3 rPT vPT ≠ 0

/-- The primary-to-target position vector in an `RTNFrame` is nonzero. -/
theorem RTNFrame.rPT_ne_zero (F : RTNFrame) : F.rPT ≠ 0 :=
  fun h ↦ F.cross_ne_zero (by rw [h, cross3_zero_left])

/-- The primary-to-target velocity vector in an `RTNFrame` is nonzero. -/
theorem RTNFrame.vPT_ne_zero (F : RTNFrame) : F.vPT ≠ 0 :=
  fun h ↦ F.cross_ne_zero (by rw [h, cross3_zero_right])

/-- Specific orbital angular momentum vector `rPT × vPT` of the target around the primary. -/
noncomputable def RTNFrame.angMom (F : RTNFrame) : Space3D := cross3 F.rPT F.vPT
theorem RTNFrame.angMom_def (F : RTNFrame) : F.angMom = cross3 F.rPT F.vPT := rfl

/-- The specific orbital angular momentum vector of an `RTNFrame` is nonzero. -/
theorem RTNFrame.angMom_ne_zero (F : RTNFrame) : F.angMom ≠ 0 := F.cross_ne_zero

/-- Radial unit basis vector `ex` aligned with the primary-to-target direction `rPT`. -/
noncomputable def RTNFrame.ex (F : RTNFrame) : Space3D := ‖F.rPT‖⁻¹ • F.rPT
theorem RTNFrame.ex_def (F : RTNFrame) : F.ex = ‖F.rPT‖⁻¹ • F.rPT := rfl

/-- Normal unit basis vector `ez` aligned with the specific orbital angular momentum `angMom`. -/
noncomputable def RTNFrame.ez (F : RTNFrame) : Space3D := ‖F.angMom‖⁻¹ • F.angMom
theorem RTNFrame.ez_def (F : RTNFrame) : F.ez = ‖F.angMom‖⁻¹ • F.angMom := rfl

/-- Tangential unit basis vector `ey = ez × ex` completing the dextral orthonormal triad. -/
noncomputable def RTNFrame.ey (F : RTNFrame) : Space3D := cross3 F.ez F.ex
theorem RTNFrame.ey_def (F : RTNFrame) : F.ey = cross3 F.ez F.ex := rfl

/-- Concrete Sun-Mars `RTNFrame` (`rPT = (227939200, 0, 0)` km, `vPT = (0, 24.07, 0)` km/s). -/
noncomputable def marsSunRTNFrame : RTNFrame where
  rPT := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![227939200, 0, 0]
  vPT := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 2407 / 100, 0]
  cross_ne_zero h := by
    have h2 : cross3 ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![227939200, 0, 0])
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 2407 / 100, 0]) 2 = (0 : Space3D) 2 :=
      congrArg (fun x : Space3D ↦ x 2) h
    simp only [Fin.isValue, cross3_apply_two, PiLp.zero_apply] at h2; norm_num at h2

@[simp] theorem marsSunRTNFrame_rPT :
    marsSunRTNFrame.rPT = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![227939200, 0, 0] := rfl
@[simp] theorem marsSunRTNFrame_vPT :
    marsSunRTNFrame.vPT = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 2407 / 100, 0] := rfl

/-! ### Spacecraft, Solar Radiation Pressure, Restricted N-Body EoM, and Nondimensional Units -/

/-- The eight gravitational perturbing bodies in the Mars-centered restricted $N$-body model. -/
inductive PerturbingBody where
  /-- The Sun. -/ | sun
  /-- Mercury. -/ | mercury
  /-- Venus. -/ | venus
  /-- Earth-Moon barycenter. -/ | earthBary
  /-- Jupiter system barycenter. -/ | jupiterBary
  /-- Saturn system barycenter. -/ | saturnBary
  /-- Martian moon Phobos. -/ | phobos
  /-- Martian moon Deimos. -/ | deimos
  deriving DecidableEq

/-- Enumeration of all eight perturbing bodies in `PerturbingBody`. -/
instance : Fintype PerturbingBody where
  elems := {.sun, .mercury, .venus, .earthBary, .jupiterBary, .saturnBary, .phobos, .deimos}
  complete x := by cases x <;> simp

@[simp] theorem card_perturbingBody : Fintype.card PerturbingBody = 8 := by decide

/-- Physical specifications of a spacecraft subject to cannonball solar radiation pressure. -/
@[ext]
structure SpacecraftSpec where
  /-- Spacecraft mass $m$ in kilograms. -/
  mass : ℝ
  /-- Sun-projected cross-sectional area $A$ in square meters. -/
  area : ℝ
  /-- Dimensionless reflectivity coefficient $C_r$. -/
  cr : ℝ
  /-- Strictly positive spacecraft mass. -/
  mass_pos : 0 < mass
  /-- Strictly positive Sun-projected area. -/
  area_pos : 0 < area
  /-- Strictly positive reflectivity coefficient. -/
  cr_pos : 0 < cr

/-- Concrete 12U deep-space CubeSat specifications (`m = 24` kg, `A = 0.32` m², `C_r = 1.3`). -/
noncomputable def marsCubeSatSpec : SpacecraftSpec :=
  ⟨24, 32 / 100, 13 / 10, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem marsCubeSatSpec_mass : marsCubeSatSpec.mass = 24 := rfl
@[simp, grind =] theorem marsCubeSatSpec_area : marsCubeSatSpec.area = 32 / 100 := rfl
@[simp, grind =] theorem marsCubeSatSpec_cr : marsCubeSatSpec.cr = 13 / 10 := rfl

/-- Solar luminosity $L = S_{\odot} \cdot 4 \pi d_{\mathrm{AU}}^2$. -/
noncomputable def solarLuminosity (sSun dAU : ℝ) : ℝ := sSun * (4 * Real.pi * dAU ^ 2)
theorem solarLuminosity_def (sSun dAU : ℝ) :
    solarLuminosity sSun dAU = sSun * (4 * Real.pi * dAU ^ 2) := rfl

/-- Solar radiation pressure constant $Q = L C_r / (4 \pi c)$. -/
noncomputable def solarRadiationConst (luminosity cr c : ℝ) : ℝ :=
  luminosity * cr / (4 * Real.pi * c)
theorem solarRadiationConst_def (luminosity cr c : ℝ) :
    solarRadiationConst luminosity cr c = luminosity * cr / (4 * Real.pi * c) := rfl

/-- Cannonball solar radiation pressure acceleration factor $Q A / m$ for spacecraft `sc`. -/
noncomputable def srpGain (q : ℝ) (sc : SpacecraftSpec) : ℝ := q * sc.area / sc.mass
theorem srpGain_def (q : ℝ) (sc : SpacecraftSpec) : srpGain q sc = q * sc.area / sc.mass := rfl

/-- Vacuum speed of light $c = 299792458$ m/s from SPICE. -/
noncomputable def speedOfLightMS : ℝ := 299792458
theorem speedOfLightMS_def : speedOfLightMS = 299792458 := rfl

/-- Solar constant $S_{\odot} = 1367.5$ W/m² at $1$ AU. -/
noncomputable def solarConstantWM2 : ℝ := 13675 / 10
theorem solarConstantWM2_def : solarConstantWM2 = 13675 / 10 := rfl

/-- Astronomical unit $d_{\mathrm{AU}} = 149597870613.6889$ m from SPICE. -/
noncomputable def astronomicalUnitM : ℝ := 1495978706136889 / 10000
theorem astronomicalUnitM_def : astronomicalUnitM = 1495978706136889 / 10000 := rfl

/-- Solar radiation pressure constant $Q$ evaluated for `marsCubeSatSpec` under SPICE constants. -/
noncomputable def marsCubeSatSolarQ : ℝ :=
  solarRadiationConst (solarLuminosity solarConstantWM2 astronomicalUnitM)
    marsCubeSatSpec.cr speedOfLightMS
theorem marsCubeSatSolarQ_def :
    marsCubeSatSolarQ = solarRadiationConst (solarLuminosity solarConstantWM2 astronomicalUnitM)
      marsCubeSatSpec.cr speedOfLightMS := rfl

/-- Mean equatorial radius of Mars $R_{\mathrm{Mars}} = 3396$ km. -/
noncomputable def marsRadiusKm : ℝ := 3396
theorem marsRadiusKm_def : marsRadiusKm = 3396 := rfl

/-- Gravitational parameter of Mars $\mu_t = 42828.376$ km³/s². -/
noncomputable def marsGravParamKm3S2 : ℝ := 42828376 / 1000
theorem marsGravParamKm3S2_def : marsGravParamKm3S2 = 42828376 / 1000 := rfl

/-- Strict positivity of `marsRadiusKm`. -/
theorem marsRadiusKm_pos : 0 < marsRadiusKm := by rw [marsRadiusKm_def]; norm_num
/-- Strict positivity of `marsGravParamKm3S2`. -/
theorem marsGravParamKm3S2_pos : 0 < marsGravParamKm3S2 := by rw [marsGravParamKm3S2_def]; norm_num

/-- Spacecraft acceleration in a non-rotating target-centered frame under restricted $N$-body
gravitational perturbations and cannonball solar radiation pressure. -/
noncomputable def eomAccel {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) : Space3D :=
  -(muTarget / ‖r‖ ^ 3) • r -
    ∑ i ∈ perturbers,
      muBody i • ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i)) +
    (srpParam / ‖r - rSun‖ ^ 3) • (r - rSun)

theorem eomAccel_def {ι : Type*} (muTarget srpParam : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) :
    eomAccel muTarget srpParam perturbers muBody rBody rSun r =
      -(muTarget / ‖r‖ ^ 3) • r -
        ∑ i ∈ perturbers,
          muBody i • ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i)) +
        (srpParam / ‖r - rSun‖ ^ 3) • (r - rSun) := rfl

@[simp] theorem eomAccel_empty {ι : Type*} (muTarget srpParam : ℝ)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) :
    eomAccel muTarget srpParam ∅ muBody rBody rSun r =
      -(muTarget / ‖r‖ ^ 3) • r + (srpParam / ‖r - rSun‖ ^ 3) • (r - rSun) := by simp [eomAccel]

@[simp] theorem eomAccel_zero_srp {ι : Type*} (muTarget : ℝ) (perturbers : Finset ι)
    (muBody : ι → ℝ) (rBody : ι → Space3D) (rSun r : Space3D) :
    eomAccel muTarget 0 perturbers muBody rBody rSun r =
      -(muTarget / ‖r‖ ^ 3) • r - ∑ i ∈ perturbers,
        muBody i • ((1 / ‖rBody i‖ ^ 3) • rBody i + (1 / ‖r - rBody i‖ ^ 3) • (r - rBody i)) := by
  simp [eomAccel]

/-- Characteristic gravitational and length units for nondimensionalizing orbital dynamics. -/
@[ext]
structure NondimUnits where
  /-- Characteristic gravitational parameter unit $\mathrm{MU}$. -/
  mu : ℝ
  /-- Characteristic length unit $\mathrm{LU}$. -/
  lu : ℝ
  /-- Strictly positive gravitational parameter unit. -/
  mu_pos : 0 < mu
  /-- Strictly positive length unit. -/
  lu_pos : 0 < lu

/-- Derived characteristic time unit $\mathrm{TU} = \sqrt{\mathrm{LU}^3 / \mathrm{MU}}$. -/
noncomputable def NondimUnits.tu (U : NondimUnits) : ℝ := Real.sqrt (U.lu ^ 3 / U.mu)
theorem NondimUnits.tu_def (U : NondimUnits) : U.tu = Real.sqrt (U.lu ^ 3 / U.mu) := rfl

/-- Derived characteristic velocity unit $\mathrm{VU} = \mathrm{LU} / \mathrm{TU}$. -/
noncomputable def NondimUnits.vu (U : NondimUnits) : ℝ := U.lu / U.tu
theorem NondimUnits.vu_def (U : NondimUnits) : U.vu = U.lu / U.tu := rfl

/-- Strict positivity of the derived time unit `U.tu`. -/
theorem NondimUnits.tu_pos (U : NondimUnits) : 0 < U.tu :=
  Real.sqrt_pos.mpr (div_pos (pow_pos U.lu_pos 3) U.mu_pos)

/-- Strict positivity of the derived velocity unit `U.vu`. -/
theorem NondimUnits.vu_pos (U : NondimUnits) : 0 < U.vu := div_pos U.lu_pos U.tu_pos

/-- Concrete Mars nondimensionalization units ($\mathrm{MU} = 42828.376$ km³/s², `LU = 3396` km). -/
noncomputable def marsNondimUnits : NondimUnits :=
  ⟨marsGravParamKm3S2, marsRadiusKm, marsGravParamKm3S2_pos, marsRadiusKm_pos⟩

@[simp, grind =] theorem marsNondimUnits_mu : marsNondimUnits.mu = marsGravParamKm3S2 := rfl
@[simp, grind =] theorem marsNondimUnits_lu : marsNondimUnits.lu = marsRadiusKm := rfl

/-! ### Keplerian Periapsis Search Space and Revolution Period Regressions -/

/-- Osculating orbital plane parameters and target radius defining a capture search crown. -/
@[ext]
structure OrbitalPlaneElements where
  /-- Orbital inclination $i$ in radians. -/
  inc : ℝ
  /-- Right ascension of the ascending node $\mathrm{RAAN}$ in radians. -/
  raan : ℝ
  /-- Osculating eccentricity $e \in [0, 1)$. -/
  ecc : ℝ
  /-- Target planet equatorial radius in kilometers. -/
  rMars : ℝ
  /-- Nonnegative eccentricity. -/
  ecc_nonneg : 0 ≤ ecc
  /-- Elliptic eccentricity strictly below unity. -/
  ecc_lt_one : ecc < 1
  /-- Strictly positive target planet radius. -/
  rMars_pos : 0 < rMars

/-- Selected Mars capture plane (`i = 0.6283` rad, `RAAN = 0.6283` rad, `e = 0.99`, `R = 3396`). -/
noncomputable def marsCapturePlane : OrbitalPlaneElements :=
  ⟨6283 / 10000, 6283 / 10000, 99 / 100, 3396, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem marsCapturePlane_inc : marsCapturePlane.inc = 6283 / 10000 := rfl
@[simp, grind =] theorem marsCapturePlane_raan : marsCapturePlane.raan = 6283 / 10000 := rfl
@[simp, grind =] theorem marsCapturePlane_ecc : marsCapturePlane.ecc = 99 / 100 := rfl
@[simp, grind =] theorem marsCapturePlane_rMars : marsCapturePlane.rMars = 3396 := rfl

/-- Keplerian periapsis crown $[R + 100, 5 R] \times (-\pi, \pi]$ in $(r_p, \omega)$ coordinates. -/
noncomputable def periapsisSearchSpace (rMars : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (rMars + 100) (5 * rMars) ×ˢ Set.Ioc (-Real.pi) Real.pi

theorem periapsisSearchSpace_def (rMars : ℝ) :
    periapsisSearchSpace rMars = Set.Icc (rMars + 100) (5 * rMars) ×ˢ Set.Ioc (-Real.pi) Real.pi :=
  rfl

@[simp, grind =] theorem mem_periapsisSearchSpace_iff {rMars : ℝ} {p : ℝ × ℝ} :
    p ∈ periapsisSearchSpace rMars ↔
      (rMars + 100 ≤ p.1 ∧ p.1 ≤ 5 * rMars) ∧ (-Real.pi < p.2 ∧ p.2 ≤ Real.pi) := Set.mem_prod

/-- Mars periapsis-crown search space $[3496, 16980] \times (-\pi, \pi]$ in $(r_p, \omega)$. -/
noncomputable def marsPeriapsisCrown : Set (ℝ × ℝ) := periapsisSearchSpace marsRadiusKm
theorem marsPeriapsisCrown_def : marsPeriapsisCrown = periapsisSearchSpace marsRadiusKm := rfl

/-- Square-root revolution period regression model $T_{\sqrt{\cdot}}(r_p) = a + b \sqrt{r_p}$. -/
noncomputable def sqrtPeriodModel (a b rp : ℝ) : ℝ := a + b * Real.sqrt rp
theorem sqrtPeriodModel_def (a b rp : ℝ) : sqrtPeriodModel a b rp = a + b * Real.sqrt rp := rfl

/-- Mars square-root revolution period regression with $A = -0.19329$ and $B = 2.10555$. -/
noncomputable def marsSqrtPeriod : ℝ → ℝ := sqrtPeriodModel (-19329 / 100000) (210555 / 100000)
theorem marsSqrtPeriod_def :
    marsSqrtPeriod = sqrtPeriodModel (-19329 / 100000) (210555 / 100000) := rfl

/-- Logarithmic revolution period regression model $T_{\ln(\cdot)}(r_p) = a + b \ln(r_p)$. -/
noncomputable def lnPeriodModel (a b rp : ℝ) : ℝ := a + b * Real.log rp
theorem lnPeriodModel_def (a b rp : ℝ) : lnPeriodModel a b rp = a + b * Real.log rp := rfl

/-- Mars logarithmic revolution period regression with $A = -7.35410$ and $B = 1.44254$. -/
noncomputable def marsLnPeriod : ℝ → ℝ := lnPeriodModel (-735410 / 100000) (144254 / 100000)
theorem marsLnPeriod_def : marsLnPeriod = lnPeriodModel (-735410 / 100000) (144254 / 100000) := rfl

/-! ### Truncated Taylor Differential Algebra and Automatic Domain Splitting -/

/-- Homogeneous maximal-ideal power $\langle X_0, \dots, X_{v-1} \rangle^{k+1}$ in $v$ variables. -/
noncomputable def truncIdeal (v k : ℕ) : Ideal (MvPolynomial (Fin v) ℝ) :=
  (Ideal.span (Set.range (MvPolynomial.X : Fin v → MvPolynomial (Fin v) ℝ))) ^ (k + 1)
theorem truncIdeal_def (v k : ℕ) :
    truncIdeal v k =
      (Ideal.span (Set.range (MvPolynomial.X : Fin v → MvPolynomial (Fin v) ℝ))) ^ (k + 1) := rfl

/-- The truncation ideal `truncIdeal v k` is a proper ideal of `MvPolynomial (Fin v) ℝ`. -/
theorem truncIdeal_ne_top (v k : ℕ) : truncIdeal v k ≠ ⊤ := by
  intro htop
  have hmem : (1 : MvPolynomial (Fin v) ℝ) ∈ truncIdeal v k := htop ▸ Submodule.mem_top
  have hle : truncIdeal v k ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin v → MvPolynomial (Fin v) ℝ)) :=
    Ideal.pow_le_self (Nat.succ_ne_zero k)
  have hker : Ideal.span (Set.range (MvPolynomial.X : Fin v → MvPolynomial (Fin v) ℝ)) ≤
      RingHom.ker (MvPolynomial.eval (0 : Fin v → ℝ)) := by
    rw [Ideal.span_le]; rintro p ⟨j, rfl⟩; simp [RingHom.mem_ker]
  have hzero : MvPolynomial.eval (0 : Fin v → ℝ) 1 = 0 := hker (hle hmem)
  simp at hzero

/-- Truncated Taylor differential algebra of order `k` in `v` variables over `ℝ`. -/
abbrev TaylorDA (v k : ℕ) := MvPolynomial (Fin v) ℝ ⧸ truncIdeal v k

/-- Every truncated Taylor algebra `TaylorDA v k` is nontrivial (`0 ≠ 1`). -/
instance (v k : ℕ) : Nontrivial (TaylorDA v k) :=
  Ideal.Quotient.nontrivial_iff.mpr (truncIdeal_ne_top v k)

/-- Distinctness of zero and one in `TaylorDA v k`. -/
theorem zero_ne_one_taylorDA (v k : ℕ) : (0 : TaylorDA v k) ≠ 1 := zero_ne_one

/-- Axis-aligned $v$-dimensional hyperrectangular domain with positive half-widths. -/
@[ext]
structure BoxDomain (v : ℕ) where
  /-- Coordinate center $c \in \mathbb{R}^v$ (constant part of the Taylor expansion). -/
  center : Fin v → ℝ
  /-- Strictly positive coordinate half-widths $h \in (0, \infty)^v$. -/
  halfWidth : Fin v → ℝ
  /-- Every coordinate half-width is strictly positive. -/
  halfWidth_pos : ∀ j, 0 < halfWidth j

/-- Closed hyperrectangle $\prod_{j < v} [c_j - h_j, c_j + h_j]$ represented by `B`. -/
def BoxDomain.closedSet {v : ℕ} (B : BoxDomain v) : Set (Fin v → ℝ) :=
  {x | ∀ j, x j ∈ Set.Icc (B.center j - B.halfWidth j) (B.center j + B.halfWidth j)}
theorem BoxDomain.closedSet_def {v : ℕ} (B : BoxDomain v) :
    B.closedSet =
      {x | ∀ j, x j ∈ Set.Icc (B.center j - B.halfWidth j) (B.center j + B.halfWidth j)} := rfl

@[simp, grind =] theorem BoxDomain.mem_closedSet_iff {v : ℕ} {B : BoxDomain v} {x : Fin v → ℝ} :
    x ∈ B.closedSet ↔
      ∀ j, B.center j - B.halfWidth j ≤ x j ∧ x j ≤ B.center j + B.halfWidth j := Iff.rfl

/-- Half-open hyperrectangle $\prod_{j < v} (c_j - h_j, c_j + h_j]$ represented by `B`. -/
def BoxDomain.iocSet {v : ℕ} (B : BoxDomain v) : Set (Fin v → ℝ) :=
  {x | ∀ j, x j ∈ Set.Ioc (B.center j - B.halfWidth j) (B.center j + B.halfWidth j)}
theorem BoxDomain.iocSet_def {v : ℕ} (B : BoxDomain v) :
    B.iocSet =
      {x | ∀ j, x j ∈ Set.Ioc (B.center j - B.halfWidth j) (B.center j + B.halfWidth j)} := rfl

@[simp, grind =] theorem BoxDomain.mem_iocSet_iff {v : ℕ} {B : BoxDomain v} {x : Fin v → ℝ} :
    x ∈ B.iocSet ↔
      ∀ j, B.center j - B.halfWidth j < x j ∧ x j ≤ B.center j + B.halfWidth j := Iff.rfl

/-- The center of any `BoxDomain` lies in its closed hyperrectangle. -/
theorem BoxDomain.center_mem_closedSet {v : ℕ} (B : BoxDomain v) : B.center ∈ B.closedSet :=
  fun j ↦ ⟨by linarith [B.halfWidth_pos j], by linarith [B.halfWidth_pos j]⟩

/-- The center of any `BoxDomain` lies in its half-open hyperrectangle. -/
theorem BoxDomain.center_mem_iocSet {v : ℕ} (B : BoxDomain v) : B.center ∈ B.iocSet :=
  fun j ↦ ⟨by linarith [B.halfWidth_pos j], by linarith [B.halfWidth_pos j]⟩

/-- Concrete two-dimensional `BoxDomain` spanning $[3496, 16980] \times [-\pi, \pi]$. -/
noncomputable def marsSearchBox : BoxDomain 2 where
  center := ![(3496 + 16980) / 2, 0]
  halfWidth := ![(16980 - 3496) / 2, Real.pi]
  halfWidth_pos j := by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]; exact Real.pi_pos

@[simp, grind =]
theorem marsSearchBox_center_zero : marsSearchBox.center 0 = (3496 + 16980) / 2 := rfl
@[simp, grind =] theorem marsSearchBox_center_one : marsSearchBox.center 1 = 0 := rfl
@[simp, grind =]
theorem marsSearchBox_halfWidth_zero : marsSearchBox.halfWidth 0 = (16980 - 3496) / 2 := rfl
@[simp, grind =] theorem marsSearchBox_halfWidth_one : marsSearchBox.halfWidth 1 = Real.pi := rfl

/-- Binary domain-subdivision tree generated by automatic domain splitting in $v$ variables. -/
inductive ADSTree (v : ℕ) where
  /-- Unsplit or terminal sub-domain `box`, recording consistency status and split depth. -/
  | leaf (box : BoxDomain v) (consistent : Bool) (splits : ℕ)
  /-- Binary split along coordinate `axis` into `left` and `right` child trees. -/
  | branch (axis : Fin v) (left right : ADSTree v)

/-- Initial grid resolution, split budget, and Taylor order for an ADS simulation campaign. -/
@[ext]
structure ADSResolutionConfig where
  /-- Number of initial sub-domains along each search-space axis. -/
  gridSide : ℕ
  /-- Maximum number of binary splits permitted per initial sub-domain before inconsistency. -/
  maxSplits : ℕ
  /-- Truncation order $k$ of the Taylor differential algebra polynomials. -/
  daOrder : ℕ

/-- Low-resolution Mars mapping configuration ($32 \times 32$ grid, $9$ max splits, order $20$). -/
def marsLowResConfig : ADSResolutionConfig := ⟨32, 9, 20⟩
@[simp, grind =] theorem marsLowResConfig_gridSide : marsLowResConfig.gridSide = 32 := rfl
@[simp, grind =] theorem marsLowResConfig_maxSplits : marsLowResConfig.maxSplits = 9 := rfl
@[simp, grind =] theorem marsLowResConfig_daOrder : marsLowResConfig.daOrder = 20 := rfl

/-- High-resolution Mars configuration ($128 \times 128$ grid, $10$ max splits, order $20$). -/
def marsHighResConfig : ADSResolutionConfig := ⟨128, 10, 20⟩
@[simp, grind =] theorem marsHighResConfig_gridSide : marsHighResConfig.gridSide = 128 := rfl
@[simp, grind =] theorem marsHighResConfig_maxSplits : marsHighResConfig.maxSplits = 10 := rfl
@[simp, grind =] theorem marsHighResConfig_daOrder : marsHighResConfig.daOrder = 20 := rfl

/-! ### Signed Propagation Steps, Stability Hierarchies, and Classification Bridge -/

/-- Integer sign function $\mathrm{sgn}(i) \in \{-1, 0, 1\}$ encoding propagation direction. -/
def intSign (i : ℤ) : ℤ := if 0 < i then 1 else if i < 0 then -1 else 0
theorem intSign_def (i : ℤ) : intSign i = if 0 < i then 1 else if i < 0 then -1 else 0 := rfl

/-- Predecessor step $i - \mathrm{sgn}(i)$ moving one step toward $0$. -/
def prevStep (i : ℤ) : ℤ := i - intSign i
theorem prevStep_def (i : ℤ) : prevStep i = i - intSign i := rfl

/-- Successor step $i + \mathrm{sgn}(i)$ advancing one step away from $0$ along `i`'s sign. -/
def nextStep (i : ℤ) : ℤ := i + intSign i
theorem nextStep_def (i : ℤ) : nextStep i = i + intSign i := rfl

/-- Directed step index $\mathrm{sgn}(i) \cdot j$ along the propagation direction of `i`. -/
def stepIndex (i : ℤ) (j : ℕ) : ℤ := intSign i * (j : ℤ)
theorem stepIndex_def (i : ℤ) (j : ℕ) : stepIndex i j = intSign i * (j : ℤ) := rfl

@[simp, grind =] theorem intSign_zero : intSign 0 = 0 := rfl
@[simp, grind =] theorem intSign_of_pos {i : ℤ} (hi : 0 < i) : intSign i = 1 := by
  simp [intSign, hi]
@[simp, grind =] theorem intSign_of_neg {i : ℤ} (hi : i < 0) : intSign i = -1 := by
  simp [intSign, show ¬ 0 < i by omega, hi]

@[simp, grind =] theorem intSign_neg (i : ℤ) : intSign (-i) = -intSign i := by
  rcases lt_trichotomy i 0 with h | rfl | h
  · rw [intSign_of_neg h, intSign_of_pos (by omega)]; rfl
  · simp
  · rw [intSign_of_pos h, intSign_of_neg (by omega)]

@[simp, grind =] theorem intSign_eq_zero_iff {i : ℤ} : intSign i = 0 ↔ i = 0 := by
  rcases lt_trichotomy i 0 with h | rfl | h
  · simp [intSign_of_neg h, h.ne]
  · simp
  · simp [intSign_of_pos h, h.ne']

@[simp, grind =] theorem intSign_mul_self_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    intSign i * intSign i = 1 := by
  rcases hi.lt_or_gt with h | h <;> simp [intSign_of_neg, intSign_of_pos, h]

@[simp, grind =] theorem prevStep_zero : prevStep 0 = 0 := rfl
theorem prevStep_of_pos {i : ℤ} (hi : 0 < i) : prevStep i = i - 1 := by
  simp [prevStep, intSign_of_pos hi]
theorem prevStep_of_neg {i : ℤ} (hi : i < 0) : prevStep i = i + 1 := by
  rw [prevStep_def, intSign_of_neg hi]; ring

@[simp, grind =] theorem nextStep_zero : nextStep 0 = 0 := rfl
theorem nextStep_of_pos {i : ℤ} (hi : 0 < i) : nextStep i = i + 1 := by
  simp [nextStep, intSign_of_pos hi]
theorem nextStep_of_neg {i : ℤ} (hi : i < 0) : nextStep i = i - 1 := by
  rw [nextStep_def, intSign_of_neg hi]; ring

@[simp, grind =] theorem prevStep_nextStep_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    prevStep (nextStep i) = i := by
  rcases hi.lt_or_gt with h | h
  · rw [nextStep_of_neg h, prevStep_of_neg (by omega)]; ring
  · rw [nextStep_of_pos h, prevStep_of_pos (by omega)]; ring

@[simp, grind =] theorem natAbs_prevStep_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    (prevStep i).natAbs = i.natAbs - 1 := by
  rcases hi.lt_or_gt with h | h
  · rw [prevStep_of_neg h]; omega
  · rw [prevStep_of_pos h]; omega

@[simp, grind =] theorem natAbs_nextStep_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    (nextStep i).natAbs = i.natAbs + 1 := by
  rcases hi.lt_or_gt with h | h
  · rw [nextStep_of_neg h]; omega
  · rw [nextStep_of_pos h]; omega

@[simp, grind =] theorem stepIndex_zero_left (j : ℕ) : stepIndex 0 j = 0 := by simp [stepIndex]
@[simp, grind =] theorem stepIndex_zero_right (i : ℤ) : stepIndex i 0 = 0 := by simp [stepIndex]

@[simp, grind =] theorem stepIndex_natAbs_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    stepIndex i i.natAbs = i := by
  rcases hi.lt_or_gt with h | h
  · rw [stepIndex_def, intSign_of_neg h]; omega
  · rw [stepIndex_def, intSign_of_pos h]; omega

@[simp, grind =] theorem intSign_stepIndex_of_pos {i : ℤ} {j : ℕ} (hj : 0 < j) :
    intSign (stepIndex i j) = intSign i := by
  rcases lt_trichotomy i 0 with h | rfl | h
  · rw [stepIndex_def, intSign_of_neg h, intSign_of_neg (by omega : (-1 : ℤ) * (j : ℤ) < 0)]
  · simp
  · rw [stepIndex_def, intSign_of_pos h, intSign_of_pos (by omega : 0 < (1 : ℤ) * (j : ℤ))]

/-- Outcome tags for point-wise trajectory classification at a nonzero revolution step. -/
inductive TrajectoryStepTag where
  /-- Weakly stable trajectory ($\mathcal{W}_i$). -/ | stable
  /-- Unstable trajectory ($\mathcal{X}_i$). -/ | escaped
  /-- Target-crash trajectory ($\mathcal{K}_i$). -/ | targetCrash
  /-- Moon-crash trajectory ($\mathcal{M}_i$). -/ | moonCrash
  /-- Acrobatic trajectory ($\mathcal{D}_i$). -/ | acrobatic
  deriving DecidableEq

/-- Enumeration of all five point-wise trajectory classification tags. -/
instance : Fintype TrajectoryStepTag where
  elems := {.stable, .escaped, .targetCrash, .moonCrash, .acrobatic}
  complete x := by cases x <;> simp

@[simp] theorem card_trajectoryStepTag : Fintype.card TrajectoryStepTag = 5 := by decide

/-- Selects the subset corresponding to `tag` among the five point-wise step subsets. -/
def TrajectoryStepTag.select {α : Type*} (W X K M D : Set α) : TrajectoryStepTag → Set α
  | .stable => W | .escaped => X | .targetCrash => K | .moonCrash => M | .acrobatic => D

/-- Point-wise weak-stability-boundary set hierarchy over search space `omega`. -/
@[ext]
structure PointwiseHierarchy {α : Type*} (omega : Set α) where
  /-- Weakly stable sets $\mathcal{W}_i$. -/ W : ℤ → Set α
  /-- Escape (unstable) sets $\mathcal{X}_i$. -/ X : ℤ → Set α
  /-- Target-crash sets $\mathcal{K}_i$. -/ K : ℤ → Set α
  /-- Moon-crash sets $\mathcal{M}_i$. -/ M : ℤ → Set α
  /-- Acrobatic sets $\mathcal{D}_i$. -/ D : ℤ → Set α
  /-- Base condition $\mathcal{W}_0 = \Omega$. -/ W_zero : W 0 = omega
  /-- At every nonzero step `i`, the five outcome sets partition `W (prevStep i)` by union. -/
  step_union : ∀ {i : ℤ}, i ≠ 0 → W i ∪ X i ∪ K i ∪ M i ∪ D i = W (prevStep i)
  /-- At every nonzero step `i`, the five outcome sets are pairwise disjoint. -/
  step_disjoint : ∀ {i : ℤ}, i ≠ 0 →
    Pairwise (fun a b ↦
      Disjoint (TrajectoryStepTag.select (W i) (X i) (K i) (M i) (D i) a)
        (TrajectoryStepTag.select (W i) (X i) (K i) (M i) (D i) b))

/-- Outcome tags for differential-algebra sub-domain classification at a nonzero period step. -/
inductive DAStepTag where
  /-- Inconsistent sub-domain ($\hat{\mathcal{I}}_i$). -/ | inconsistent
  /-- Consistent weakly stable sub-domain ($\hat{\mathcal{W}}_i$). -/ | stable
  /-- Consistent escaped sub-domain ($\hat{\mathcal{X}}_i$). -/ | escaped
  /-- Consistent target-crash sub-domain ($\hat{\mathcal{K}}_i$). -/ | targetCrash
  /-- Consistent moon-crash sub-domain ($\hat{\mathcal{M}}_i$). -/ | moonCrash
  deriving DecidableEq

/-- Enumeration of all five differential-algebra classification tags. -/
instance : Fintype DAStepTag where
  elems := {.inconsistent, .stable, .escaped, .targetCrash, .moonCrash}
  complete x := by cases x <;> simp

@[simp] theorem card_daStepTag : Fintype.card DAStepTag = 5 := by decide

/-- Selects the subset corresponding to `tag` among the five differential-algebra step subsets. -/
def DAStepTag.select {α : Type*} (I W X K M : Set α) : DAStepTag → Set α
  | .inconsistent => I | .stable => W | .escaped => X | .targetCrash => K | .moonCrash => M

/-- Differential-algebra and automatic-domain-splitting set hierarchy over search space `omega`. -/
@[ext]
structure DAHierarchy {α : Type*} (omega : Set α) where
  /-- Inconsistent sets $\hat{\mathcal{I}}_i$ ruled out by split-depth exhaustion. -/ I : ℤ → Set α
  /-- Consistent weakly stable sets $\hat{\mathcal{W}}_i$. -/ W : ℤ → Set α
  /-- Consistent escape (unstable) sets $\hat{\mathcal{X}}_i$. -/ X : ℤ → Set α
  /-- Consistent target-crash sets $\hat{\mathcal{K}}_i$. -/ K : ℤ → Set α
  /-- Consistent moon-crash sets $\hat{\mathcal{M}}_i$. -/ M : ℤ → Set α
  /-- Base condition $\hat{\mathcal{W}}_0 = \Omega$. -/ W_zero : W 0 = omega
  /-- At every nonzero step `i`, the five DA outcome sets cover `W (prevStep i)`. -/
  step_union : ∀ {i : ℤ}, i ≠ 0 → I i ∪ W i ∪ X i ∪ K i ∪ M i = W (prevStep i)
  /-- At every nonzero step `i`, the five DA outcome sets are pairwise disjoint. -/
  step_disjoint : ∀ {i : ℤ}, i ≠ 0 →
    Pairwise (fun a b ↦
      Disjoint (DAStepTag.select (I i) (W i) (X i) (K i) (M i) a)
        (DAStepTag.select (I i) (W i) (X i) (K i) (M i) b))

/-- Classification labels pairing differential-algebra sets with point-wise reference sets. -/
inductive BridgeClass where
  /-- Weakly stable class $\hat{\mathcal{W}}_i \leftrightarrow \mathcal{W}_i$. -/ | stable (i : ℤ)
  /-- Escaped class $\hat{\mathcal{X}}_i \leftrightarrow \mathcal{X}_i$. -/ | escaped (i : ℤ)
  /-- Crash class $\hat{\mathcal{K}}_i \leftrightarrow \mathcal{K}_i$. -/ | targetCrash (i : ℤ)
  /-- Moon-crash class $\hat{\mathcal{M}}_i \leftrightarrow \mathcal{M}_i$. -/ | moonCrash (i : ℤ)
  /-- Acrobatic class $\emptyset \leftrightarrow \mathcal{D}_i$. -/ | acrobatic (i : ℤ)
  /-- Inconsistent class $\hat{\mathcal{I}}_i \leftrightarrow \emptyset$. -/ | inconsistent (i : ℤ)
  /-- Ballistic capture class $\hat{\mathcal{C}}_{-1}^n \leftrightarrow \mathcal{C}_{-1}^n$. -/
  | capture (n : ℕ)
  /-- Domain consistency class $\hat{\Omega}_i \leftrightarrow \Omega$. -/ | domain (i : ℤ)
  deriving DecidableEq

section HierarchyAPI

variable {α : Type*} {omega : Set α}

/-- Indexed branch selector returning one of the five step subsets according to `tag`. -/
def PointwiseHierarchy.branch (H : PointwiseHierarchy omega) (tag : TrajectoryStepTag) (i : ℤ) :
    Set α := TrajectoryStepTag.select (H.W i) (H.X i) (H.K i) (H.M i) (H.D i) tag
theorem PointwiseHierarchy.branch_def (H : PointwiseHierarchy omega) (tag : TrajectoryStepTag)
    (i : ℤ) :
    H.branch tag i = TrajectoryStepTag.select (H.W i) (H.X i) (H.K i) (H.M i) (H.D i) tag := rfl

@[simp, grind =] theorem PointwiseHierarchy.branch_stable (H : PointwiseHierarchy omega) (i : ℤ) :
    H.branch .stable i = H.W i := rfl
@[simp, grind =] theorem PointwiseHierarchy.branch_escaped (H : PointwiseHierarchy omega) (i : ℤ) :
    H.branch .escaped i = H.X i := rfl
@[simp, grind =] theorem PointwiseHierarchy.branch_targetCrash (H : PointwiseHierarchy omega)
    (i : ℤ) : H.branch .targetCrash i = H.K i := rfl
@[simp, grind =] theorem PointwiseHierarchy.branch_moonCrash (H : PointwiseHierarchy omega)
    (i : ℤ) : H.branch .moonCrash i = H.M i := rfl
@[simp, grind =] theorem PointwiseHierarchy.branch_acrobatic (H : PointwiseHierarchy omega)
    (i : ℤ) : H.branch .acrobatic i = H.D i := rfl

/-- Pairwise disjointness of the five branches of `H` at every nonzero step `i`. -/
theorem PointwiseHierarchy.pairwiseDisjoint_branch (H : PointwiseHierarchy omega) {i : ℤ}
    (hi : i ≠ 0) : Pairwise (fun a b ↦ Disjoint (H.branch a i) (H.branch b i)) := H.step_disjoint hi

/-- Point-wise ballistic capture set $\mathcal{C}_{-1}^n := \mathcal{W}_n \cap \mathcal{X}_{-1}$. -/
def PointwiseHierarchy.captureSet (H : PointwiseHierarchy omega) (n : ℕ) : Set α :=
  H.W (n : ℤ) ∩ H.X (-1)
theorem PointwiseHierarchy.captureSet_def (H : PointwiseHierarchy omega) (n : ℕ) :
    H.captureSet n = H.W (n : ℤ) ∩ H.X (-1) := rfl
@[simp, grind =] theorem PointwiseHierarchy.mem_captureSet_iff {H : PointwiseHierarchy omega}
    {n : ℕ} {x : α} : x ∈ H.captureSet n ↔ x ∈ H.W (n : ℤ) ∧ x ∈ H.X (-1) := Iff.rfl

/-- Point-wise reference set associated to a `BridgeClass` label in `H`. -/
def PointwiseHierarchy.bridgeSet (H : PointwiseHierarchy omega) : BridgeClass → Set α
  | .stable i => H.W i | .escaped i => H.X i | .targetCrash i => H.K i | .moonCrash i => H.M i
  | .acrobatic i => H.D i | .inconsistent _ => ∅ | .capture n => H.captureSet n | .domain _ => omega

@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_stable (H : PointwiseHierarchy omega)
    (i : ℤ) : H.bridgeSet (.stable i) = H.W i := rfl
@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_escaped (H : PointwiseHierarchy omega)
    (i : ℤ) : H.bridgeSet (.escaped i) = H.X i := rfl
@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_targetCrash (H : PointwiseHierarchy omega)
    (i : ℤ) : H.bridgeSet (.targetCrash i) = H.K i := rfl
@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_moonCrash (H : PointwiseHierarchy omega)
    (i : ℤ) : H.bridgeSet (.moonCrash i) = H.M i := rfl
@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_acrobatic (H : PointwiseHierarchy omega)
    (i : ℤ) : H.bridgeSet (.acrobatic i) = H.D i := rfl
@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_inconsistent (H : PointwiseHierarchy omega)
    (i : ℤ) : H.bridgeSet (.inconsistent i) = ∅ := rfl
@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_capture (H : PointwiseHierarchy omega)
    (n : ℕ) : H.bridgeSet (.capture n) = H.captureSet n := rfl
@[simp, grind =] theorem PointwiseHierarchy.bridgeSet_domain (H : PointwiseHierarchy omega)
    (i : ℤ) : H.bridgeSet (.domain i) = omega := rfl

/-- Indexed branch selector returning one of the five DA step subsets according to `tag`. -/
def DAHierarchy.branch (H : DAHierarchy omega) (tag : DAStepTag) (i : ℤ) : Set α :=
  DAStepTag.select (H.I i) (H.W i) (H.X i) (H.K i) (H.M i) tag
theorem DAHierarchy.branch_def (H : DAHierarchy omega) (tag : DAStepTag) (i : ℤ) :
    H.branch tag i = DAStepTag.select (H.I i) (H.W i) (H.X i) (H.K i) (H.M i) tag := rfl

@[simp, grind =] theorem DAHierarchy.branch_inconsistent (H : DAHierarchy omega) (i : ℤ) :
    H.branch .inconsistent i = H.I i := rfl
@[simp, grind =] theorem DAHierarchy.branch_stable (H : DAHierarchy omega) (i : ℤ) :
    H.branch .stable i = H.W i := rfl
@[simp, grind =] theorem DAHierarchy.branch_escaped (H : DAHierarchy omega) (i : ℤ) :
    H.branch .escaped i = H.X i := rfl
@[simp, grind =] theorem DAHierarchy.branch_targetCrash (H : DAHierarchy omega) (i : ℤ) :
    H.branch .targetCrash i = H.K i := rfl
@[simp, grind =] theorem DAHierarchy.branch_moonCrash (H : DAHierarchy omega) (i : ℤ) :
    H.branch .moonCrash i = H.M i := rfl

/-- Pairwise disjointness of the five DA branches of `H` at every nonzero step `i`. -/
theorem DAHierarchy.pairwiseDisjoint_branch (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0) :
    Pairwise (fun a b ↦ Disjoint (H.branch a i) (H.branch b i)) := H.step_disjoint hi

/-- Consistent domain $\hat{\Omega}_i = \Omega \setminus \bigcup_{j=1}^{|i|}
\hat{\mathcal{I}}_{\mathrm{sgn}(i) j}$ remaining after $|i|$ period steps. -/
def DAHierarchy.consistentDomain (H : DAHierarchy omega) (i : ℤ) : Set α :=
  omega \ ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j)
theorem DAHierarchy.consistentDomain_def (H : DAHierarchy omega) (i : ℤ) :
    H.consistentDomain i = omega \ ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j) := rfl

@[simp, grind =] theorem DAHierarchy.mem_consistentDomain_iff {H : DAHierarchy omega} {i : ℤ}
    {x : α} : x ∈ H.consistentDomain i ↔
      x ∈ omega ∧ ∀ j : ℕ, 1 ≤ j → j ≤ i.natAbs → x ∉ H.I (stepIndex i j) := by
  simp [DAHierarchy.consistentDomain, and_imp]

@[simp, grind =] theorem DAHierarchy.consistentDomain_zero (H : DAHierarchy omega) :
    H.consistentDomain 0 = omega := by simp [DAHierarchy.consistentDomain]

/-- Differential-algebra capture set $\hat{\mathcal{C}}_{-1}^n := \hat{\mathcal{W}}_n \cap
\hat{\mathcal{X}}_{-1}$. -/
def DAHierarchy.captureSet (H : DAHierarchy omega) (n : ℕ) : Set α := H.W (n : ℤ) ∩ H.X (-1)
theorem DAHierarchy.captureSet_def (H : DAHierarchy omega) (n : ℕ) :
    H.captureSet n = H.W (n : ℤ) ∩ H.X (-1) := rfl
@[simp, grind =] theorem DAHierarchy.mem_captureSet_iff {H : DAHierarchy omega} {n : ℕ} {x : α} :
    x ∈ H.captureSet n ↔ x ∈ H.W (n : ℤ) ∧ x ∈ H.X (-1) := Iff.rfl

/-- Differential-algebra set associated to a `BridgeClass` label in `H`. -/
def DAHierarchy.bridgeSet (H : DAHierarchy omega) : BridgeClass → Set α
  | .stable i => H.W i | .escaped i => H.X i | .targetCrash i => H.K i | .moonCrash i => H.M i
  | .acrobatic _ => ∅ | .inconsistent i => H.I i | .capture n => H.captureSet n
  | .domain i => H.consistentDomain i

@[simp, grind =] theorem DAHierarchy.bridgeSet_stable (H : DAHierarchy omega) (i : ℤ) :
    H.bridgeSet (.stable i) = H.W i := rfl
@[simp, grind =] theorem DAHierarchy.bridgeSet_escaped (H : DAHierarchy omega) (i : ℤ) :
    H.bridgeSet (.escaped i) = H.X i := rfl
@[simp, grind =] theorem DAHierarchy.bridgeSet_targetCrash (H : DAHierarchy omega) (i : ℤ) :
    H.bridgeSet (.targetCrash i) = H.K i := rfl
@[simp, grind =] theorem DAHierarchy.bridgeSet_moonCrash (H : DAHierarchy omega) (i : ℤ) :
    H.bridgeSet (.moonCrash i) = H.M i := rfl
@[simp, grind =] theorem DAHierarchy.bridgeSet_acrobatic (H : DAHierarchy omega) (i : ℤ) :
    H.bridgeSet (.acrobatic i) = ∅ := rfl
@[simp, grind =] theorem DAHierarchy.bridgeSet_inconsistent (H : DAHierarchy omega) (i : ℤ) :
    H.bridgeSet (.inconsistent i) = H.I i := rfl
@[simp, grind =] theorem DAHierarchy.bridgeSet_capture (H : DAHierarchy omega) (n : ℕ) :
    H.bridgeSet (.capture n) = H.captureSet n := rfl
@[simp, grind =] theorem DAHierarchy.bridgeSet_domain (H : DAHierarchy omega) (i : ℤ) :
    H.bridgeSet (.domain i) = H.consistentDomain i := rfl

end HierarchyAPI

/-- Sequential per-step extraction predicates driving the DA classification loop. -/
@[ext]
structure AlgoStepClassifier (α : Type*) where
  /-- Sub-domain exceeds maximum split count before completing step `i`. -/
  isInconsistent : ℤ → α → Prop
  /-- Trajectory or sub-domain impacts the central body during step `i`. -/
  isTargetCrash : ℤ → α → Prop
  /-- Trajectory or sub-domain impacts a moon of the central body during step `i`. -/
  isMoonCrash : ℤ → α → Prop
  /-- Trajectory or sub-domain escapes the sphere of influence during step `i`. -/
  isEscaped : ℤ → α → Prop

/-- Target planet physical and satellite geometry environment. -/
@[ext]
structure CelestialTargetEnv (ι : Type*) where
  /-- Gravitational parameter $\mu_t$ of the central target body. -/ muTarget : ℝ
  /-- Mean impact radius $R_t$ of the central target body. -/ rTarget : ℝ
  /-- Sphere-of-influence escape radius $R_{\mathrm{SOI}}$ of the central target body. -/ rSOI : ℝ
  /-- Strictly positive gravitational parameter. -/ muTarget_pos : 0 < muTarget
  /-- Strictly positive target radius. -/ rTarget_pos : 0 < rTarget
  /-- The sphere of influence strictly encloses the target body. -/ rTarget_lt_rSOI : rTarget < rSOI
  /-- Finite index set of moons orbiting the target body. -/ moons : Finset ι
  /-- Target-centered ephemeris position `moonPos m t` of moon `m` at epoch `t`. -/
  moonPos : ι → ℝ → Space3D
  /-- Mean physical impact radius of each moon `m`. -/ moonRadius : ι → ℝ
  /-- Strictly positive impact radius for every moon in `moons`. -/
  moonRadius_pos : ∀ m ∈ moons, 0 < moonRadius m

/-- Concrete Mars target environment with moons Phobos (`false`) and Deimos (`true`). -/
noncomputable def marsTargetEnv : CelestialTargetEnv Bool where
  muTarget := marsGravParamKm3S2
  rTarget := marsRadiusKm
  rSOI := 577204
  muTarget_pos := marsGravParamKm3S2_pos
  rTarget_pos := marsRadiusKm_pos
  rTarget_lt_rSOI := by rw [marsRadiusKm_def]; norm_num
  moons := {false, true}
  moonPos m t :=
    if m then
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![23463 * Real.cos (576 / 10000000 * t), 23463 * Real.sin (576 / 10000000 * t), 0]
    else
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![9376 * Real.cos (2138 / 10000000 * t), 9376 * Real.sin (2138 / 10000000 * t), 0]
  moonRadius m := if m then 62 / 10 else 11267 / 1000
  moonRadius_pos m _ := by cases m <;> norm_num

@[simp, grind =] theorem marsTargetEnv_muTarget : marsTargetEnv.muTarget = marsGravParamKm3S2 := rfl
@[simp, grind =] theorem marsTargetEnv_rTarget : marsTargetEnv.rTarget = marsRadiusKm := rfl
@[simp, grind =] theorem marsTargetEnv_rSOI : marsTargetEnv.rSOI = 577204 := rfl
@[simp, grind =] theorem marsTargetEnv_moons : marsTargetEnv.moons = {false, true} := rfl

/-- Concrete periapsis-crown classifier on `(rp, ω)` modeling Mars capture/escape thresholds. -/
noncomputable def marsCrownStepClassifier : AlgoStepClassifier (ℝ × ℝ) where
  isInconsistent i p := p.1 < marsRadiusKm + 200 ∧ i.natAbs = 1
  isTargetCrash _ p := p.1 ≤ marsRadiusKm
  isMoonCrash i p := |p.1 - 9376| ≤ 12 ∧ i.natAbs = 1
  isEscaped i p := i = -1 ∧ 12000 < p.1

/-- Concrete inhabited `PointwiseHierarchy` on `marsPeriapsisCrown`. -/
noncomputable def marsModelPointwiseHierarchy : PointwiseHierarchy marsPeriapsisCrown where
  W i := if i < 0 then {p ∈ marsPeriapsisCrown | p.1 ≤ 12000} else marsPeriapsisCrown
  X i := if i = -1 then {p ∈ marsPeriapsisCrown | 12000 < p.1} else ∅
  K _ := ∅
  M _ := ∅
  D _ := ∅
  W_zero := by simp
  step_union {i} hi := by
    ext p; rcases hi.lt_or_gt with h | h
    · by_cases h1 : i = -1
      · subst h1
        have hprev : prevStep (-1) = 0 := by rw [prevStep_of_neg (by omega)]; ring
        rw [hprev]
        simp only [(by omega : (-1 : ℤ) < 0), ↓reduceIte, Set.union_empty, Set.mem_union,
          Set.mem_ofPred_eq]
        exact ⟨fun hp ↦ hp.elim And.left And.left,
          fun hp ↦ if hle : p.1 ≤ 12000 then Or.inl ⟨hp, hle⟩ else Or.inr ⟨hp, by linarith⟩⟩
      · have hprev : prevStep i < 0 := by rw [prevStep_of_neg h]; omega
        simp [h, h1, hprev]
    · have hprev : ¬ prevStep i < 0 := by rw [prevStep_of_pos h]; omega
      simp [show ¬ i < 0 by omega, show i ≠ -1 by omega, hprev]
  step_disjoint {i} _ a b hab := by
    cases a <;> cases b <;> try exact absurd rfl hab
    all_goals
      simp only [TrajectoryStepTag.select, Set.disjoint_left]; intro p hp1 hp2
      try exact False.elim hp1
      try exact False.elim hp2
    · by_cases h1 : i = -1
      · subst h1
        simp only [(by omega : (-1 : ℤ) < 0), ↓reduceIte, Set.mem_ofPred_eq] at hp1 hp2
        linarith [hp1.2, hp2.2]
      · simp [h1] at hp2
    · by_cases h1 : i = -1
      · subst h1
        simp only [(by omega : (-1 : ℤ) < 0), ↓reduceIte, Set.mem_ofPred_eq] at hp1 hp2
        linarith [hp1.2, hp2.2]
      · simp [h1] at hp1

/-- Concrete inhabited `DAHierarchy` on `marsPeriapsisCrown` with nonempty 6-period capture set. -/
noncomputable def marsModelDAHierarchy : DAHierarchy marsPeriapsisCrown where
  I := marsModelPointwiseHierarchy.D
  W := marsModelPointwiseHierarchy.W
  X := marsModelPointwiseHierarchy.X
  K := marsModelPointwiseHierarchy.K
  M := marsModelPointwiseHierarchy.M
  W_zero := marsModelPointwiseHierarchy.W_zero
  step_union {i} hi := by
    ext p
    simpa [Set.mem_union, or_assoc, or_left_comm, or_comm] using
      Set.ext_iff.mp (marsModelPointwiseHierarchy.step_union hi) p
  step_disjoint {i} hi a b hab := by
    let toPW : DAStepTag → TrajectoryStepTag
      | .inconsistent => .acrobatic | .stable => .stable | .escaped => .escaped
      | .targetCrash => .targetCrash | .moonCrash => .moonCrash
    have hinj : toPW a ≠ toPW b := by cases a <;> cases b <;> simp [toPW] at hab ⊢
    have hdisj := marsModelPointwiseHierarchy.step_disjoint hi hinj
    cases a <;> cases b <;> simpa [DAStepTag.select, TrajectoryStepTag.select, toPW] using hdisj

/-- Nonemptiness of the 6-period ballistic capture set on `marsPeriapsisCrown`. -/
theorem marsModelDAHierarchy_captureSet_nonempty :
    (marsModelDAHierarchy.captureSet 6).Nonempty ∧
      marsCrownStepClassifier.isEscaped (-1) (15000, 0) ∧
      (ADSTree.leaf marsSearchBox true 0 : ADSTree 2) ≠
        ADSTree.leaf marsSearchBox false marsLowResConfig.maxSplits := by
  have hmem : ((15000 : ℝ), (0 : ℝ)) ∈ marsPeriapsisCrown := by
    rw [marsPeriapsisCrown_def, mem_periapsisSearchSpace_iff, marsRadiusKm_def]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  refine ⟨⟨(15000, 0), ?_⟩, by simp only [marsCrownStepClassifier, true_and]; norm_num, by simp⟩
  rw [DAHierarchy.mem_captureSet_iff]
  refine ⟨?_, ?_⟩
  · change (15000, 0) ∈ marsModelPointwiseHierarchy.W 6
    simpa [marsModelPointwiseHierarchy] using hmem
  · change (15000, 0) ∈ marsModelPointwiseHierarchy.X (-1)
    simp only [marsModelPointwiseHierarchy, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨hmem, by norm_num⟩

end Dynamics.BallisticCapture
