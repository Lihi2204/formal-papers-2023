module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Calin Iulian Martin, "Liouville-type results for time-dependent stratified water flows over
variable bottom in the \beta-plane approximation", arXiv:2310.06937 (Physics of Fluids, 2023,
DOI 10.1063/5.0156126), https://arxiv.org/abs/2310.06937. Original paper copyright (c) 2023
Calin Iulian Martin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2310_06937.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylindrical-to-$\beta$-Plane Approximation Derivation (Section 4, Appendix)

This module formalizes the mathematical content of Section 4 (Appendix) of arXiv:2310.06937:
the cylindrical-coordinate rotating-frame Euler and mass-conservation equations (Eqs. (4.1)–(4.2))
for differentiable velocity/pressure fields `(u, v, w, P)` in `(x, θ, z, t)`, their pullback under
the equatorial coordinate map `y = R θ`, exact finite-radius difference identities, Taylor
remainder bounds, and asymptotic limits as `R → ∞` (`θ = y / R → 0`, `z / R → 0`) recovering the
$\beta$-plane Euler equations (Eq. (2.1)) and incompressibility (Eq. (2.2)), together with a
compiled counterexample for the typographical factor `1 / (R + z)` on `w v_z` in the source
$\theta$-momentum display.

## Main declarations

* `Papers.arxiv_2310_06937.cylPullback`: pullback of Cartesian fields `(x, y, z, t)` to
  cylindrical coordinates `(x, θ, z, t)` via `y = R θ`, with exact partial-derivative chain rules.
* `Papers.arxiv_2310_06937.cylMomentumX`, `Papers.arxiv_2310_06937.cylMomentumTheta`,
  `Papers.arxiv_2310_06937.cylMomentumZ`, `Papers.arxiv_2310_06937.cylMass`: cylindrical
  rotating-frame momentum and mass-conservation residuals on differentiable fields
  `u, v, w, P : Vec3 → ℝ → ℝ`.
* `Papers.arxiv_2310_06937.cylMomentumThetaSource`: literal source `.tex` $\theta$-momentum
  expression (with `w v_z / (R + z)` in place of `w v_z + v w / (R + z)`).
* `Papers.arxiv_2310_06937.cylMass_expand`, `Papers.arxiv_2310_06937.cylMass_pullback_sub_div3`,
  `Papers.arxiv_2310_06937.tendsto_cylMass_pullback`: expansion and `R → ∞` limit recovering
  `div3`.
* `Papers.arxiv_2310_06937.cylMomentumX_pullback_sub_betaPlane`,
  `Papers.arxiv_2310_06937.abs_cylMomentumX_pullback_sub_betaPlane_le`,
  `Papers.arxiv_2310_06937.tendsto_cylMomentumX_pullback`: exact remainder identity, Taylor bound,
  and `R → ∞` limit recovering `betaPlaneResidualX`.
* `Papers.arxiv_2310_06937.cylMomentumTheta_pullback_sub_betaPlane`,
  `Papers.arxiv_2310_06937.tendsto_cylMomentumTheta_pullback`: exact remainder identity and
  `R → ∞` limit recovering `betaPlaneResidualY`.
* `Papers.arxiv_2310_06937.cylMomentumZ_pullback_sub_betaPlane`,
  `Papers.arxiv_2310_06937.tendsto_cylMomentumZ_pullback_rel`,
  `Papers.arxiv_2310_06937.tendsto_cylMomentumZ_pullback_at_zero`: exact remainder identity
  (exhibiting the thin-shell `-z ω² cos² θ` term) and `R → ∞` limits relative to `R` and at
  `z = 0`.
* `Papers.arxiv_2310_06937.erratum_cyl_theta_momentum_counterexample`: compiled counterexample
  showing `cylMomentumThetaSource` fails to recover `w v_z` as `R → ∞`.
* `Papers.arxiv_2310_06937.abs_one_sub_cos_le`, `Papers.arxiv_2310_06937.abs_sin_sub_id_le`,
  `Papers.arxiv_2310_06937.beta_mul_eq_two_omega_theta`,
  `Papers.arxiv_2310_06937.abs_cyl_coriolis_x_sub_betaPlane_le`,
  `Papers.arxiv_2310_06937.hasDerivAt_cyl_y_forcing_zero`,
  `Papers.arxiv_2310_06937.cyl_z_forcing_at_zero`, `Papers.arxiv_2310_06937.cyl_metric_factor`:
  supporting trigonometric bounds and equatorial forcing expansions.

## Source correspondence

* `Liouville_interface_betaplane_archiv_version.tex`, Section 4 (Appendix):
  * Eq. (4.1): `cylMomentumX`, `cylMomentumTheta`, `cylMomentumZ`,
    `cylMomentumThetaSource`.
  * Cylindrical mass conservation (Eq. (4.2)): `cylMass`, `cylMass_expand`,
    `cylMass_pullback_sub_div3`, `tendsto_cylMass_pullback`.
  * Equatorial small-angle / thin-shell limit (`sin θ ≈ θ`, `z / R ≈ 0`, `y = R θ`):
    `cylPullback`, `cylMomentumX_pullback_sub_betaPlane`, `tendsto_cylMomentumX_pullback`,
    `cylMomentumTheta_pullback_sub_betaPlane`, `tendsto_cylMomentumTheta_pullback`,
    `cylMomentumZ_pullback_sub_betaPlane`, `tendsto_cylMomentumZ_pullback_rel`,
    `tendsto_cylMomentumZ_pullback_at_zero`, `abs_cyl_coriolis_x_sub_betaPlane_le`.

See `README.md#formalization-notes` for the $\theta$-momentum equation discrepancy in Eq. (4.1)
(where `w v_z / (R + z)` is written in place of `w v_z + v w / (R + z)`, demonstrated by
`Papers.arxiv_2310_06937.erratum_cyl_theta_momentum_counterexample` and repaired in
`Papers.arxiv_2310_06937.cylMomentumTheta` and
`Papers.arxiv_2310_06937.tendsto_cylMomentumTheta_pullback`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace Papers.«arxiv_2310_06937»

/-! ### Section 1: Elementary trigonometric Taylor bounds -/

section TrigBounds

/-- Quantitative quadratic bound `|1 - cos θ| ≤ θ² / 2` for all `θ : ℝ`. -/
theorem abs_one_sub_cos_le (θ : ℝ) : |1 - Real.cos θ| ≤ θ ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

/-- Quantitative cubic bound `|sin θ - θ| ≤ |θ|³ / 6` for all `θ : ℝ`. -/
theorem abs_sin_sub_id_le (θ : ℝ) : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
  rw [abs_sub_comm]
  exact Real.abs_sub_sin_le θ

/-- Quantitative cubic bound `|sin θ cos θ - θ| ≤ 2 |θ|³ / 3` for all `θ : ℝ`. -/
theorem abs_sin_mul_cos_sub_id_le (θ : ℝ) :
    |Real.sin θ * Real.cos θ - θ| ≤ 2 * |θ| ^ 3 / 3 := by
  have hsin2 : Real.sin θ * Real.cos θ - θ = (1 / 2) * (Real.sin (2 * θ) - 2 * θ) := by
    have h := Real.sin_two_mul θ
    linarith
  rw [hsin2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb := abs_sin_sub_id_le (2 * θ)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith

end TrigBounds

/-! ### Section 2: Cylindrical coordinate pullback and PDE residuals (`\label{cyl}`) -/

section CylindricalEquations

/-- Pullback of a Cartesian field `(x, y, z, t) ↦ f(x, y, z, t)` to cylindrical coordinates
`(x, θ, z, t)` via the equatorial coordinate relation `y = R θ`. -/
def cylPullback (R : ℝ) (f : Vec3 → ℝ → ℝ) : Vec3 → ℝ → ℝ :=
  fun q t ↦ f (mkVec3 (q 0) (R * q 1) (q 2)) t

theorem cylPullback_def (R : ℝ) (f : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) :
    cylPullback R f q t = f (mkVec3 (q 0) (R * q 1) (q 2)) t := rfl

private noncomputable def cylChart (R : ℝ) : Vec3 →L[ℝ] Vec3 :=
  { toFun := fun q ↦ mkVec3 (q 0) (R * q 1) (q 2)
    map_add' := fun p q ↦ by apply vec3_ext <;> simp [mul_add]
    map_smul' := fun a p ↦ by
      apply vec3_ext
      · simp
      · simp only [mkVec3_apply_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      · simp
    cont := continuous_mkVec3
      (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
      (continuous_const.mul (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous)
      (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous }

private theorem cylChart_eBasis_zero (R : ℝ) : cylChart R (eBasis 0) = eBasis 0 := by
  apply vec3_ext <;> simp [cylChart]

private theorem cylChart_eBasis_one (R : ℝ) : cylChart R (eBasis 1) = R • eBasis 1 := by
  apply vec3_ext <;> simp [cylChart]

private theorem cylChart_eBasis_two (R : ℝ) : cylChart R (eBasis 2) = eBasis 2 := by
  apply vec3_ext <;> simp [cylChart]

theorem tderiv_cylPullback (R : ℝ) (f : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) :
    tderiv (cylPullback R f) q t = tderiv f (mkVec3 (q 0) (R * q 1) (q 2)) t := rfl

private theorem pderiv_cylPullback_apply {R : ℝ} {f : Vec3 → ℝ → ℝ} {q : Vec3} {t : ℝ}
    (i : Fin 3) (hf : DifferentiableAt ℝ (fun r ↦ f r t) (mkVec3 (q 0) (R * q 1) (q 2))) :
    pderiv i (fun r ↦ cylPullback R f r t) q =
      fderiv ℝ (fun s ↦ f s t) (cylChart R q) (cylChart R (eBasis i)) := by
  rw [pderiv_def]
  have hf' : HasFDerivAt (fun s ↦ f s t) (fderiv ℝ (fun s ↦ f s t) (cylChart R q))
      (cylChart R q) := hf.hasFDerivAt
  have hcomp : HasFDerivAt ((fun s ↦ f s t) ∘ cylChart R)
      ((fderiv ℝ (fun s ↦ f s t) (cylChart R q)).comp (cylChart R)) q :=
    hf'.comp q (cylChart R).hasFDerivAt
  rw [show (fun r ↦ cylPullback R f r t) = ((fun s ↦ f s t) ∘ cylChart R) from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]

theorem pderivX_cylPullback {R : ℝ} {f : Vec3 → ℝ → ℝ} {q : Vec3} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r t) (mkVec3 (q 0) (R * q 1) (q 2))) :
    pderivX (fun r ↦ cylPullback R f r t) q =
      pderivX (fun r ↦ f r t) (mkVec3 (q 0) (R * q 1) (q 2)) := by
  rw [pderivX_def, pderiv_cylPullback_apply 0 hf, cylChart_eBasis_zero, pderivX_def, pderiv_def]
  rfl

theorem pderivY_cylPullback {R : ℝ} {f : Vec3 → ℝ → ℝ} {q : Vec3} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r t) (mkVec3 (q 0) (R * q 1) (q 2))) :
    pderivY (fun r ↦ cylPullback R f r t) q =
      R * pderivY (fun r ↦ f r t) (mkVec3 (q 0) (R * q 1) (q 2)) := by
  rw [pderivY_def, pderiv_cylPullback_apply 1 hf, cylChart_eBasis_one, map_smul, smul_eq_mul,
    pderivY_def, pderiv_def]
  rfl

theorem pderivZ_cylPullback {R : ℝ} {f : Vec3 → ℝ → ℝ} {q : Vec3} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r t) (mkVec3 (q 0) (R * q 1) (q 2))) :
    pderivZ (fun r ↦ cylPullback R f r t) q =
      pderivZ (fun r ↦ f r t) (mkVec3 (q 0) (R * q 1) (q 2)) := by
  rw [pderivZ_def, pderiv_cylPullback_apply 2 hf, cylChart_eBasis_two, pderivZ_def, pderiv_def]
  rfl

/-- First momentum equation residual in cylindrical coordinates `q = (x, θ, z)` (Eq. `\label{cyl}`):
`u_t + u u_x + v u_θ / (R + z) + w u_z + 2 ω (w cos θ - v sin θ) + p_x / ρ`. -/
def cylMomentumX (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) : ℝ :=
  tderiv u q t + u q t * pderivX (fun r ↦ u r t) q +
    v q t * pderivY (fun r ↦ u r t) q / (c.radius + q 2) +
    w q t * pderivZ (fun r ↦ u r t) q +
    2 * c.omega * (w q t * Real.cos (q 1) - v q t * Real.sin (q 1)) +
    pderivX (fun r ↦ P r t) q / ρ

theorem cylMomentumX_def (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) :
    cylMomentumX c ρ u v w P q t =
      tderiv u q t + u q t * pderivX (fun r ↦ u r t) q +
        v q t * pderivY (fun r ↦ u r t) q / (c.radius + q 2) +
        w q t * pderivZ (fun r ↦ u r t) q +
        2 * c.omega * (w q t * Real.cos (q 1) - v q t * Real.sin (q 1)) +
        pderivX (fun r ↦ P r t) q / ρ := rfl

/-- Literal source $\theta$-momentum expression from Eq. `\label{cyl}`, which writes
`w v_z / (R + z)` in place of `w v_z + v w / (R + z)` (see `README.md#formalization-notes`). -/
def cylMomentumThetaSource (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (q : Vec3) (t : ℝ) : ℝ :=
  tderiv v q t + u q t * pderivX (fun r ↦ v r t) q +
    v q t * pderivY (fun r ↦ v r t) q / (c.radius + q 2) +
    w q t * pderivZ (fun r ↦ v r t) q / (c.radius + q 2) +
    2 * c.omega * u q t * Real.sin (q 1) +
    (c.radius + q 2) * c.omega ^ 2 * Real.sin (q 1) * Real.cos (q 1) +
    pderivY (fun r ↦ P r t) q / (ρ * (c.radius + q 2))

theorem cylMomentumThetaSource_def (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (q : Vec3) (t : ℝ) :
    cylMomentumThetaSource c ρ u v w P q t =
      tderiv v q t + u q t * pderivX (fun r ↦ v r t) q +
        v q t * pderivY (fun r ↦ v r t) q / (c.radius + q 2) +
        w q t * pderivZ (fun r ↦ v r t) q / (c.radius + q 2) +
        2 * c.omega * u q t * Real.sin (q 1) +
        (c.radius + q 2) * c.omega ^ 2 * Real.sin (q 1) * Real.cos (q 1) +
        pderivY (fun r ↦ P r t) q / (ρ * (c.radius + q 2)) := rfl

/-- Corrected second momentum equation residual in cylindrical coordinates `q = (x, θ, z)`:
`v_t + u v_x + v v_θ / (R + z) + w v_z + v w / (R + z) + 2 ω u sin θ +
  (R + z) ω² sin θ cos θ + p_θ / (ρ (R + z))`. -/
def cylMomentumTheta (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) : ℝ :=
  tderiv v q t + u q t * pderivX (fun r ↦ v r t) q +
    v q t * pderivY (fun r ↦ v r t) q / (c.radius + q 2) +
    w q t * pderivZ (fun r ↦ v r t) q +
    v q t * w q t / (c.radius + q 2) +
    2 * c.omega * u q t * Real.sin (q 1) +
    (c.radius + q 2) * c.omega ^ 2 * Real.sin (q 1) * Real.cos (q 1) +
    pderivY (fun r ↦ P r t) q / (ρ * (c.radius + q 2))

theorem cylMomentumTheta_def (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (q : Vec3) (t : ℝ) :
    cylMomentumTheta c ρ u v w P q t =
      tderiv v q t + u q t * pderivX (fun r ↦ v r t) q +
        v q t * pderivY (fun r ↦ v r t) q / (c.radius + q 2) +
        w q t * pderivZ (fun r ↦ v r t) q +
        v q t * w q t / (c.radius + q 2) +
        2 * c.omega * u q t * Real.sin (q 1) +
        (c.radius + q 2) * c.omega ^ 2 * Real.sin (q 1) * Real.cos (q 1) +
        pderivY (fun r ↦ P r t) q / (ρ * (c.radius + q 2)) := rfl

/-- Third momentum equation residual in cylindrical coordinates `q = (x, θ, z)` (Eq. `\label{cyl}`):
`w_t + u w_x + v w_θ / (R + z) + w w_z - v² / (R + z) - 2 ω u cos θ -
  (R + z) ω² cos² θ + p_z / ρ + g`. -/
def cylMomentumZ (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) : ℝ :=
  tderiv w q t + u q t * pderivX (fun r ↦ w r t) q +
    v q t * pderivY (fun r ↦ w r t) q / (c.radius + q 2) +
    w q t * pderivZ (fun r ↦ w r t) q -
    v q t ^ 2 / (c.radius + q 2) -
    2 * c.omega * u q t * Real.cos (q 1) -
    (c.radius + q 2) * c.omega ^ 2 * (Real.cos (q 1)) ^ 2 +
    pderivZ (fun r ↦ P r t) q / ρ + c.gravity

theorem cylMomentumZ_def (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) :
    cylMomentumZ c ρ u v w P q t =
      tderiv w q t + u q t * pderivX (fun r ↦ w r t) q +
        v q t * pderivY (fun r ↦ w r t) q / (c.radius + q 2) +
        w q t * pderivZ (fun r ↦ w r t) q -
        v q t ^ 2 / (c.radius + q 2) -
        2 * c.omega * u q t * Real.cos (q 1) -
        (c.radius + q 2) * c.omega ^ 2 * (Real.cos (q 1)) ^ 2 +
        pderivZ (fun r ↦ P r t) q / ρ + c.gravity := rfl

/-- Cylindrical mass conservation residual on fields `(u, v, w)` at `q = (x, θ, z)`:
`u_x + v_θ / (R + z) + ((R + z) w)_z / (R + z)`. -/
def cylMass (R : ℝ) (u v w : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) : ℝ :=
  pderivX (fun r ↦ u r t) q + pderivY (fun r ↦ v r t) q / (R + q 2) +
    pderivZ (fun r ↦ (R + r 2) * w r t) q / (R + q 2)

theorem cylMass_def (R : ℝ) (u v w : Vec3 → ℝ → ℝ) (q : Vec3) (t : ℝ) :
    cylMass R u v w q t =
      pderivX (fun r ↦ u r t) q + pderivY (fun r ↦ v r t) q / (R + q 2) +
        pderivZ (fun r ↦ (R + r 2) * w r t) q / (R + q 2) := rfl

/-- Exact expansion of the cylindrical mass conservation equation when `R + z ≠ 0`:
`u_x + v_θ / (R + z) + ((R + z) w)_z / (R + z) = u_x + v_θ / (R + z) + w_z + w / (R + z)`. -/
theorem cylMass_expand {R : ℝ} {u v w : Vec3 → ℝ → ℝ} {q : Vec3} {t : ℝ}
    (hRz : R + q 2 ≠ 0) (hw : DifferentiableAt ℝ (fun r ↦ w r t) q) :
    cylMass R u v w q t =
      pderivX (fun r ↦ u r t) q + pderivY (fun r ↦ v r t) q / (R + q 2) +
        pderivZ (fun r ↦ w r t) q + w q t / (R + q 2) := by
  rw [cylMass_def]
  have hz2 : DifferentiableAt ℝ (fun r : Vec3 ↦ r 2) q :=
    (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt
  have hz : DifferentiableAt ℝ (fun r : Vec3 ↦ R + r 2) q :=
    (differentiableAt_const R).add hz2
  have hpz : pderiv 2 (fun r : Vec3 ↦ R + r 2) q = 1 := by
    rw [pderiv_add 2 (differentiableAt_const R) hz2, pderiv_const, zero_add, pderiv_coord 2 2 q]
    simp
  rw [pderivZ_def, pderiv_mul 2 hz hw, hpz, one_mul, ← pderivZ_def]
  field_simp [hRz]
  ring

end CylindricalEquations

/-! ### Section 3: Equatorial $\beta$-plane expansion and `R → ∞` limits -/

section BetaPlaneLimit

/-- Exact relation between the $\beta$-plane Coriolis term `β y` and `2 ω θ` under `y = R θ`. -/
theorem beta_mul_eq_two_omega_theta (c : Params) (θ : ℝ) :
    c.beta * (c.radius * θ) = 2 * c.omega * θ := by
  have hR : c.radius ≠ 0 := c.hRadius.ne'
  rw [Params.beta_def]
  field_simp [hR]

/-- Quantitative small-angle error bound for the horizontal (`x`) Coriolis term under `y = R θ`:
`|(2 ω (w cos θ - v sin θ)) - (2 ω w - β y v)| ≤ 2 ω (|w| θ² / 2 + |v| |θ|³ / 6)`. -/
theorem abs_cyl_coriolis_x_sub_betaPlane_le (c : Params) (θ v w : ℝ) :
    |2 * c.omega * (w * Real.cos θ - v * Real.sin θ) -
      (2 * c.omega * w - c.beta * (c.radius * θ) * v)| ≤
    2 * c.omega * (|w| * (θ ^ 2 / 2) + |v| * (|θ| ^ 3 / 6)) := by
  rw [beta_mul_eq_two_omega_theta]
  have hid : 2 * c.omega * (w * Real.cos θ - v * Real.sin θ) -
      (2 * c.omega * w - 2 * c.omega * θ * v) =
      2 * c.omega * (-(w * (1 - Real.cos θ)) - v * (Real.sin θ - θ)) := by ring
  rw [hid, abs_mul, abs_of_pos (mul_pos two_pos c.hOmega)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos two_pos c.hOmega).le
  have h1 := abs_sub (-(w * (1 - Real.cos θ))) (v * (Real.sin θ - θ))
  rw [abs_neg, abs_mul, abs_mul] at h1
  have hcos := mul_le_mul_of_nonneg_left (abs_one_sub_cos_le θ) (abs_nonneg w)
  have hsin := mul_le_mul_of_nonneg_left (abs_sin_sub_id_le θ) (abs_nonneg v)
  linarith

/-- First-order derivative match at the Equator `θ = 0` for the meridional Coriolis and
centripetal terms: with `y = R θ` and `z = 0`,
`d/dθ [2 ω u sin θ + R ω² sin θ cos θ]|_{θ=0} = R (β u + ω²)`. -/
theorem hasDerivAt_cyl_y_forcing_zero (c : Params) (u : ℝ) :
    HasDerivAt (fun θ ↦ 2 * c.omega * u * Real.sin θ +
        c.radius * c.omega ^ 2 * Real.sin θ * Real.cos θ)
      (c.radius * (c.beta * u + c.omega ^ 2)) 0 := by
  have h1 : HasDerivAt (fun θ ↦ 2 * c.omega * u * Real.sin θ)
      (2 * c.omega * u * Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).const_mul (2 * c.omega * u)
  have h2 : HasDerivAt (fun θ ↦ c.radius * c.omega ^ 2 * (Real.sin θ * Real.cos θ))
      (c.radius * c.omega ^ 2 * (Real.cos 0 * Real.cos 0 + Real.sin 0 * (-Real.sin 0))) 0 :=
    ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul (c.radius * c.omega ^ 2)
  have h3 := h1.fun_add h2
  have hR : c.radius ≠ 0 := c.hRadius.ne'
  have hEq : 2 * c.omega * u * Real.cos 0 +
      c.radius * c.omega ^ 2 * (Real.cos 0 * Real.cos 0 + Real.sin 0 * -Real.sin 0) =
      c.radius * (c.beta * u + c.omega ^ 2) := by
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, neg_zero, add_zero]
    rw [Params.beta_def]
    field_simp [hR]
  rw [hEq] at h3
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by ring)

/-- Value and zero first derivative at the Equator `θ = 0` for the vertical Coriolis and
centripetal terms `-2 ω u cos θ - R ω² cos² θ`, matching `-2 ω u - ω² R` up to `O(θ²)`. -/
theorem cyl_z_forcing_at_zero (c : Params) (u : ℝ) :
    (-2 * c.omega * u * Real.cos 0 - c.radius * c.omega ^ 2 * (Real.cos 0) ^ 2 =
      -2 * c.omega * u - c.omega ^ 2 * c.radius) ∧
    HasDerivAt (fun θ ↦ -2 * c.omega * u * Real.cos θ -
        c.radius * c.omega ^ 2 * (Real.cos θ) ^ 2) 0 0 := by
  constructor
  · simp only [Real.cos_zero, mul_one, one_pow]
    ring
  · have h1 : HasDerivAt (fun θ ↦ -2 * c.omega * u * Real.cos θ)
        (-2 * c.omega * u * (-Real.sin 0)) 0 :=
      (Real.hasDerivAt_cos 0).const_mul (-2 * c.omega * u)
    have h2 : HasDerivAt (fun θ ↦ c.radius * c.omega ^ 2 * (Real.cos θ) ^ 2)
        (c.radius * c.omega ^ 2 * (2 * (Real.cos 0) ^ (2 - 1) * (-Real.sin 0))) 0 :=
      ((Real.hasDerivAt_cos 0).pow 2).const_mul (c.radius * c.omega ^ 2)
    have h3 := h1.fun_sub h2
    have h0 : -2 * c.omega * u * -Real.sin 0 -
        c.radius * c.omega ^ 2 * (2 * Real.cos 0 ^ (2 - 1) * -Real.sin 0) = 0 := by
      simp only [Real.sin_zero, neg_zero, mul_zero, sub_zero]
    rw [h0] at h3
    exact h3

/-- Exact metric-factor identity `1 / (R + z) = (1 / R) * (1 / (1 + z / R))` showing how the
thin-shell approximation `z / R ≈ 0` replaces `(1 / (R + z)) ∂_θ` by `∂_y` where `y = R θ`. -/
theorem cyl_metric_factor {R z : ℝ} (hR : R ≠ 0) (hRz : R + z ≠ 0) :
    1 / (R + z) = (1 / R) * (1 / (1 + z / R)) := by
  have h1 : 1 + z / R ≠ 0 := by
    intro h
    apply hRz
    have := mul_eq_zero_of_right R h
    field_simp [hR] at this
    linarith
  field_simp [hR, hRz, h1]

private theorem mkVec3_cyl_eq {R : ℝ} (hR : R ≠ 0) (p : Vec3) :
    mkVec3 (mkVec3 (p 0) (p 1 / R) (p 2) 0)
      (R * mkVec3 (p 0) (p 1 / R) (p 2) 1)
      (mkVec3 (p 0) (p 1 / R) (p 2) 2) = p := by
  apply vec3_ext
  · simp
  · simp only [mkVec3_apply_one]
    exact mul_div_cancel₀ (p 1) hR
  · simp

/-- Exact finite-radius difference between cylindrical mass conservation `cylMass` (pulled back
via `y = R θ`) and Cartesian `div3` (Eq. `\label{mass_cons}`), retaining `R + z`. -/
theorem cylMass_pullback_sub_div3 {R : ℝ} (hR : R ≠ 0) {u v w : Vec3 → ℝ → ℝ}
    {p : Vec3} {t : ℝ} (hRz : R + p 2 ≠ 0)
    (hu : DifferentiableAt ℝ (fun r ↦ u r t) p)
    (hv : DifferentiableAt ℝ (fun r ↦ v r t) p)
    (hw : DifferentiableAt ℝ (fun r ↦ w r t) p) :
    let q := mkVec3 (p 0) (p 1 / R) (p 2)
    cylMass R (cylPullback R u) (cylPullback R v) (cylPullback R w) q t -
      div3 (fun r ↦ u r t) (fun r ↦ v r t) (fun r ↦ w r t) p =
      -(p 2 / (R + p 2)) * pderivY (fun r ↦ v r t) p + w p t / (R + p 2) := by
  intro q
  have hmk : mkVec3 (q 0) (R * q 1) (q 2) = p := mkVec3_cyl_eq hR p
  have hwq : DifferentiableAt ℝ (fun r ↦ cylPullback R w r t) q := by
    have hw' : DifferentiableAt ℝ (fun r ↦ w r t) (cylChart R q) := by
      simpa only [cylChart, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, hmk] using hw
    exact hw'.comp q (cylChart R).differentiableAt
  have hq2 : q 2 = p 2 := rfl
  rw [cylMass_expand (by simpa only [hq2] using hRz) hwq]
  have hu' := pderivX_cylPullback (R := R) (q := q) (by simpa only [hmk] using hu)
  have hv' := pderivY_cylPullback (R := R) (q := q) (by simpa only [hmk] using hv)
  have hw' := pderivZ_cylPullback (R := R) (q := q) (by simpa only [hmk] using hw)
  rw [hu', hv', hw', cylPullback_def, hmk, div3_def, hq2]
  field_simp [hRz]
  ring

/-- Helper: `c / (R + z) → 0` as `R → ∞`. -/
private theorem tendsto_const_div_add_atTop (c z : ℝ) :
    Tendsto (fun R : ℝ ↦ c / (R + z)) atTop (𝓝 0) := by
  have hadd : Tendsto (fun R : ℝ ↦ R + z) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hadd

/-- Thin-shell limit recovering Eq. `\label{mass_cons}` (`div3`) from cylindrical mass
conservation (`cylMass`) under `y = R θ` as `R → ∞`. -/
theorem tendsto_cylMass_pullback {u v w : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun r ↦ u r t) p)
    (hv : DifferentiableAt ℝ (fun r ↦ v r t) p)
    (hw : DifferentiableAt ℝ (fun r ↦ w r t) p) :
    Tendsto (fun R : ℝ ↦
      cylMass R (cylPullback R u) (cylPullback R v) (cylPullback R w)
        (mkVec3 (p 0) (p 1 / R) (p 2)) t)
      atTop (𝓝 (div3 (fun r ↦ u r t) (fun r ↦ v r t) (fun r ↦ w r t) p)) := by
  have hlim0 : Tendsto (fun R : ℝ ↦
      -(p 2 / (R + p 2)) * pderivY (fun r ↦ v r t) p + w p t / (R + p 2))
      atTop (𝓝 (-(0 : ℝ) * pderivY (fun r ↦ v r t) p + 0)) :=
    ((tendsto_const_div_add_atTop (p 2) (p 2)).neg.mul tendsto_const_nhds).add
      (tendsto_const_div_add_atTop (w p t) (p 2))
  rw [neg_zero, zero_mul, zero_add] at hlim0
  have hev : (fun R : ℝ ↦
      cylMass R (cylPullback R u) (cylPullback R v) (cylPullback R w)
        (mkVec3 (p 0) (p 1 / R) (p 2)) t -
      div3 (fun r ↦ u r t) (fun r ↦ v r t) (fun r ↦ w r t) p) =ᶠ[atTop]
      (fun R : ℝ ↦ -(p 2 / (R + p 2)) * pderivY (fun r ↦ v r t) p + w p t / (R + p 2)) := by
    refine eventually_atTop.mpr ⟨max 1 (|p 2| + 1), fun R hR ↦ ?_⟩
    have hR0 : R ≠ 0 := by linarith [le_max_left 1 (|p 2| + 1)]
    have hRz : R + p 2 ≠ 0 := by
      have h1 : |p 2| + 1 ≤ R := (le_max_right 1 (|p 2| + 1)).trans hR
      linarith [neg_abs_le (p 2)]
    exact cylMass_pullback_sub_div3 hR0 hRz hu hv hw
  have hsub := (hlim0.congr' hev.symm).add_const
    (div3 (fun r ↦ u r t) (fun r ↦ v r t) (fun r ↦ w r t) p)
  simpa only [sub_add_cancel, zero_add] using hsub

/-- Exact finite-radius difference between cylindrical longitudinal momentum `cylMomentumX`
(pulled back via `y = R θ`) and `betaPlaneResidualX` (Eq. `\label{Euler_eq}`). -/
theorem cylMomentumX_pullback_sub_betaPlane (c : Params) (ρ : ℝ)
    {u v w P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ} (hRz : c.radius + p 2 ≠ 0)
    (hu : DifferentiableAt ℝ (fun r ↦ u r t) p)
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) p) :
    let θ := p 1 / c.radius
    let q := mkVec3 (p 0) θ (p 2)
    cylMomentumX c ρ (cylPullback c.radius u) (cylPullback c.radius v)
        (cylPullback c.radius w) (cylPullback c.radius P) q t -
      betaPlaneResidualX c ρ u v w P p t =
      -(p 2 / (c.radius + p 2)) * (v p t * pderivY (fun r ↦ u r t) p) +
        2 * c.omega * (w p t * (Real.cos θ - 1) - v p t * (Real.sin θ - θ)) := by
  intro θ q
  have hR : c.radius ≠ 0 := c.hRadius.ne'
  have hmk : mkVec3 (q 0) (c.radius * q 1) (q 2) = p := mkVec3_cyl_eq hR p
  rw [cylMomentumX_def, betaPlaneResidualX_def,
    tderiv_cylPullback, pderivX_cylPullback (R := c.radius) (by simpa only [hmk] using hu),
    pderivY_cylPullback (R := c.radius) (by simpa only [hmk] using hu),
    pderivZ_cylPullback (R := c.radius) (by simpa only [hmk] using hu),
    pderivX_cylPullback (R := c.radius) (by simpa only [hmk] using hP),
    cylPullback_def, cylPullback_def, cylPullback_def, hmk]
  have hq1 : q 1 = θ := rfl
  have hq2 : q 2 = p 2 := rfl
  have hβ : c.beta * p 1 = 2 * c.omega * θ := by
    dsimp only [θ]
    rw [Params.beta_def]
    field_simp [hR]
  rw [hq1, hq2, hβ]
  field_simp [hRz]
  ring

/-- Quantitative small-angle + thin-shell remainder bound for longitudinal momentum `cylMomentumX`
against `betaPlaneResidualX` at `θ = y / R`. -/
theorem abs_cylMomentumX_pullback_sub_betaPlane_le (c : Params) (ρ : ℝ)
    {u v w P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ} (hRz : c.radius + p 2 ≠ 0)
    (hu : DifferentiableAt ℝ (fun r ↦ u r t) p)
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) p) :
    let θ := p 1 / c.radius
    let q := mkVec3 (p 0) θ (p 2)
    |cylMomentumX c ρ (cylPullback c.radius u) (cylPullback c.radius v)
        (cylPullback c.radius w) (cylPullback c.radius P) q t -
      betaPlaneResidualX c ρ u v w P p t| ≤
      |p 2 / (c.radius + p 2)| * |v p t * pderivY (fun r ↦ u r t) p| +
        2 * c.omega * (|w p t| * (θ ^ 2 / 2) + |v p t| * (|θ| ^ 3 / 6)) := by
  intro θ q
  rw [cylMomentumX_pullback_sub_betaPlane c ρ hRz hu hP]
  have htri := abs_add_le
    (-(p 2 / (c.radius + p 2)) * (v p t * pderivY (fun r ↦ u r t) p))
    (2 * c.omega * (w p t * (Real.cos θ - 1) - v p t * (Real.sin θ - θ)))
  rw [abs_mul, abs_neg] at htri
  have h2 : |2 * c.omega * (w p t * (Real.cos θ - 1) - v p t * (Real.sin θ - θ))| ≤
      2 * c.omega * (|w p t| * (θ ^ 2 / 2) + |v p t| * (|θ| ^ 3 / 6)) := by
    rw [abs_mul, abs_of_pos (mul_pos two_pos c.hOmega)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos two_pos c.hOmega).le
    have hs := abs_sub (w p t * (Real.cos θ - 1)) (v p t * (Real.sin θ - θ))
    rw [abs_mul, abs_mul, abs_sub_comm (Real.cos θ) 1] at hs
    have hcos := mul_le_mul_of_nonneg_left (abs_one_sub_cos_le θ) (abs_nonneg (w p t))
    have hsin := mul_le_mul_of_nonneg_left (abs_sin_sub_id_le θ) (abs_nonneg (v p t))
    linarith
  linarith

/-- Equatorial `R → ∞` limit showing `cylMomentumX` on `cylPullback R` recovers
`betaPlaneResidualX` (first equation of `\label{Euler_eq}`). -/
theorem tendsto_cylMomentumX_pullback {ω g ρ : ℝ} (hω : 0 < ω) (hg : 0 < g)
    {u v w P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun r ↦ u r t) p)
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) p) :
    Tendsto (fun R : ℝ ↦
      if hR : 0 < R then
        let c : Params := ⟨ω, R, g, hω, hR, hg⟩
        cylMomentumX c ρ (cylPullback R u) (cylPullback R v)
            (cylPullback R w) (cylPullback R P) (mkVec3 (p 0) (p 1 / R) (p 2)) t -
          betaPlaneResidualX c ρ u v w P p t
      else 0) atTop (𝓝 0) := by
  have hθ : Tendsto (fun R : ℝ ↦ p 1 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcos : Tendsto (fun R : ℝ ↦ Real.cos (p 1 / R) - 1) atTop (𝓝 (Real.cos 0 - 1)) :=
    (Real.continuous_cos.tendsto 0 |>.comp hθ).sub tendsto_const_nhds
  rw [Real.cos_zero, sub_self] at hcos
  have hsin : Tendsto (fun R : ℝ ↦ Real.sin (p 1 / R) - p 1 / R) atTop
      (𝓝 (Real.sin 0 - 0)) :=
    (Real.continuous_sin.tendsto 0 |>.comp hθ).sub hθ
  rw [Real.sin_zero, sub_zero] at hsin
  have hcor : Tendsto (fun R : ℝ ↦
      2 * ω * (w p t * (Real.cos (p 1 / R) - 1) - v p t * (Real.sin (p 1 / R) - p 1 / R)))
      atTop (𝓝 (2 * ω * (w p t * 0 - v p t * 0))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.mul hcos).sub (tendsto_const_nhds.mul hsin))
  rw [mul_zero, mul_zero, sub_self, mul_zero] at hcor
  have hmet : Tendsto (fun R : ℝ ↦
      -(p 2 / (R + p 2)) * (v p t * pderivY (fun r ↦ u r t) p))
      atTop (𝓝 (-(0 : ℝ) * (v p t * pderivY (fun r ↦ u r t) p))) :=
    (tendsto_const_div_add_atTop (p 2) (p 2)).neg.mul tendsto_const_nhds
  rw [neg_zero, zero_mul] at hmet
  have hsum := hmet.add hcor
  rw [add_zero] at hsum
  refine hsum.congr' (eventually_atTop.mpr ⟨max 1 (|p 2| + 1), fun R hR ↦ ?_⟩)
  have hRpos : 0 < R := by linarith [le_max_left 1 (|p 2| + 1)]
  have hRz : R + p 2 ≠ 0 := by
    have h1 : |p 2| + 1 ≤ R := (le_max_right 1 (|p 2| + 1)).trans hR
    linarith [neg_abs_le (p 2)]
  simp only [hRpos, ↓reduceDIte]
  exact (cylMomentumX_pullback_sub_betaPlane ⟨ω, R, g, hω, hRpos, hg⟩ ρ hRz hu hP).symm

/-- Exact finite-radius difference between corrected cylindrical meridional momentum
`cylMomentumTheta` (pulled back via `y = R θ`) and `betaPlaneResidualY` (Eq. `\label{Euler_eq}`). -/
theorem cylMomentumTheta_pullback_sub_betaPlane (c : Params) {ρ : ℝ} (hρ : ρ ≠ 0)
    {u v w P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ} (hRz : c.radius + p 2 ≠ 0)
    (hv : DifferentiableAt ℝ (fun r ↦ v r t) p)
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) p) :
    let θ := p 1 / c.radius
    let q := mkVec3 (p 0) θ (p 2)
    cylMomentumTheta c ρ (cylPullback c.radius u) (cylPullback c.radius v)
        (cylPullback c.radius w) (cylPullback c.radius P) q t -
      betaPlaneResidualY c ρ u v w P p t =
      -(p 2 / (c.radius + p 2)) *
          (v p t * pderivY (fun r ↦ v r t) p + pderivY (fun r ↦ P r t) p / ρ) +
        v p t * w p t / (c.radius + p 2) +
        2 * c.omega * u p t * (Real.sin θ - θ) +
        p 2 * c.omega ^ 2 * Real.sin θ * Real.cos θ +
        c.radius * c.omega ^ 2 * (Real.sin θ * Real.cos θ - θ) := by
  intro θ q
  have hR : c.radius ≠ 0 := c.hRadius.ne'
  have hmk : mkVec3 (q 0) (c.radius * q 1) (q 2) = p := mkVec3_cyl_eq hR p
  rw [cylMomentumTheta_def, betaPlaneResidualY_def,
    tderiv_cylPullback, pderivX_cylPullback (R := c.radius) (by simpa only [hmk] using hv),
    pderivY_cylPullback (R := c.radius) (by simpa only [hmk] using hv),
    pderivZ_cylPullback (R := c.radius) (by simpa only [hmk] using hv),
    pderivY_cylPullback (R := c.radius) (by simpa only [hmk] using hP),
    cylPullback_def, cylPullback_def, cylPullback_def, hmk]
  have hq1 : q 1 = θ := rfl
  have hq2 : q 2 = p 2 := rfl
  have hβ : c.beta * p 1 = 2 * c.omega * θ := by
    dsimp only [θ]
    rw [Params.beta_def]
    field_simp [hR]
  rw [hq1, hq2, hβ]
  dsimp only [θ]
  field_simp [hR, hRz, hρ]
  ring

/-- Equatorial `R → ∞` limit showing `cylMomentumTheta` on `cylPullback R` recovers
`betaPlaneResidualY` (second equation of `\label{Euler_eq}`). -/
theorem tendsto_cylMomentumTheta_pullback {ω g ρ : ℝ} (hω : 0 < ω) (hg : 0 < g) (hρ : ρ ≠ 0)
    {u v w P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun r ↦ v r t) p)
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) p) :
    Tendsto (fun R : ℝ ↦
      if hR : 0 < R then
        let c : Params := ⟨ω, R, g, hω, hR, hg⟩
        cylMomentumTheta c ρ (cylPullback R u) (cylPullback R v)
            (cylPullback R w) (cylPullback R P) (mkVec3 (p 0) (p 1 / R) (p 2)) t -
          betaPlaneResidualY c ρ u v w P p t
      else 0) atTop (𝓝 0) := by
  have hθ : Tendsto (fun R : ℝ ↦ p 1 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsin : Tendsto (fun R : ℝ ↦ Real.sin (p 1 / R) - p 1 / R) atTop
      (𝓝 (Real.sin 0 - 0)) :=
    (Real.continuous_sin.tendsto 0 |>.comp hθ).sub hθ
  rw [Real.sin_zero, sub_zero] at hsin
  have hsc : Tendsto (fun R : ℝ ↦ Real.sin (p 1 / R) * Real.cos (p 1 / R)) atTop
      (𝓝 (Real.sin 0 * Real.cos 0)) :=
    (Real.continuous_sin.tendsto 0 |>.comp hθ).mul
      (Real.continuous_cos.tendsto 0 |>.comp hθ)
  rw [Real.sin_zero, zero_mul] at hsc
  have hRcent : Tendsto (fun R : ℝ ↦
      R * ω ^ 2 * (Real.sin (p 1 / R) * Real.cos (p 1 / R) - p 1 / R)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbd : Tendsto (fun R : ℝ ↦ (2 * ω ^ 2 * |p 1| ^ 3 / 3) / R ^ 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hpow
    refine squeeze_zero' (Eventually.of_forall fun R ↦ norm_nonneg _) ?_ hbd
    refine eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩
    have hRpos : 0 < R := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hRpos, abs_of_nonneg (sq_nonneg ω)]
    have hb := abs_sin_mul_cos_sub_id_le (p 1 / R)
    rw [abs_div, abs_of_pos hRpos] at hb
    calc R * ω ^ 2 * |Real.sin (p 1 / R) * Real.cos (p 1 / R) - p 1 / R|
        ≤ R * ω ^ 2 * (2 * (|p 1| / R) ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 * ω ^ 2 * |p 1| ^ 3 / 3) / R ^ 2 := by
          field_simp [hRpos.ne']
  have h1 : Tendsto (fun R : ℝ ↦ -(p 2 / (R + p 2)) *
      (v p t * pderivY (fun r ↦ v r t) p + pderivY (fun r ↦ P r t) p / ρ))
      atTop (𝓝 0) := by
    have h := (tendsto_const_div_add_atTop (p 2) (p 2)).neg.mul
      (tendsto_const_nhds (x := v p t * pderivY (fun r ↦ v r t) p +
        pderivY (fun r ↦ P r t) p / ρ))
    simpa only [neg_zero, zero_mul] using h
  have h2 := tendsto_const_div_add_atTop (v p t * w p t) (p 2)
  have h3 : Tendsto (fun R : ℝ ↦ 2 * ω * u p t * (Real.sin (p 1 / R) - p 1 / R))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * ω * u p t)).mul hsin
  have h4 : Tendsto (fun R : ℝ ↦ p 2 * ω ^ 2 * Real.sin (p 1 / R) * Real.cos (p 1 / R))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := p 2 * ω ^ 2)).mul hsc
    simpa only [mul_assoc, mul_zero] using h
  have htot := (((h1.add h2).add h3).add h4).add hRcent
  rw [add_zero, add_zero, add_zero, add_zero] at htot
  refine htot.congr' (eventually_atTop.mpr ⟨max 1 (|p 2| + 1), fun R hR ↦ ?_⟩)
  have hRpos : 0 < R := by linarith [le_max_left 1 (|p 2| + 1)]
  have hRz : R + p 2 ≠ 0 := by
    have h1' : |p 2| + 1 ≤ R := (le_max_right 1 (|p 2| + 1)).trans hR
    linarith [neg_abs_le (p 2)]
  simp only [hRpos, ↓reduceDIte]
  exact (cylMomentumTheta_pullback_sub_betaPlane ⟨ω, R, g, hω, hRpos, hg⟩ hρ hRz hv hP).symm

/-- Exact finite-radius difference between cylindrical vertical momentum `cylMomentumZ`
(pulled back via `y = R θ`) and `betaPlaneResidualZ` (Eq. `\label{Euler_eq}`). -/
theorem cylMomentumZ_pullback_sub_betaPlane (c : Params) (ρ : ℝ)
    {u v w P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ} (hRz : c.radius + p 2 ≠ 0)
    (hw : DifferentiableAt ℝ (fun r ↦ w r t) p)
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) p) :
    let θ := p 1 / c.radius
    let q := mkVec3 (p 0) θ (p 2)
    cylMomentumZ c ρ (cylPullback c.radius u) (cylPullback c.radius v)
        (cylPullback c.radius w) (cylPullback c.radius P) q t -
      betaPlaneResidualZ c ρ u v w P p t =
      -(p 2 / (c.radius + p 2)) * (v p t * pderivY (fun r ↦ w r t) p) -
        v p t ^ 2 / (c.radius + p 2) -
        2 * c.omega * u p t * (Real.cos θ - 1) +
        c.radius * c.omega ^ 2 * (Real.sin θ) ^ 2 -
        p 2 * c.omega ^ 2 * (Real.cos θ) ^ 2 := by
  intro θ q
  have hR : c.radius ≠ 0 := c.hRadius.ne'
  have hmk : mkVec3 (q 0) (c.radius * q 1) (q 2) = p := mkVec3_cyl_eq hR p
  rw [cylMomentumZ_def, betaPlaneResidualZ_def,
    tderiv_cylPullback, pderivX_cylPullback (R := c.radius) (by simpa only [hmk] using hw),
    pderivY_cylPullback (R := c.radius) (by simpa only [hmk] using hw),
    pderivZ_cylPullback (R := c.radius) (by simpa only [hmk] using hw),
    pderivZ_cylPullback (R := c.radius) (by simpa only [hmk] using hP),
    cylPullback_def, cylPullback_def, cylPullback_def, hmk]
  have hq1 : q 1 = θ := rfl
  have hq2 : q 2 = p 2 := rfl
  rw [hq1, hq2]
  have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := Real.sin_sq θ
  rw [hsc]
  field_simp [hRz]
  ring

/-- Equatorial `R → ∞` limit of the vertical momentum discrepancy: at `z = 0`,
`cylMomentumZ - betaPlaneResidualZ → 0`; for general `z`, it converges to `-z ω²`, so the
relative error `(cylMomentumZ - betaPlaneResidualZ) / R` tends to `0`. -/
theorem tendsto_cylMomentumZ_pullback_at_zero {ω g ρ : ℝ} (hω : 0 < ω) (hg : 0 < g)
    {u v w P : Vec3 → ℝ → ℝ} {x y t : ℝ}
    (hw : DifferentiableAt ℝ (fun r ↦ w r t) (mkVec3 x y 0))
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) (mkVec3 x y 0)) :
    Tendsto (fun R : ℝ ↦
      if hR : 0 < R then
        let c : Params := ⟨ω, R, g, hω, hR, hg⟩
        cylMomentumZ c ρ (cylPullback R u) (cylPullback R v)
            (cylPullback R w) (cylPullback R P) (mkVec3 x (y / R) 0) t -
          betaPlaneResidualZ c ρ u v w P (mkVec3 x y 0) t
      else 0) atTop (𝓝 0) := by
  set p := mkVec3 x y 0
  have hθ : Tendsto (fun R : ℝ ↦ y / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcos : Tendsto (fun R : ℝ ↦ Real.cos (y / R) - 1) atTop (𝓝 (Real.cos 0 - 1)) :=
    (Real.continuous_cos.tendsto 0 |>.comp hθ).sub tendsto_const_nhds
  rw [Real.cos_zero, sub_self] at hcos
  have hRsin : Tendsto (fun R : ℝ ↦ R * ω ^ 2 * (Real.sin (y / R)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbd : Tendsto (fun R : ℝ ↦ (ω ^ 2 * y ^ 2) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun R ↦ norm_nonneg _) ?_ hbd
    refine eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩
    have hRpos : 0 < R := by linarith
    have hsin_le : |Real.sin (y / R)| ≤ |y| / R := by
      have h1 := Real.abs_sin_le_abs (x := y / R)
      rw [abs_div, abs_of_pos hRpos] at h1
      exact h1
    have hsq : (Real.sin (y / R)) ^ 2 ≤ (|y| / R) ^ 2 := by
      have h2 := mul_self_le_mul_self (abs_nonneg _) hsin_le
      simpa only [sq, abs_mul_abs_self] using h2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hRpos,
      abs_of_nonneg (sq_nonneg ω), abs_of_nonneg (sq_nonneg _)]
    calc R * ω ^ 2 * (Real.sin (y / R)) ^ 2
        ≤ R * ω ^ 2 * (|y| / R) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (ω ^ 2 * y ^ 2) / R := by
          rw [div_pow, sq_abs]
          field_simp [hRpos.ne']
  have hv2 : Tendsto (fun R : ℝ ↦ v p t ^ 2 / (R + 0)) atTop (𝓝 0) :=
    tendsto_const_div_add_atTop (v p t ^ 2) 0
  have hcor : Tendsto (fun R : ℝ ↦ 2 * ω * u p t * (Real.cos (y / R) - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * ω * u p t)).mul hcos
  have htot := (hv2.neg.sub hcor).add hRsin
  rw [neg_zero, sub_zero, zero_add] at htot
  refine htot.congr' (eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩)
  have hRpos : 0 < R := by linarith
  have hRz : R + p 2 ≠ 0 := by
    change R + 0 ≠ 0
    linarith
  simp only [hRpos, ↓reduceDIte]
  have hdiff := cylMomentumZ_pullback_sub_betaPlane (u := u) (v := v)
    ⟨ω, R, g, hω, hRpos, hg⟩ ρ hRz hw hP
  have hp0 : p 0 = x := rfl
  have hp1 : p 1 = y := rfl
  have hp2 : p 2 = 0 := rfl
  rw [hp0, hp1, hp2] at hdiff
  simp only [zero_div, neg_zero, zero_mul, sub_zero, zero_sub] at hdiff
  rw [hdiff]

/-- Relative to the centripetal scale `R`, the vertical momentum discrepancy tends to `0`
for every fixed vertical coordinate `z = p 2` as `R → ∞`. -/
theorem tendsto_cylMomentumZ_pullback_rel {ω g ρ : ℝ} (hω : 0 < ω) (hg : 0 < g)
    {u v w P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ}
    (hw : DifferentiableAt ℝ (fun r ↦ w r t) p)
    (hP : DifferentiableAt ℝ (fun r ↦ P r t) p) :
    Tendsto (fun R : ℝ ↦
      if hR : 0 < R then
        let c : Params := ⟨ω, R, g, hω, hR, hg⟩
        (cylMomentumZ c ρ (cylPullback R u) (cylPullback R v)
            (cylPullback R w) (cylPullback R P) (mkVec3 (p 0) (p 1 / R) (p 2)) t -
          betaPlaneResidualZ c ρ u v w P p t) / R
      else 0) atTop (𝓝 0) := by
  have hθ : Tendsto (fun R : ℝ ↦ p 1 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsin2 : Tendsto (fun R : ℝ ↦ ω ^ 2 * (Real.sin (p 1 / R)) ^ 2) atTop
      (𝓝 (ω ^ 2 * (Real.sin 0) ^ 2)) :=
    tendsto_const_nhds.mul (((Real.continuous_sin.tendsto 0).comp hθ).pow 2)
  rw [Real.sin_zero, zero_pow two_ne_zero, mul_zero] at hsin2
  have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun R : ℝ ↦
      (-(p 2 / (R + p 2)) * (v p t * pderivY (fun r ↦ w r t) p)) / R) atTop (𝓝 0) := by
    have h := ((tendsto_const_div_add_atTop (p 2) (p 2)).neg.mul
      (tendsto_const_nhds (x := v p t * pderivY (fun r ↦ w r t) p))).mul hinv
    simpa only [neg_zero, zero_mul, div_eq_mul_inv] using h
  have h2 : Tendsto (fun R : ℝ ↦ (v p t ^ 2 / (R + p 2)) / R) atTop (𝓝 0) := by
    have h := (tendsto_const_div_add_atTop (v p t ^ 2) (p 2)).mul hinv
    simpa only [zero_mul, div_eq_mul_inv] using h
  have hcos : Tendsto (fun R : ℝ ↦ Real.cos (p 1 / R) - 1) atTop (𝓝 (Real.cos 0 - 1)) :=
    (Real.continuous_cos.tendsto 0 |>.comp hθ).sub tendsto_const_nhds
  rw [Real.cos_zero, sub_self] at hcos
  have h3 : Tendsto (fun R : ℝ ↦ (2 * ω * u p t * (Real.cos (p 1 / R) - 1)) / R)
      atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := 2 * ω * u p t)).mul hcos).mul hinv
    simpa only [mul_zero, div_eq_mul_inv] using h
  have h4 : Tendsto (fun R : ℝ ↦ (p 2 * ω ^ 2 * (Real.cos (p 1 / R)) ^ 2) / R)
      atTop (𝓝 0) := by
    have hc2 : Tendsto (fun R : ℝ ↦ p 2 * ω ^ 2 * (Real.cos (p 1 / R)) ^ 2) atTop
        (𝓝 (p 2 * ω ^ 2 * (Real.cos 0) ^ 2)) :=
      tendsto_const_nhds.mul (((Real.continuous_cos.tendsto 0).comp hθ).pow 2)
    simpa only [div_eq_mul_inv, mul_zero] using hc2.mul hinv
  have htot := (((h1.sub h2).sub h3).add hsin2).sub h4
  rw [sub_zero, sub_zero, add_zero, sub_zero] at htot
  refine htot.congr' (eventually_atTop.mpr ⟨max 1 (|p 2| + 1), fun R hR ↦ ?_⟩)
  have hRpos : 0 < R := by linarith [le_max_left 1 (|p 2| + 1)]
  have hRz : R + p 2 ≠ 0 := by
    have h1' : |p 2| + 1 ≤ R := (le_max_right 1 (|p 2| + 1)).trans hR
    linarith [neg_abs_le (p 2)]
  simp only [hRpos, ↓reduceDIte]
  rw [cylMomentumZ_pullback_sub_betaPlane ⟨ω, R, g, hω, hRpos, hg⟩ ρ hRz hw hP]
  field_simp [hRpos.ne']

/-- **Compiled counterexample for the `.tex` `\label{cyl}` $\theta$-momentum discrepancy**:
for `u = 0`, `v(x, y, z, t) = z`, `w = 1`, `P = 0` at `p = (0, 0, 0)`, the literal source
expression `cylMomentumThetaSource` evaluates to `1 / R` (converging to `0` as `R → ∞`),
whereas `betaPlaneResidualY` equals `w v_z = 1` for every `R > 0`. -/
theorem erratum_cyl_theta_momentum_counterexample (ω g ρ : ℝ) (hω : 0 < ω) (hg : 0 < g) :
    let u : Vec3 → ℝ → ℝ := fun _ _ ↦ 0
    let v : Vec3 → ℝ → ℝ := fun r _ ↦ r 2
    let w : Vec3 → ℝ → ℝ := fun _ _ ↦ 1
    let P : Vec3 → ℝ → ℝ := fun _ _ ↦ 0
    let p : Vec3 := mkVec3 0 0 0
    (∀ R : ℝ, (hR : 0 < R) →
      let c : Params := ⟨ω, R, g, hω, hR, hg⟩
      cylMomentumThetaSource c ρ (cylPullback R u) (cylPullback R v)
        (cylPullback R w) (cylPullback R P) (mkVec3 0 0 0) 0 = 1 / R ∧
      betaPlaneResidualY c ρ u v w P p 0 = 1) ∧
    Tendsto (fun R : ℝ ↦
      if hR : 0 < R then
        let c : Params := ⟨ω, R, g, hω, hR, hg⟩
        cylMomentumThetaSource c ρ (cylPullback R u) (cylPullback R v)
          (cylPullback R w) (cylPullback R P) (mkVec3 0 0 0) 0
      else 0) atTop (𝓝 0) := by
  intro u v w P p
  have hval : ∀ R : ℝ, (hR : 0 < R) →
      let c : Params := ⟨ω, R, g, hω, hR, hg⟩
      cylMomentumThetaSource c ρ (cylPullback R u) (cylPullback R v)
        (cylPullback R w) (cylPullback R P) (mkVec3 0 0 0) 0 = 1 / R ∧
      betaPlaneResidualY c ρ u v w P p 0 = 1 := by
    intro R hR c
    have hv : Differentiable ℝ (fun r : Vec3 ↦ r 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiable
    have hdx_q : pderivX (fun r ↦ cylPullback R v r 0) (mkVec3 0 0 0) = 0 := by
      rw [pderivX_cylPullback (R := R) (hv (mkVec3 0 (R * 0) 0)),
        pderivX_def, pderiv_coord 0 2 _]
      simp
    have hdy_q : pderivY (fun r ↦ cylPullback R v r 0) (mkVec3 0 0 0) = 0 := by
      rw [pderivY_cylPullback (R := R) (hv (mkVec3 0 (R * 0) 0)),
        pderivY_def, pderiv_coord 1 2 _]
      simp
    have hdz_q : pderivZ (fun r ↦ cylPullback R v r 0) (mkVec3 0 0 0) = 1 := by
      rw [pderivZ_cylPullback (R := R) (hv (mkVec3 0 (R * 0) 0)),
        pderivZ_def, pderiv_coord 2 2 _]
      simp
    have hdx_p : pderivX (fun r ↦ v r 0) p = 0 := by
      rw [pderivX_def, pderiv_coord 0 2 p]; simp
    have hdy_p : pderivY (fun r ↦ v r 0) p = 0 := by
      rw [pderivY_def, pderiv_coord 1 2 p]; simp
    have hdz_p : pderivZ (fun r ↦ v r 0) p = 1 := by
      rw [pderivZ_def, pderiv_coord 2 2 p]; simp
    have htv_q : tderiv (cylPullback R v) (mkVec3 0 0 0) 0 = 0 := by
      rw [tderiv_def]
      exact deriv_const 0 _
    have htv_p : tderiv v p 0 = 0 := by
      rw [tderiv_def]
      exact deriv_const 0 _
    constructor
    · rw [cylMomentumThetaSource_def, htv_q, hdx_q, hdy_q, hdz_q]
      simp [cylPullback, u, v, w, P, Real.sin_zero, c]
    · rw [betaPlaneResidualY_def, htv_p, hdx_p, hdy_p, hdz_p]
      simp [u, v, w, P, p]
  refine ⟨hval, ?_⟩
  have h1r : Tendsto (fun R : ℝ ↦ 1 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine h1r.congr' (eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩)
  have hRpos : 0 < R := by linarith
  simp only [hRpos, ↓reduceDIte]
  exact (hval R hRpos).1.symm

end BetaPlaneLimit

end Papers.«arxiv_2310_06937»
