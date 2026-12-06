module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Field UPA MIMO Channel Model

This module formalizes the three-dimensional Uniform Planar Array (UPA) near-field and far-field
MIMO channel models, Rayleigh distance boundary, spherical-wave LoS and scatterer NLoS array
responses, and near-field vs. far-field spatial degrees-of-freedom (DoF) comparison from
Section 2.A of Zhang–Liu–Wang–Chen–Quek,
*"Dynamic MIMO Architecture Design for Near-Field Communications"* (`arXiv:2312.15757v1`).

## Main declarations

- **Geometry & Rayleigh distance**: `rayleighDistance`, `upaCoord3D`, `bsAntennaCoord`,
  `userAntennaCoord`, `scattererCoord`, `antennaDistance_sq`, `antennaDistance_eq_sqrt`.
- **Array response & near-field channel**: `bsLosResponseVec`, `losChannel`,
  `scattererRxResponseVec`, `scattererTxResponseVec`, `nlosChannel`, `nearFieldChannel`.
- **Far-field channel & spatial DoF**: `farFieldUserResponseVec`, `farFieldBsResponseVec`,
  `farFieldChannel`, `nearFieldDoF`, `farFieldLoSDoF`, `rank_farFieldChannel_le`,
  `nearFieldDoF_le_add_scatterers`, `nearFieldDoF_antitone_distance`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Section 2):
  - Rayleigh distance threshold (L107): `rayleighDistance`, `rayleighDistance_pos`.
  - BS/user/scatterer 3D UPA coordinates and distance formula (Eq. `(1)`, L120–125):
    `bsAntennaCoord`, `userAntennaCoord`, `scattererCoord`, `antennaDistance_sq`,
    `antennaDistance_eq_sqrt`.
  - Near-field LoS array response and channel (Eqs. `(2)`–`(3)`, L127–135):
    `bsLosResponseVec`, `losChannel`, `losChannel_apply`.
  - Near-field NLoS scatterer channel and total channel (Eqs. `(4)`–`(7)`, L137–153):
    `scattererRxResponseVec`, `scattererTxResponseVec`, `nlosChannel`, `nearFieldChannel`.
  - Far-field planar-wave baseline (Sec. 5, L581–583) and Remark on distance-dependent DoF
    (L218–222): `farFieldChannel`, `nearFieldDoF`, `farFieldLoSDoF`,
    `rank_farFieldChannel_le`, `nearFieldDoF_antitone_distance`.

In the scatterer model, `L` scatterers are parameterized uniformly by `Fin L`, and the LoS
channel matrix `losChannel` is constructed directly as an `M_r × M_t` matrix.
-/

public section

noncomputable section

open Complex Real
open scoped ComplexConjugate

namespace Papers.arxiv_2312_15757

/-! ### 1. Three-Dimensional UPA Geometry and Rayleigh Distance -/

section Geometry

/-- A scatterer in 3D spherical coordinates `(r, θ, φ)` with complex path gain `β̃`. -/
@[ext, nolint defsWithUnderscore]
structure Scatterer where
  /-- Distance `r_l` from the BS origin `(0, 0, 0)`. -/
  dist : ℝ
  /-- Azimuth angle `θ_l`. -/
  azimuth : ℝ
  /-- Elevation angle `φ_l`. -/
  elevation : ℝ
  /-- Complex path gain `β̃_l`. -/
  gain : ℂ

attribute [nolint defsWithUnderscore] Scatterer.dist Scatterer.azimuth Scatterer.elevation
  Scatterer.gain

/-- A multi-antenna user `U_k` specified by spherical coordinates `(r_k, θ_k, φ_k)` and LoS
complex channel gain `β̃_k`. -/
@[ext, nolint defsWithUnderscore]
structure UserLocation where
  /-- Distance `r_k` from the BS origin `(0, 0, 0)`. -/
  dist : ℝ
  /-- Azimuth angle `θ_k`. -/
  azimuth : ℝ
  /-- Elevation angle `φ_k`. -/
  elevation : ℝ
  /-- Complex LoS gain `β̃_k`. -/
  gain : ℂ

attribute [nolint defsWithUnderscore] UserLocation.dist UserLocation.azimuth UserLocation.elevation
  UserLocation.gain

/-- A 3D point represented canonically in `EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
abbrev Point3D : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a 3D coordinate vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
def point3D (x y z : ℝ) : Point3D :=
  WithLp.toLp 2 ![x, y, z]

theorem point3D_def (x y z : ℝ) : point3D x y z = WithLp.toLp 2 ![x, y, z] := by rfl

@[simp] theorem point3D_apply_zero (x y z : ℝ) : point3D x y z 0 = x := by rfl
@[simp] theorem point3D_apply_one (x y z : ℝ) : point3D x y z 1 = y := by rfl
@[simp] theorem point3D_apply_two (x y z : ℝ) : point3D x y z 2 = z := by rfl

/-- The Rayleigh distance `2 (D_BS + D_k)^2 / λ` separating the near-field and far-field
regions for antenna apertures `D_BS`, `D_k` and carrier wavelength `λ`. -/
@[nolint defsWithUnderscore]
def rayleighDistance (dBS dk wavelength : ℝ) : ℝ :=
  2 * (dBS + dk) ^ 2 / wavelength

theorem rayleighDistance_def (dBS dk wavelength : ℝ) :
    rayleighDistance dBS dk wavelength = 2 * (dBS + dk) ^ 2 / wavelength := by rfl

/-- Positivity of the Rayleigh distance when `0 < dBS + dk` and `0 < wavelength`. -/
theorem rayleighDistance_pos {dBS dk wavelength : ℝ}
    (hD : 0 < dBS + dk) (hlam : 0 < wavelength) :
    0 < rayleighDistance dBS dk wavelength := by
  rw [rayleighDistance_def]
  positivity

/-- 3D Cartesian coordinate `s_{v,h} = (0, ṽ d, h̃ d)` of the `(v, h)` antenna element on the
BS UPA in the `y-o-z` plane with spacing `d` (`ṽ = v`, `h̃ = h` in 0-based `Fin` indexing). -/
@[nolint defsWithUnderscore]
def bsAntennaCoord {mtv mth : ℕ} (d : ℝ) (vh : Fin mtv × Fin mth) : Point3D :=
  point3D 0 ((vh.1 : ℝ) * d) ((vh.2 : ℝ) * d)

theorem bsAntennaCoord_def {mtv mth : ℕ} (d : ℝ) (vh : Fin mtv × Fin mth) :
    bsAntennaCoord d vh = point3D 0 ((vh.1 : ℝ) * d) ((vh.2 : ℝ) * d) := by rfl

@[simp] theorem bsAntennaCoord_zero {mtv mth : ℕ} (d : ℝ) (vh : Fin mtv × Fin mth) :
    bsAntennaCoord d vh 0 = 0 := by rfl

@[simp] theorem bsAntennaCoord_one {mtv mth : ℕ} (d : ℝ) (vh : Fin mtv × Fin mth) :
    bsAntennaCoord d vh 1 = (vh.1 : ℝ) * d := by rfl

@[simp] theorem bsAntennaCoord_two {mtv mth : ℕ} (d : ℝ) (vh : Fin mtv × Fin mth) :
    bsAntennaCoord d vh 2 = (vh.2 : ℝ) * d := by rfl

/-- 3D Cartesian coordinate of the `(m, n)` antenna element on user `u`'s UPA:
`r_{m,n}^k = (r cos θ sin φ, r sin θ sin φ + m̃ d, r cos φ + ñ d)`. -/
@[nolint defsWithUnderscore]
def userAntennaCoord {mrv mrh : ℕ} (d : ℝ) (u : UserLocation) (mn : Fin mrv × Fin mrh) :
    Point3D :=
  point3D
    (u.dist * Real.cos u.azimuth * Real.sin u.elevation)
    (u.dist * Real.sin u.azimuth * Real.sin u.elevation + (mn.1 : ℝ) * d)
    (u.dist * Real.cos u.elevation + (mn.2 : ℝ) * d)

theorem userAntennaCoord_def {mrv mrh : ℕ} (d : ℝ) (u : UserLocation)
    (mn : Fin mrv × Fin mrh) :
    userAntennaCoord d u mn =
      point3D
        (u.dist * Real.cos u.azimuth * Real.sin u.elevation)
        (u.dist * Real.sin u.azimuth * Real.sin u.elevation + (mn.1 : ℝ) * d)
        (u.dist * Real.cos u.elevation + (mn.2 : ℝ) * d) := by rfl

/-- 3D Cartesian coordinate `r_l = (r_l cos θ_l sin φ_l, r_l sin θ_l sin φ_l, r_l cos φ_l)` of
scatterer `s`. -/
@[nolint defsWithUnderscore]
def scattererCoord (s : Scatterer) : Point3D :=
  point3D
    (s.dist * Real.cos s.azimuth * Real.sin s.elevation)
    (s.dist * Real.sin s.azimuth * Real.sin s.elevation)
    (s.dist * Real.cos s.elevation)

theorem scattererCoord_def (s : Scatterer) :
    scattererCoord s =
      point3D
        (s.dist * Real.cos s.azimuth * Real.sin s.elevation)
        (s.dist * Real.sin s.azimuth * Real.sin s.elevation)
        (s.dist * Real.cos s.elevation) := by rfl

private lemma norm_sq_point3D (x y z : ℝ) : ‖point3D x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, point3D_apply_zero, point3D_apply_one, point3D_apply_two]

private lemma point3D_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    point3D x₁ y₁ z₁ - point3D x₂ y₂ z₂ = point3D (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i; fin_cases i <;> rfl

/-- Exact squared Euclidean distance `‖r_{m,n}^k - s_{v,h}‖^2` matching Eq. `(1)`. -/
theorem antennaDistance_sq {mtv mth mrv mrh : ℕ} (d : ℝ) (u : UserLocation)
    (mn : Fin mrv × Fin mrh) (vh : Fin mtv × Fin mth) :
    ‖userAntennaCoord d u mn - bsAntennaCoord d vh‖ ^ 2 =
      u.dist ^ 2
        + (((mn.1 : ℝ) - (vh.1 : ℝ)) ^ 2) * d ^ 2
        + (((mn.2 : ℝ) - (vh.2 : ℝ)) ^ 2) * d ^ 2
        + 2 * u.dist * Real.sin u.azimuth * Real.sin u.elevation *
            ((mn.1 : ℝ) - (vh.1 : ℝ)) * d
        + 2 * u.dist * Real.cos u.elevation * ((mn.2 : ℝ) - (vh.2 : ℝ)) * d := by
  rw [userAntennaCoord_def, bsAntennaCoord_def, point3D_sub, norm_sq_point3D]
  have htrig :
      (u.dist * Real.cos u.azimuth * Real.sin u.elevation) ^ 2 +
        (u.dist * Real.sin u.azimuth * Real.sin u.elevation) ^ 2 +
        (u.dist * Real.cos u.elevation) ^ 2 = u.dist ^ 2 := by
    calc (u.dist * Real.cos u.azimuth * Real.sin u.elevation) ^ 2 +
          (u.dist * Real.sin u.azimuth * Real.sin u.elevation) ^ 2 +
          (u.dist * Real.cos u.elevation) ^ 2
        = u.dist ^ 2 * ((Real.cos u.azimuth ^ 2 + Real.sin u.azimuth ^ 2) *
            Real.sin u.elevation ^ 2 + Real.cos u.elevation ^ 2) := by ring
      _ = u.dist ^ 2 * (1 * Real.sin u.elevation ^ 2 + Real.cos u.elevation ^ 2) := by
            rw [Real.cos_sq_add_sin_sq]
      _ = u.dist ^ 2 * (Real.sin u.elevation ^ 2 + Real.cos u.elevation ^ 2) := by ring
      _ = u.dist ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  calc (u.dist * Real.cos u.azimuth * Real.sin u.elevation - 0) ^ 2 +
        (u.dist * Real.sin u.azimuth * Real.sin u.elevation + (mn.1 : ℝ) * d -
          (vh.1 : ℝ) * d) ^ 2 +
        (u.dist * Real.cos u.elevation + (mn.2 : ℝ) * d - (vh.2 : ℝ) * d) ^ 2
      = ((u.dist * Real.cos u.azimuth * Real.sin u.elevation) ^ 2 +
          (u.dist * Real.sin u.azimuth * Real.sin u.elevation) ^ 2 +
          (u.dist * Real.cos u.elevation) ^ 2) +
          (((mn.1 : ℝ) - (vh.1 : ℝ)) ^ 2) * d ^ 2 +
          (((mn.2 : ℝ) - (vh.2 : ℝ)) ^ 2) * d ^ 2 +
          2 * u.dist * Real.sin u.azimuth * Real.sin u.elevation *
            ((mn.1 : ℝ) - (vh.1 : ℝ)) * d +
          2 * u.dist * Real.cos u.elevation * ((mn.2 : ℝ) - (vh.2 : ℝ)) * d := by ring
    _ = _ := by rw [htrig]

/-- Exact closed-form Euclidean distance formula `‖r_{m,n}^k - s_{v,h}‖` from Eq. `(1)`. -/
theorem antennaDistance_eq_sqrt {mtv mth mrv mrh : ℕ} (d : ℝ) (u : UserLocation)
    (mn : Fin mrv × Fin mrh) (vh : Fin mtv × Fin mth) :
    ‖userAntennaCoord d u mn - bsAntennaCoord d vh‖ =
      Real.sqrt
        (u.dist ^ 2
          + (((mn.1 : ℝ) - (vh.1 : ℝ)) ^ 2) * d ^ 2
          + (((mn.2 : ℝ) - (vh.2 : ℝ)) ^ 2) * d ^ 2
          + 2 * u.dist * Real.sin u.azimuth * Real.sin u.elevation *
              ((mn.1 : ℝ) - (vh.1 : ℝ)) * d
          + 2 * u.dist * Real.cos u.elevation * ((mn.2 : ℝ) - (vh.2 : ℝ)) * d) := by
  rw [← antennaDistance_sq d u mn vh, Real.sqrt_sq (norm_nonneg _)]

end Geometry

/-! ### 2. Near-Field LoS, NLoS, and Total Channel Matrices -/

section NearFieldChannel

/-- Complex array response coefficient `exp(-j (2π/λ) dist)`. -/
@[nolint defsWithUnderscore]
def phaseResponse (wavelength dist : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * dist : ℝ) : ℂ))

theorem phaseResponse_def (wavelength dist : ℝ) :
    phaseResponse wavelength dist =
      Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * dist : ℝ) : ℂ)) := by rfl

@[simp]
theorem norm_phaseResponse (wavelength dist : ℝ) :
    ‖phaseResponse wavelength dist‖ = 1 := by
  rw [phaseResponse_def, show -Complex.I * ((2 * Real.pi / wavelength * dist : ℝ) : ℂ) =
      ((-(2 * Real.pi / wavelength * dist) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Near-field LoS array response vector `a_{m,n}^k(r_k, θ_k, φ_k)` across BS antennas
`vh : Fin mtv × Fin mth`, corresponding to Eq. `(2)`. -/
@[nolint defsWithUnderscore]
def bsLosResponseVec {mtv mth mrv mrh : ℕ} (d wavelength : ℝ) (u : UserLocation)
    (mn : Fin mrv × Fin mrh) : (Fin mtv × Fin mth) → ℂ :=
  fun vh ↦ phaseResponse wavelength ‖userAntennaCoord d u mn - bsAntennaCoord d vh‖

theorem bsLosResponseVec_def {mtv mth mrv mrh : ℕ} (d wavelength : ℝ) (u : UserLocation)
    (mn : Fin mrv × Fin mrh) :
    bsLosResponseVec (mtv := mtv) (mth := mth) d wavelength u mn =
      fun vh ↦ phaseResponse wavelength ‖userAntennaCoord d u mn - bsAntennaCoord d vh‖ := by rfl

@[simp]
theorem bsLosResponseVec_apply {mtv mth mrv mrh : ℕ} (d wavelength : ℝ) (u : UserLocation)
    (mn : Fin mrv × Fin mrh) (vh : Fin mtv × Fin mth) :
    bsLosResponseVec d wavelength u mn vh =
      phaseResponse wavelength ‖userAntennaCoord d u mn - bsAntennaCoord d vh‖ := by rfl

/-- Near-field LoS channel matrix `H_k^{LoS}` between `Fin (mtv * mth)` BS antennas and
`Fin (mrv * mrh)` user antennas, matching Eq. `(3)`. -/
@[nolint defsWithUnderscore]
def losChannel (mtv mth mrv mrh : ℕ) (d wavelength : ℝ) (u : UserLocation) :
    Matrix (Fin (mrv * mrh)) (Fin (mtv * mth)) ℂ :=
  Matrix.of fun rIdx cIdx ↦
    u.gain * phaseResponse wavelength u.dist *
      bsLosResponseVec d wavelength u (finProdFinEquiv.symm rIdx)
        (finProdFinEquiv.symm cIdx)

theorem losChannel_def (mtv mth mrv mrh : ℕ) (d wavelength : ℝ) (u : UserLocation) :
    losChannel mtv mth mrv mrh d wavelength u =
      Matrix.of fun rIdx cIdx ↦
        u.gain * phaseResponse wavelength u.dist *
          bsLosResponseVec d wavelength u (finProdFinEquiv.symm rIdx)
            (finProdFinEquiv.symm cIdx) := by rfl

@[simp]
theorem losChannel_apply (mtv mth mrv mrh : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (rIdx : Fin (mrv * mrh)) (cIdx : Fin (mtv * mth)) :
    losChannel mtv mth mrv mrh d wavelength u rIdx cIdx =
      u.gain * phaseResponse wavelength u.dist *
        bsLosResponseVec d wavelength u (finProdFinEquiv.symm rIdx)
          (finProdFinEquiv.symm cIdx) := by rfl

/-- Every entry of `losChannel` has modulus `‖u.gain‖`. -/
theorem norm_losChannel_apply (mtv mth mrv mrh : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (rIdx : Fin (mrv * mrh)) (cIdx : Fin (mtv * mth)) :
    ‖losChannel mtv mth mrv mrh d wavelength u rIdx cIdx‖ = ‖u.gain‖ := by
  rw [losChannel_apply mtv mth mrv mrh d wavelength u rIdx cIdx, bsLosResponseVec_apply]
  simp only [norm_mul, norm_phaseResponse, mul_one]

/-- User receive array response vector `a_l^k` from scatterer `s`, indexed by
`Fin (mrv * mrh)`, matching Eq. `(5)`. -/
@[nolint defsWithUnderscore]
def scattererRxResponseVec (mrv mrh : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (s : Scatterer) : Fin (mrv * mrh) → ℂ :=
  fun rIdx ↦
    phaseResponse wavelength ‖scattererCoord s - userAntennaCoord d u (finProdFinEquiv.symm rIdx)‖

theorem scattererRxResponseVec_def (mrv mrh : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (s : Scatterer) :
    scattererRxResponseVec mrv mrh d wavelength u s = fun rIdx ↦
      phaseResponse wavelength
        ‖scattererCoord s - userAntennaCoord d u (finProdFinEquiv.symm rIdx)‖ := by rfl

@[simp]
theorem scattererRxResponseVec_apply (mrv mrh : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (s : Scatterer) (rIdx : Fin (mrv * mrh)) :
    scattererRxResponseVec mrv mrh d wavelength u s rIdx =
      phaseResponse wavelength
        ‖scattererCoord s - userAntennaCoord d u (finProdFinEquiv.symm rIdx)‖ := by rfl

/-- BS transmit array response vector `a_l^{BS}` to scatterer `s`, indexed by
`Fin (mtv * mth)`, matching Eq. `(6)`. -/
@[nolint defsWithUnderscore]
def scattererTxResponseVec (mtv mth : ℕ) (d wavelength : ℝ) (s : Scatterer) :
    Fin (mtv * mth) → ℂ :=
  fun cIdx ↦
    phaseResponse wavelength ‖scattererCoord s - bsAntennaCoord d (finProdFinEquiv.symm cIdx)‖

theorem scattererTxResponseVec_def (mtv mth : ℕ) (d wavelength : ℝ) (s : Scatterer) :
    scattererTxResponseVec mtv mth d wavelength s = fun cIdx ↦
      phaseResponse wavelength
        ‖scattererCoord s - bsAntennaCoord d (finProdFinEquiv.symm cIdx)‖ := by rfl

@[simp]
theorem scattererTxResponseVec_apply (mtv mth : ℕ) (d wavelength : ℝ) (s : Scatterer)
    (cIdx : Fin (mtv * mth)) :
    scattererTxResponseVec mtv mth d wavelength s cIdx =
      phaseResponse wavelength
        ‖scattererCoord s - bsAntennaCoord d (finProdFinEquiv.symm cIdx)‖ := by rfl

/-- Near-field NLoS multipath channel matrix `H_k^{NLoS}` across `L` scatterers, Eq. `(4)`. -/
@[nolint defsWithUnderscore]
def nlosChannel (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (scatterers : Fin L → Scatterer) : Matrix (Fin (mrv * mrh)) (Fin (mtv * mth)) ℂ :=
  ∑ l : Fin L,
    (scatterers l).gain •
      Matrix.vecMulVec
        (scattererRxResponseVec mrv mrh d wavelength u (scatterers l))
        (scattererTxResponseVec mtv mth d wavelength (scatterers l))

theorem nlosChannel_def (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (scatterers : Fin L → Scatterer) :
    nlosChannel mtv mth mrv mrh L d wavelength u scatterers =
      ∑ l : Fin L,
        (scatterers l).gain •
          Matrix.vecMulVec
            (scattererRxResponseVec mrv mrh d wavelength u (scatterers l))
            (scattererTxResponseVec mtv mth d wavelength (scatterers l)) := by rfl

private lemma rank_add_le_matrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hsup : Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range A.mulVecLin) +
        Module.finrank ℂ (LinearMap.range B.mulVecLin) := by
    linarith [Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)]
  exact (Submodule.finrank_mono hsub).trans hsup

private lemma rank_sum_le_matrix {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (rank_add_le_matrix _ _).trans (Nat.add_le_add_left ih _)

private lemma rank_smul_le_matrix {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Rank of `nlosChannel` is at most the number of scatterers `L`. -/
theorem rank_nlosChannel_le (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (scatterers : Fin L → Scatterer) :
    Matrix.rank (nlosChannel mtv mth mrv mrh L d wavelength u scatterers) ≤ L := by
  classical
  rw [nlosChannel_def]
  calc Matrix.rank (∑ l : Fin L, (scatterers l).gain •
          Matrix.vecMulVec
            (scattererRxResponseVec mrv mrh d wavelength u (scatterers l))
            (scattererTxResponseVec mtv mth d wavelength (scatterers l)))
      ≤ ∑ l : Fin L, Matrix.rank ((scatterers l).gain •
          Matrix.vecMulVec
            (scattererRxResponseVec mrv mrh d wavelength u (scatterers l))
            (scattererTxResponseVec mtv mth d wavelength (scatterers l))) :=
          rank_sum_le_matrix _ _
    _ ≤ ∑ _l : Fin L, 1 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          exact (rank_smul_le_matrix _ _).trans (Matrix.rank_vecMulVec_le _ _)
    _ = L := by simp

/-- Total near-field MIMO channel `H_k = H_k^{LoS} + H_k^{NLoS}`, matching Eq. `(7)`. -/
@[nolint defsWithUnderscore]
def nearFieldChannel (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (scatterers : Fin L → Scatterer) : Matrix (Fin (mrv * mrh)) (Fin (mtv * mth)) ℂ :=
  losChannel mtv mth mrv mrh d wavelength u +
    nlosChannel mtv mth mrv mrh L d wavelength u scatterers

theorem nearFieldChannel_def (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (scatterers : Fin L → Scatterer) :
    nearFieldChannel mtv mth mrv mrh L d wavelength u scatterers =
      losChannel mtv mth mrv mrh d wavelength u +
        nlosChannel mtv mth mrv mrh L d wavelength u scatterers := by rfl

end NearFieldChannel

/-! ### 3. Far-Field Planar-Wave Baseline and Near-Field Effective DoF -/

section FarFieldAndDoF

/-- Planar-wave far-field UPA steering vector at angle `(θ, φ)` with spacing `d`. -/
@[nolint defsWithUnderscore]
def farFieldResponseVec (mv mh : ℕ) (d wavelength θ φ : ℝ) : Fin (mv * mh) → ℂ :=
  fun idx ↦
    let mn := finProdFinEquiv.symm idx
    let proj := (mn.1 : ℝ) * d * Real.sin θ * Real.sin φ + (mn.2 : ℝ) * d * Real.cos φ
    phaseResponse wavelength proj

theorem farFieldResponseVec_def (mv mh : ℕ) (d wavelength θ φ : ℝ) :
    farFieldResponseVec mv mh d wavelength θ φ = fun idx ↦
      let mn := finProdFinEquiv.symm idx
      let proj := (mn.1 : ℝ) * d * Real.sin θ * Real.sin φ + (mn.2 : ℝ) * d * Real.cos φ
      phaseResponse wavelength proj := by rfl

/-- Far-field multipath channel matrix with 1 rank-one LoS path plus `L` rank-one scatterers,
matching the far-field baseline in Section 5 (`L581–583`). -/
@[nolint defsWithUnderscore]
def farFieldChannel (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (scatterers : Fin L → Scatterer) : Matrix (Fin (mrv * mrh)) (Fin (mtv * mth)) ℂ :=
  u.gain • Matrix.vecMulVec
      (farFieldResponseVec mrv mrh d wavelength u.azimuth u.elevation)
      (farFieldResponseVec mtv mth d wavelength u.azimuth u.elevation) +
    ∑ l : Fin L,
      (scatterers l).gain •
        Matrix.vecMulVec
          (farFieldResponseVec mrv mrh d wavelength
            (scatterers l).azimuth (scatterers l).elevation)
          (farFieldResponseVec mtv mth d wavelength
            (scatterers l).azimuth (scatterers l).elevation)

theorem farFieldChannel_def (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ) (u : UserLocation)
    (scatterers : Fin L → Scatterer) :
    farFieldChannel mtv mth mrv mrh L d wavelength u scatterers =
      u.gain • Matrix.vecMulVec
          (farFieldResponseVec mrv mrh d wavelength u.azimuth u.elevation)
          (farFieldResponseVec mtv mth d wavelength u.azimuth u.elevation) +
        ∑ l : Fin L,
          (scatterers l).gain •
            Matrix.vecMulVec
              (farFieldResponseVec mrv mrh d wavelength
                (scatterers l).azimuth (scatterers l).elevation)
              (farFieldResponseVec mtv mth d wavelength
                (scatterers l).azimuth (scatterers l).elevation) := by rfl

/-- Maximal DoF `1 + L` of the far-field channel (`1` LoS mode + `L` scatterers), matching the
Remark (`L218–222`). -/
@[nolint defsWithUnderscore]
def farFieldLoSDoF (L : ℕ) : ℕ := 1 + L

theorem farFieldLoSDoF_def (L : ℕ) : farFieldLoSDoF L = 1 + L := by rfl

/-- In the far-field planar-wave model with `L` scatterers, the channel matrix rank is at most
`1 + L = farFieldLoSDoF L`, independent of user distance `r_k`. -/
theorem rank_farFieldChannel_le (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ)
    (u : UserLocation) (scatterers : Fin L → Scatterer) :
    Matrix.rank (farFieldChannel mtv mth mrv mrh L d wavelength u scatterers) ≤
      farFieldLoSDoF L := by
  classical
  rw [farFieldChannel_def, farFieldLoSDoF_def]
  refine (rank_add_le_matrix _ _).trans ?_
  have h1 : Matrix.rank (u.gain • Matrix.vecMulVec
      (farFieldResponseVec mrv mrh d wavelength u.azimuth u.elevation)
      (farFieldResponseVec mtv mth d wavelength u.azimuth u.elevation)) ≤ 1 :=
    (rank_smul_le_matrix _ _).trans (Matrix.rank_vecMulVec_le _ _)
  have h2 : Matrix.rank (∑ l : Fin L, (scatterers l).gain •
      Matrix.vecMulVec
        (farFieldResponseVec mrv mrh d wavelength
          (scatterers l).azimuth (scatterers l).elevation)
        (farFieldResponseVec mtv mth d wavelength
          (scatterers l).azimuth (scatterers l).elevation)) ≤ L := by
    refine (rank_sum_le_matrix _ _).trans ?_
    calc ∑ l : Fin L, Matrix.rank ((scatterers l).gain •
            Matrix.vecMulVec
              (farFieldResponseVec mrv mrh d wavelength
                (scatterers l).azimuth (scatterers l).elevation)
              (farFieldResponseVec mtv mth d wavelength
                (scatterers l).azimuth (scatterers l).elevation))
        ≤ ∑ _l : Fin L, 1 :=
          Finset.sum_le_sum fun _ _ ↦
            (rank_smul_le_matrix _ _).trans (Matrix.rank_vecMulVec_le _ _)
      _ = L := by simp
  exact add_le_add h1 h2

/-- Near-field distance-dependent spatial degrees-of-freedom formula from the Remark (`L220–221`):
`min { 2(M_{t,v}-1)(M_{t,h}-1)(M_{r,v}-1)(M_{r,h}-1) d^4 / (λ r_k)^2 + L, M_r + L, M_t + L }`. -/
@[nolint defsWithUnderscore]
def nearFieldDoF (mtv mth mrv mrh L : ℕ) (d wavelength r : ℝ) : ℝ :=
  min
    (2 * ((mtv - 1 : ℕ) : ℝ) * ((mth - 1 : ℕ) : ℝ) *
      ((mrv - 1 : ℕ) : ℝ) * ((mrh - 1 : ℕ) : ℝ) * d ^ 4 / (wavelength * r) ^ 2 + (L : ℝ))
    (min ((mrv * mrh + L : ℕ) : ℝ) ((mtv * mth + L : ℕ) : ℝ))

theorem nearFieldDoF_def (mtv mth mrv mrh L : ℕ) (d wavelength r : ℝ) :
    nearFieldDoF mtv mth mrv mrh L d wavelength r =
      min
        (2 * ((mtv - 1 : ℕ) : ℝ) * ((mth - 1 : ℕ) : ℝ) *
          ((mrv - 1 : ℕ) : ℝ) * ((mrh - 1 : ℕ) : ℝ) * d ^ 4 / (wavelength * r) ^ 2 + (L : ℝ))
        (min ((mrv * mrh + L : ℕ) : ℝ) ((mtv * mth + L : ℕ) : ℝ)) := by rfl

/-- The near-field DoF is always bounded above by `M_r + L` and `M_t + L`. -/
theorem nearFieldDoF_le_antennas_add_scatterers (mtv mth mrv mrh L : ℕ)
    (d wavelength r : ℝ) :
    nearFieldDoF mtv mth mrv mrh L d wavelength r ≤ ((mrv * mrh + L : ℕ) : ℝ) ∧
      nearFieldDoF mtv mth mrv mrh L d wavelength r ≤ ((mtv * mth + L : ℕ) : ℝ) :=
  ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The near-field DoF is nonincreasing in user distance `r` for `0 < r`. -/
theorem nearFieldDoF_antitone_dist (mtv mth mrv mrh L : ℕ) (d wavelength : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂) :
    nearFieldDoF mtv mth mrv mrh L d wavelength r₂ ≤
      nearFieldDoF mtv mth mrv mrh L d wavelength r₁ := by
  rw [nearFieldDoF_def, nearFieldDoF_def]
  refine min_le_min (add_le_add ?_ le_rfl) le_rfl
  have hnum : 0 ≤ 2 * ((mtv - 1 : ℕ) : ℝ) * ((mth - 1 : ℕ) : ℝ) *
      ((mrv - 1 : ℕ) : ℝ) * ((mrh - 1 : ℕ) : ℝ) * d ^ 4 := by positivity
  by_cases hw : wavelength = 0
  · subst hw; simp
  · have hwsq : 0 < wavelength ^ 2 := sq_pos_of_ne_zero hw
    have hr₂ : 0 < r₂ := hr₁.trans_le hrr
    have hden1 : 0 < (wavelength * r₁) ^ 2 := by positivity
    have hden_le : (wavelength * r₁) ^ 2 ≤ (wavelength * r₂) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hrr) hwsq.le
    exact div_le_div_of_nonneg_left hnum hden1 hden_le

/-- For physical UPA dimensions `1 ≤ mtv, mth, mrv, mrh`, the `ℕ`-cast `(mtv - 1 : ℕ)` in
`nearFieldDoF` agrees identically with real subtraction `(mtv : ℝ) - 1`. -/
theorem nearFieldDoF_eq_of_pos {mtv mth mrv mrh : ℕ} (L : ℕ) (d wavelength r : ℝ)
    (hmtv : 1 ≤ mtv) (hmth : 1 ≤ mth) (hmrv : 1 ≤ mrv) (hmrh : 1 ≤ mrh) :
    nearFieldDoF mtv mth mrv mrh L d wavelength r =
      min
        (2 * ((mtv : ℝ) - 1) * ((mth : ℝ) - 1) *
          ((mrv : ℝ) - 1) * ((mrh : ℝ) - 1) * d ^ 4 / (wavelength * r) ^ 2 + (L : ℝ))
        (min ((mrv * mrh + L : ℕ) : ℝ) ((mtv * mth + L : ℕ) : ℝ)) := by
  rw [nearFieldDoF_def, Nat.cast_sub hmtv, Nat.cast_sub hmth, Nat.cast_sub hmrv,
    Nat.cast_sub hmrh]
  simp only [Nat.cast_one]

end FarFieldAndDoF

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete near-field channel witness with a `2 × 2` BS UPA (`M_t = 4`), `2 × 1` user UPA
(`M_r = 2`), and `L = 1` scatterer at distance `10 < 18 = rayleighDistance 2 1 1`. -/
theorem nearFieldChannel_witness :
    let u : UserLocation := ⟨10, 0, Real.pi / 2, 1⟩
    let s : Fin 1 → Scatterer := fun _ ↦ ⟨5, 0, Real.pi / 2, 1⟩
    let H := nearFieldChannel 2 2 2 1 1 0.5 1 u s
    u.dist < rayleighDistance 2 1 1 ∧
      farFieldLoSDoF 1 = 2 ∧
      Matrix.rank (farFieldChannel 2 2 2 1 1 0.5 1 u s) ≤ 2 ∧
      H 0 0 ≠ 0 := by
  dsimp only
  let u : UserLocation := ⟨10, 0, Real.pi / 2, 1⟩
  let s : Fin 1 → Scatterer := fun _ ↦ ⟨5, 0, Real.pi / 2, 1⟩
  have hray : u.dist < rayleighDistance 2 1 1 := by
    rw [rayleighDistance_def]; norm_num [u]
  have hdof : farFieldLoSDoF 1 = 2 := by rfl
  have hrank := rank_farFieldChannel_le 2 2 2 1 1 0.5 1 u s
  refine ⟨hray, hdof, by simpa only [hdof] using hrank, ?_⟩
  have hbs0 : bsAntennaCoord (mtv := 2) (mth := 2) 0.5 (0, 0) = point3D 0 0 0 := by
    ext i; fin_cases i <;> simp [bsAntennaCoord]
  have hus0 : userAntennaCoord (mrv := 2) (mrh := 1) 0.5 u (0, 0) = point3D 10 0 0 := by
    ext i; fin_cases i <;> simp [userAntennaCoord, u]
  have hsc0 : scattererCoord (s 0) = point3D 5 0 0 := by
    ext i; fin_cases i <;> simp [scattererCoord, s]
  have hd_u : ‖userAntennaCoord (mrv := 2) (mrh := 1) 0.5 u (0, 0) -
      bsAntennaCoord (mtv := 2) (mth := 2) 0.5 (0, 0)‖ = 10 := by
    rw [hus0, hbs0, point3D_sub]
    have hsub : point3D (10 - 0) (0 - 0) (0 - 0) = point3D 10 0 0 := by
      ext i; fin_cases i <;> norm_num
    rw [hsub, ← Real.sqrt_sq (norm_nonneg (point3D 10 0 0)), norm_sq_point3D]
    rw [show ((10 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_su : ‖scattererCoord (s 0) -
      userAntennaCoord (mrv := 2) (mrh := 1) 0.5 u (0, 0)‖ = 5 := by
    rw [hsc0, hus0, point3D_sub]
    have hsub : point3D (5 - 10) (0 - 0) (0 - 0) = point3D (-5) 0 0 := by
      ext i; fin_cases i <;> norm_num
    rw [hsub, ← Real.sqrt_sq (norm_nonneg (point3D (-5) 0 0)), norm_sq_point3D]
    rw [show ((-5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_sb : ‖scattererCoord (s 0) -
      bsAntennaCoord (mtv := 2) (mth := 2) 0.5 (0, 0)‖ = 5 := by
    rw [hsc0, hbs0, point3D_sub]
    have hsub : point3D (5 - 0) (0 - 0) (0 - 0) = point3D 5 0 0 := by
      ext i; fin_cases i <;> norm_num
    rw [hsub, ← Real.sqrt_sq (norm_nonneg (point3D 5 0 0)), norm_sq_point3D]
    rw [show ((5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hphase5 : phaseResponse 1 5 = 1 := by
    rw [phaseResponse_def]
    have harg : -Complex.I * ((2 * Real.pi / 1 * 5 : ℝ) : ℂ) =
        ((-5 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hphase10 : phaseResponse 1 10 = 1 := by
    rw [phaseResponse_def]
    have harg : -Complex.I * ((2 * Real.pi / 1 * 10 : ℝ) : ℂ) =
        ((-10 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hzero : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := by rfl
  have hzero2 : finProdFinEquiv.symm (0 : Fin (2 * 1)) = (0, 0) := by rfl
  have hH00 : nearFieldChannel 2 2 2 1 1 0.5 1 u s 0 0 = 2 := by
    rw [nearFieldChannel_def, Matrix.add_apply, losChannel_apply, bsLosResponseVec_apply,
      nlosChannel_def, Matrix.sum_apply, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.vecMulVec_apply, scattererRxResponseVec_apply, scattererTxResponseVec_apply,
      hzero, hzero2, hd_u, hd_su, hd_sb, hphase5, hphase10]
    simp [u, s]; norm_num
  rw [hH00]
  exact two_ne_zero

end Witness

end Papers.arxiv_2312_15757
