module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilun Li, "Dynamics and Probability in the
   Toss of a Coin with Symmetric Inhomogeneous Density", arXiv:2310.02662,
   https://arxiv.org/abs/2310.02662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.Dynamics.RigidBody.EulerEquations
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.Dynamics.RigidBody.InertiaTensor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rigid-Body Kinematics and Euler–Poinsot Equations of a Non-Uniform Coin

Formalization of Section 2 and Section 3.1 of Shilun Li, *"Dynamics and Probability in the Toss of
a Coin with Symmetric Inhomogeneous Density"* (`arXiv:2310.02662v1`), under standard Lean axioms,
built on `PaperLib.Dynamics.RigidBody`.

## Mathematical overview

1. **Coin inertia regimes and particle realizations**: principal moments `CoinInertia` (`Ix`, `Iy`,
   `Iz`), physical positivity `CoinInertia.IsPhysical`, symmetric inhomogeneous coins
   `CoinInertia.IsNonUniform` ($0 < I_x < I_y < I_z$), homogeneous axisymmetric coins
   `CoinInertia.IsUniform` ($0 < I_x = I_y < I_z$), the American half-dollar benchmark
   `americanHalfDollar`, and explicit centroid-centered 3D and planar particle realizations via
   `Dynamics.inertiaTensor`.
2. **Coordinate frames and $\mathrm{SO}(3)$ rotation matrices**: spherical unit angular-momentum
   vectors `unitAngMomRef` and `unitAngMomBody`, the proper $Z$–$X$–$Z$ Euler matrix `eulerMatrix`
   identified with `Dynamics.eulerZXZ`, the reference-to-intermediate rotation `rotMatrixA1`, the
   intermediate-to-body rotation `rotMatrixA2`, their dual Euler parameterizations, and the
   orthonormal intermediate basis identities.
3. **Euler–Poinsot and Euler-angle equations**: body-frame angular-momentum equations
   `IsBodyAngMomSolution`, rotational kinetic energy `rotEnergy`, Euler-angle dynamic equations
   `IsEulerAngleSolution`, and exact identification of `coinAttitude α β (φ t) (θ t) (ψ t)` as a
   torque-free $\mathrm{SO}(3)$ rigid-body motion conserving `angMomRef normL α β`.

## Main declarations

- **Inertia & realizations**: `CoinInertia`, `CoinInertia.IsPhysical`, `CoinInertia.IsNonUniform`,
  `CoinInertia.IsUniform`, `americanHalfDollar`, `isNonUniform_americanHalfDollar`,
  `exists_centroid_particles_inertiaTensor_eq`, `exists_planar_particles_inertiaTensor_eq`,
  `exists_particles_inertiaTensor_americanHalfDollar`.
- **Frames & rotations**: `unitAngMomRef`, `angMomRef`, `unitAngMomBody`, `eulerMatrix`,
  `eulerMatrix_eq_eulerZXZ`, `rotMatrixA1`, `rotMatrixA2`, `coinAttitude`.
- **Euler–Poinsot & Euler-angle dynamics**: `IsBodyAngMomSolution`, `IsLiteralEq8Solution`,
  `rotEnergy`, `IsEulerAngleSolution`, `IsEulerAngleSolution.isBodyAngMomSolution`,
  `IsEulerAngleSolution.rotEnergy_const`, `IsEulerAngleSolution.attitude_rigidBody_motion`.

## Source correspondence

- Section 2 (`\label{sec::2}`):
  - `\label{lr}` (Eq. (1)): `unitAngMomRef`, `angMomRef`.
  - `\label{lb}` (Eq. (2)): `unitAngMomBody`.
  - `\label{Amatrix}` (Eq. (3)): `eulerMatrix`, `eulerMatrix_eq_eulerZXZ`.
  - Lines 147, 190–198 & `\label{A1 matrix}` (Eqs. (5)–(6)): `rotMatrixA1`,
    `transpose_rotMatrixA1_mulVec_e2`, `rotMatrixA1_mulVec_e2`,
    `eulerMatrix_add_pi_div_two_eq_rotMatrixA1`, `eulerMatrix_sub_pi_div_two_eq_rotMatrixA1`,
    `rotMatrixA1_cross_e2_e0`.
  - Lines 209–226 & `\label{A2 matrix}` (Eq. (7)): `rotMatrixA2`,
    `eulerMatrix_add_pi_div_two_eq_rotMatrixA2`, `eulerMatrix_sub_pi_div_two_eq_rotMatrixA2`,
    `transpose_rotMatrixA2_mulVec_e2`.
- Section 3.1 (`\label{sec::normal vec}`):
  - `\label{dynamic_equation_L}` (Eq. (8)): `IsBodyAngMomSolution` (repaired),
    `IsLiteralEq8Solution` (literal).
  - `\label{dynamic_euqation_angles}` (Eq. (9)): `IsEulerAngleSolution`,
    `IsEulerAngleSolution.isBodyAngMomSolution`, `IsEulerAngleSolution.attitude_rigidBody_motion`.
  - `\label{energy_sphere}` (Eq. (10)): `rotEnergy`, `IsBodyAngMomSolution.rotEnergy_const`,
    `IsEulerAngleSolution.rotEnergy_const`.

## Formalization notes

1. **Section 3.1, Eq. (8) (`\label{dynamic_equation_L}`, line 234)**: the first component of the
   body-frame Euler–Poinsot equation is printed as
   $\frac{\mathrm{d}}{\mathrm{d}t} L_x^b = (I_z^{-1} - I_y^{-1}) L_x^b L_z^b$ instead of
   $(I_z^{-1} - I_y^{-1}) L_y^b L_z^b$. `IsBodyAngMomSolution` formalizes the standard
   $(I_z^{-1} - I_y^{-1}) L_y^b L_z^b$ system consistent with Eq. (9) and
   `Dynamics.IsPrincipalEulerSolution` (see `EulerAngles.lean` for the explicit counterexample).
2. **Section 2, line 147**: the prose writes $\bm{\varepsilon}_2 = \bm{n} \times
   \bm{\varepsilon}_1$ whereas Eq. (6) uses the time-independent orthonormal vector
   $\bm{\varepsilon}_2 = \bm{l} \times \bm{\varepsilon}_1$ (`rotMatrixA1_cross_e2_e0`).
-/

@[expose] public section

namespace Papers.arxiv_2310_02662

open Matrix
open scoped Matrix

/-! ### 1. Coin Inertia Parameters, Regimes, and Particle Realizations -/

/-- Principal moments of inertia $(I_x, I_y, I_z)$ of a coin in its centroid principal-axis body
frame. -/
@[ext]
structure CoinInertia where
  /-- Principal moment of inertia $I_x$ about the first in-plane body axis $\bm{e}_1$. -/
  Ix : ℝ
  /-- Principal moment of inertia $I_y$ about the second in-plane body axis $\bm{e}_2$. -/
  Iy : ℝ
  /-- Principal moment of inertia $I_z$ about the normal axis $\bm{n}$ to heads. -/
  Iz : ℝ

/-- Principal moments packaged as a vector `Fin 3 → ℝ`. -/
def CoinInertia.vec (c : CoinInertia) : Fin 3 → ℝ :=
  ![c.Ix, c.Iy, c.Iz]

theorem CoinInertia.vec_def (c : CoinInertia) : c.vec = ![c.Ix, c.Iy, c.Iz] := rfl

@[simp, grind =]
theorem CoinInertia.vec_zero (c : CoinInertia) : c.vec 0 = c.Ix := rfl

@[simp, grind =]
theorem CoinInertia.vec_one (c : CoinInertia) : c.vec 1 = c.Iy := rfl

@[simp, grind =]
theorem CoinInertia.vec_two (c : CoinInertia) : c.vec 2 = c.Iz := rfl

/-- Diagonal $3 \times 3$ inertia matrix $\mathrm{diag}(I_x, I_y, I_z)$ in the body frame. -/
def CoinInertia.diagMat (c : CoinInertia) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal c.vec

theorem CoinInertia.diagMat_def (c : CoinInertia) : c.diagMat = Matrix.diagonal c.vec := rfl

@[simp, grind =]
theorem CoinInertia.diagMat_apply (c : CoinInertia) (i j : Fin 3) :
    c.diagMat i j = Matrix.diagonal c.vec i j := rfl

/-- Strictly positive principal moments $0 < I_x, I_y, I_z$. -/
def CoinInertia.IsPhysical (c : CoinInertia) : Prop :=
  0 < c.Ix ∧ 0 < c.Iy ∧ 0 < c.Iz

theorem CoinInertia.isPhysical_def (c : CoinInertia) :
    c.IsPhysical = (0 < c.Ix ∧ 0 < c.Iy ∧ 0 < c.Iz) := rfl

@[simp, grind =]
theorem CoinInertia.isPhysical_iff (c : CoinInertia) :
    c.IsPhysical ↔ 0 < c.Ix ∧ 0 < c.Iy ∧ 0 < c.Iz := Iff.rfl

/-- Standing regime for a non-uniform (symmetric inhomogeneous) coin: $0 < I_x < I_y < I_z$. -/
def CoinInertia.IsNonUniform (c : CoinInertia) : Prop :=
  0 < c.Ix ∧ c.Ix < c.Iy ∧ c.Iy < c.Iz

theorem CoinInertia.isNonUniform_def (c : CoinInertia) :
    c.IsNonUniform = (0 < c.Ix ∧ c.Ix < c.Iy ∧ c.Iy < c.Iz) := rfl

@[simp, grind =]
theorem CoinInertia.isNonUniform_iff (c : CoinInertia) :
    c.IsNonUniform ↔ 0 < c.Ix ∧ c.Ix < c.Iy ∧ c.Iy < c.Iz := Iff.rfl

/-- Every non-uniform coin has strictly positive principal moments. -/
theorem CoinInertia.IsNonUniform.isPhysical {c : CoinInertia} (hc : c.IsNonUniform) :
    c.IsPhysical :=
  ⟨hc.1, hc.1.trans hc.2.1, (hc.1.trans hc.2.1).trans hc.2.2⟩

/-- For a non-uniform coin, $0 < I_z^{-1} < I_y^{-1}$. -/
theorem CoinInertia.IsNonUniform.inv_iz_lt_inv_iy {c : CoinInertia} (hc : c.IsNonUniform) :
    c.Iz⁻¹ < c.Iy⁻¹ :=
  inv_strictAnti₀ (hc.1.trans hc.2.1) hc.2.2

/-- For a non-uniform coin, $I_y^{-1} < I_x^{-1}$. -/
theorem CoinInertia.IsNonUniform.inv_iy_lt_inv_ix {c : CoinInertia} (hc : c.IsNonUniform) :
    c.Iy⁻¹ < c.Ix⁻¹ :=
  inv_strictAnti₀ hc.1 hc.2.1

/-- Positivity of $I_x^{-1} - I_y^{-1}$ for a non-uniform coin. -/
theorem CoinInertia.IsNonUniform.inv_ix_sub_inv_iy_pos {c : CoinInertia} (hc : c.IsNonUniform) :
    0 < c.Ix⁻¹ - c.Iy⁻¹ :=
  sub_pos.mpr hc.inv_iy_lt_inv_ix

/-- Positivity of $I_y^{-1} - I_z^{-1}$ for a non-uniform coin. -/
theorem CoinInertia.IsNonUniform.inv_iy_sub_inv_iz_pos {c : CoinInertia} (hc : c.IsNonUniform) :
    0 < c.Iy⁻¹ - c.Iz⁻¹ :=
  sub_pos.mpr hc.inv_iz_lt_inv_iy

/-- Positivity of $I_x^{-1} - I_z^{-1}$ for a non-uniform coin. -/
theorem CoinInertia.IsNonUniform.inv_ix_sub_inv_iz_pos {c : CoinInertia} (hc : c.IsNonUniform) :
    0 < c.Ix⁻¹ - c.Iz⁻¹ :=
  sub_pos.mpr (hc.inv_iz_lt_inv_iy.trans hc.inv_iy_lt_inv_ix)

/-- Standing regime for a uniform (axisymmetric homogeneous) coin: $0 < I_x = I_y < I_z$. -/
def CoinInertia.IsUniform (c : CoinInertia) : Prop :=
  0 < c.Ix ∧ c.Ix = c.Iy ∧ c.Iy < c.Iz

theorem CoinInertia.isUniform_def (c : CoinInertia) :
    c.IsUniform = (0 < c.Ix ∧ c.Ix = c.Iy ∧ c.Iy < c.Iz) := rfl

@[simp, grind =]
theorem CoinInertia.isUniform_iff (c : CoinInertia) :
    c.IsUniform ↔ 0 < c.Ix ∧ c.Ix = c.Iy ∧ c.Iy < c.Iz := Iff.rfl

/-- Every uniform coin has strictly positive principal moments. -/
theorem CoinInertia.IsUniform.isPhysical {c : CoinInertia} (hc : c.IsUniform) :
    c.IsPhysical := by
  refine ⟨hc.1, ?_, ?_⟩
  · linarith [hc.1, hc.2.1]
  · linarith [hc.1, hc.2.1, hc.2.2]

/-- Principal moments $(6.68, 7.35, 13.24)$ (in $\mathrm{g}\cdot\mathrm{cm}^2$) of the perturbed
American half-dollar benchmark. -/
def americanHalfDollar : CoinInertia :=
  ⟨6.68, 7.35, 13.24⟩

theorem americanHalfDollar_def : americanHalfDollar = ⟨6.68, 7.35, 13.24⟩ := rfl

@[simp, grind =]
theorem americanHalfDollar_ix : americanHalfDollar.Ix = 6.68 := rfl

@[simp, grind =]
theorem americanHalfDollar_iy : americanHalfDollar.Iy = 7.35 := rfl

@[simp, grind =]
theorem americanHalfDollar_iz : americanHalfDollar.Iz = 13.24 := rfl

/-- The perturbed American half-dollar satisfies `CoinInertia.IsNonUniform`. -/
theorem isNonUniform_americanHalfDollar : americanHalfDollar.IsNonUniform := by
  rw [CoinInertia.isNonUniform_iff]
  norm_num

/-- The perturbed American half-dollar satisfies the strict 3D principal-moment triangle inequality
$I_z < I_x + I_y$. -/
theorem americanHalfDollar_triangle :
    americanHalfDollar.Iz < americanHalfDollar.Ix + americanHalfDollar.Iy := by
  norm_num

/-- Every `c : CoinInertia` satisfying the strict principal-moment triangle inequalities is realized
as `Dynamics.inertiaTensor m q` of a symmetric six-particle positive-mass configuration centered at
the origin ($\sum_i m_i \bm{q}_i = 0$). -/
theorem exists_centroid_particles_inertiaTensor_eq {c : CoinInertia}
    (hx : c.Ix < c.Iy + c.Iz) (hy : c.Iy < c.Ix + c.Iz) (hz : c.Iz < c.Ix + c.Iy) :
    ∃ (m : Fin 6 → ℝ) (q : Fin 6 → Fin 3 → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, q (i + 3) = -q i) ∧ (∑ i, m i • q i = 0) ∧
        Dynamics.inertiaTensor m q = c.diagMat := by
  let mx : ℝ := (c.Iy + c.Iz - c.Ix) / 4
  let my : ℝ := (c.Ix + c.Iz - c.Iy) / 4
  let mz : ℝ := (c.Ix + c.Iy - c.Iz) / 4
  let m : Fin 6 → ℝ := ![mx, my, mz, mx, my, mz]
  let q : Fin 6 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
  refine ⟨m, q, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [m, mx, my, mz] <;> linarith
  · intro i
    fin_cases i <;> ext k <;> fin_cases k <;> simp [q]
  · ext k
    fin_cases k <;> simp [Fin.sum_univ_six, m, q]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Dynamics.inertiaTensor_apply, CoinInertia.diagMat_apply, Fin.sum_univ_six,
        dotProduct, Fin.sum_univ_three, m, q, mx, my, mz] <;>
      ring

/-- Every thin planar coin (`0 < c.Ix`, `0 < c.Iy`, `c.Iz = c.Ix + c.Iy`) is realized as
`Dynamics.inertiaTensor m q` of a symmetric four-particle planar configuration (`q i 2 = 0`)
centered at the origin. -/
theorem exists_planar_particles_inertiaTensor_eq {c : CoinInertia}
    (hx : 0 < c.Ix) (hy : 0 < c.Iy) (hz : c.Iz = c.Ix + c.Iy) :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → Fin 3 → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, q i 2 = 0) ∧ (∑ i, m i • q i = 0) ∧
        Dynamics.inertiaTensor m q = c.diagMat := by
  let m : Fin 4 → ℝ := ![c.Iy / 2, c.Ix / 2, c.Iy / 2, c.Ix / 2]
  let q : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]]
  refine ⟨m, q, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [m] <;> linarith
  · intro i
    fin_cases i <;> rfl
  · ext k
    fin_cases k <;> simp [Fin.sum_univ_four, m, q]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Dynamics.inertiaTensor_apply, CoinInertia.diagMat_apply, Fin.sum_univ_four,
        dotProduct, Fin.sum_univ_three, m, q, hz]
    ring

/-- Concrete realization of `americanHalfDollar` as `Dynamics.inertiaTensor` of a symmetric
six-particle positive-mass 3D body centered at the origin. -/
theorem exists_particles_inertiaTensor_americanHalfDollar :
    ∃ (m : Fin 6 → ℝ) (q : Fin 6 → Fin 3 → ℝ),
      (∀ i, 0 < m i) ∧ (∑ i, m i • q i = 0) ∧
        Dynamics.inertiaTensor m q = americanHalfDollar.diagMat := by
  obtain ⟨m, q, hm, _, hcent, hI⟩ :=
    exists_centroid_particles_inertiaTensor_eq (c := americanHalfDollar)
      (by norm_num) (by norm_num) americanHalfDollar_triangle
  exact ⟨m, q, hm, hcent, hI⟩

/-! ### 2. Coordinate Systems, Spherical Unit Momentum, and Rotation Matrices -/

/-- Reference-frame unit angular-momentum vector
$\bm{l}^r = (\cos\alpha\sin\beta, \sin\alpha\sin\beta, \cos\beta)^\top$ in spherical angles
$(\alpha, \beta)$. -/
noncomputable def unitAngMomRef (α β : ℝ) : Fin 3 → ℝ :=
  ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β]

theorem unitAngMomRef_def (α β : ℝ) :
    unitAngMomRef α β = ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β] := rfl

@[simp, grind =]
theorem unitAngMomRef_zero (α β : ℝ) : unitAngMomRef α β 0 = Real.cos α * Real.sin β := rfl

@[simp, grind =]
theorem unitAngMomRef_one (α β : ℝ) : unitAngMomRef α β 1 = Real.sin α * Real.sin β := rfl

@[simp, grind =]
theorem unitAngMomRef_two (α β : ℝ) : unitAngMomRef α β 2 = Real.cos β := rfl

/-- `unitAngMomRef α β` has Euclidean norm squared equal to $1$. -/
@[simp]
theorem unitAngMomRef_dot_self (α β : ℝ) : unitAngMomRef α β ⬝ᵥ unitAngMomRef α β = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, unitAngMomRef_zero, unitAngMomRef_one,
    unitAngMomRef_two]
  calc
    Real.cos α * Real.sin β * (Real.cos α * Real.sin β) +
        Real.sin α * Real.sin β * (Real.sin α * Real.sin β) + Real.cos β * Real.cos β =
      (Real.cos α ^ 2 + Real.sin α ^ 2) * Real.sin β ^ 2 + Real.cos β ^ 2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_mul, Real.sin_sq_add_cos_sq]

/-- Conserved reference-frame angular-momentum vector $\bm{L}^r = \|\bm{L}\|\,\bm{l}^r$. -/
noncomputable def angMomRef (normL α β : ℝ) : Fin 3 → ℝ :=
  normL • unitAngMomRef α β

theorem angMomRef_def (normL α β : ℝ) : angMomRef normL α β = normL • unitAngMomRef α β := rfl

@[simp, grind =]
theorem angMomRef_apply (normL α β : ℝ) (i : Fin 3) :
    angMomRef normL α β i = normL * unitAngMomRef α β i := rfl

/-- Squared Euclidean norm of `angMomRef normL α β`. -/
@[simp]
theorem angMomRef_dot_self (normL α β : ℝ) :
    angMomRef normL α β ⬝ᵥ angMomRef normL α β = normL ^ 2 := by
  rw [angMomRef_def, smul_dotProduct, dotProduct_smul, unitAngMomRef_dot_self, smul_eq_mul,
    smul_eq_mul, mul_one, sq]

/-- Body-frame unit angular-momentum vector
$\bm{l}^b = (\cos\varphi\sin\theta, \sin\varphi\sin\theta, \cos\theta)^\top$ in spherical angles
$(\varphi, \theta)$. -/
noncomputable def unitAngMomBody (φ θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ]

theorem unitAngMomBody_def (φ θ : ℝ) :
    unitAngMomBody φ θ = ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] := rfl

@[simp, grind =]
theorem unitAngMomBody_zero (φ θ : ℝ) : unitAngMomBody φ θ 0 = Real.cos φ * Real.sin θ := rfl

@[simp, grind =]
theorem unitAngMomBody_one (φ θ : ℝ) : unitAngMomBody φ θ 1 = Real.sin φ * Real.sin θ := rfl

@[simp, grind =]
theorem unitAngMomBody_two (φ θ : ℝ) : unitAngMomBody φ θ 2 = Real.cos θ := rfl

/-- `unitAngMomBody φ θ` has Euclidean norm squared equal to $1$. -/
@[simp]
theorem unitAngMomBody_dot_self (φ θ : ℝ) : unitAngMomBody φ θ ⬝ᵥ unitAngMomBody φ θ = 1 :=
  unitAngMomRef_dot_self φ θ

/-- General proper $Z$–$X$–$Z$ Euler rotation matrix $A(\mathrm{pr}, \mathrm{nu}, \mathrm{rt})$ in
terms of precession `pr`, nutation `nu`, and intrinsic rotation `rt`. -/
noncomputable def eulerMatrix (pr nu rt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos pr * Real.cos rt - Real.sin pr * Real.cos nu * Real.sin rt,
      -Real.cos pr * Real.sin rt - Real.sin pr * Real.cos nu * Real.cos rt,
      Real.sin pr * Real.sin nu;
     Real.sin pr * Real.cos rt + Real.cos pr * Real.cos nu * Real.sin rt,
      -Real.sin pr * Real.sin rt + Real.cos pr * Real.cos nu * Real.cos rt,
      -Real.cos pr * Real.sin nu;
     Real.sin nu * Real.sin rt, Real.sin nu * Real.cos rt, Real.cos nu]

theorem eulerMatrix_def (pr nu rt : ℝ) :
    eulerMatrix pr nu rt =
      !![Real.cos pr * Real.cos rt - Real.sin pr * Real.cos nu * Real.sin rt,
          -Real.cos pr * Real.sin rt - Real.sin pr * Real.cos nu * Real.cos rt,
          Real.sin pr * Real.sin nu;
         Real.sin pr * Real.cos rt + Real.cos pr * Real.cos nu * Real.sin rt,
          -Real.sin pr * Real.sin rt + Real.cos pr * Real.cos nu * Real.cos rt,
          -Real.cos pr * Real.sin nu;
         Real.sin nu * Real.sin rt, Real.sin nu * Real.cos rt, Real.cos nu] := rfl

@[simp, grind =]
theorem eulerMatrix_apply (pr nu rt : ℝ) (i j : Fin 3) :
    eulerMatrix pr nu rt i j =
      (!![Real.cos pr * Real.cos rt - Real.sin pr * Real.cos nu * Real.sin rt,
           -Real.cos pr * Real.sin rt - Real.sin pr * Real.cos nu * Real.cos rt,
           Real.sin pr * Real.sin nu;
          Real.sin pr * Real.cos rt + Real.cos pr * Real.cos nu * Real.sin rt,
           -Real.sin pr * Real.sin rt + Real.cos pr * Real.cos nu * Real.cos rt,
           -Real.cos pr * Real.sin nu;
          Real.sin nu * Real.sin rt, Real.sin nu * Real.cos rt, Real.cos nu]) i j := rfl

/-- Entrywise identification of `eulerMatrix` with `Dynamics.eulerZXZ`. -/
theorem eulerMatrix_eq_eulerZXZ (pr nu rt : ℝ) :
    eulerMatrix pr nu rt = Dynamics.eulerZXZ pr nu rt := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Dynamics.eulerZXZ_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Dynamics.rotMatZ_apply, Dynamics.rotMatX_apply] <;> ring

/-- Every `eulerMatrix pr nu rt` lies in $\mathrm{SO}(3)$. -/
theorem eulerMatrix_mem_specialOrthogonalGroup (pr nu rt : ℝ) :
    eulerMatrix pr nu rt ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [eulerMatrix_eq_eulerZXZ]; exact Dynamics.eulerZXZ_mem_specialOrthogonalGroup pr nu rt

/-- Rotation matrix $A_1(\alpha, \beta)$ mapping intermediate-frame coordinates to reference-frame
coordinates. -/
noncomputable def rotMatrixA1 (α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Real.cos α * Real.cos β, Real.sin α, Real.cos α * Real.sin β;
     -Real.sin α * Real.cos β, -Real.cos α, Real.sin α * Real.sin β;
     Real.sin β, 0, Real.cos β]

theorem rotMatrixA1_def (α β : ℝ) :
    rotMatrixA1 α β =
      !![-Real.cos α * Real.cos β, Real.sin α, Real.cos α * Real.sin β;
         -Real.sin α * Real.cos β, -Real.cos α, Real.sin α * Real.sin β;
         Real.sin β, 0, Real.cos β] := rfl

@[simp, grind =]
theorem rotMatrixA1_apply (α β : ℝ) (i j : Fin 3) :
    rotMatrixA1 α β i j =
      (!![-Real.cos α * Real.cos β, Real.sin α, Real.cos α * Real.sin β;
          -Real.sin α * Real.cos β, -Real.cos α, Real.sin α * Real.sin β;
          Real.sin β, 0, Real.cos β]) i j := rfl

/-- First Euler-angle parameterization $(\alpha + \frac{\pi}{2}, \beta, \frac{\pi}{2})$ of
`rotMatrixA1 α β`. -/
theorem eulerMatrix_add_pi_div_two_eq_rotMatrixA1 (α β : ℝ) :
    eulerMatrix (α + Real.pi / 2) β (Real.pi / 2) = rotMatrixA1 α β := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Second Euler-angle parameterization $(\alpha - \frac{\pi}{2}, -\beta, -\frac{\pi}{2})$ of
`rotMatrixA1 α β`. -/
theorem eulerMatrix_sub_pi_div_two_eq_rotMatrixA1 (α β : ℝ) :
    eulerMatrix (α - Real.pi / 2) (-β) (-Real.pi / 2) = rotMatrixA1 α β := by
  have hc : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hs : Real.sin (-Real.pi / 2) = -1 := by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hc, hs]

/-- Every `rotMatrixA1 α β` lies in $\mathrm{SO}(3)$. -/
theorem rotMatrixA1_mem_specialOrthogonalGroup (α β : ℝ) :
    rotMatrixA1 α β ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [← eulerMatrix_add_pi_div_two_eq_rotMatrixA1]
  exact eulerMatrix_mem_specialOrthogonalGroup _ _ _

/-- Coordinates of $\bm{k} = (0, 0, 1)^\top$ in the intermediate frame:
$A_1^\top (0, 0, 1)^\top = (\sin\beta, 0, \cos\beta)^\top$. -/
theorem transpose_rotMatrixA1_mulVec_e2 (α β : ℝ) :
    (rotMatrixA1 α β)ᵀ *ᵥ ![0, 0, 1] = ![Real.sin β, 0, Real.cos β] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Third column of $A_1$: $A_1 (0, 0, 1)^\top = \bm{l}^r$. -/
theorem rotMatrixA1_mulVec_e2 (α β : ℝ) :
    rotMatrixA1 α β *ᵥ ![0, 0, 1] = unitAngMomRef α β := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- First column $\bm{\varepsilon}_1$ of $A_1$. -/
theorem rotMatrixA1_mulVec_e0 (α β : ℝ) :
    rotMatrixA1 α β *ᵥ ![1, 0, 0] =
      ![-Real.cos α * Real.cos β, -Real.sin α * Real.cos β, Real.sin β] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Second column $\bm{\varepsilon}_2$ of $A_1$. -/
theorem rotMatrixA1_mulVec_e1 (α β : ℝ) :
    rotMatrixA1 α β *ᵥ ![0, 1, 0] = ![Real.sin α, -Real.cos α, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Decomposition $\bm{k} = (\sin\beta)\bm{\varepsilon}_1 + (\cos\beta)\bm{l}^r$ in the reference
frame. -/
theorem e2_eq_sin_smul_rotMatrixA1_e0_add_cos_smul_unitAngMomRef (α β : ℝ) :
    (![0, 0, 1] : Fin 3 → ℝ) =
      Real.sin β • (rotMatrixA1 α β *ᵥ ![1, 0, 0]) + Real.cos β • unitAngMomRef α β := by
  rw [rotMatrixA1_mulVec_e0]; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, unitAngMomRef_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, unitAngMomRef_one]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, unitAngMomRef_two]
    linear_combination -(Real.sin_sq_add_cos_sq β)

/-- When $\sin\beta > 0$, normalizing $\bm{k} - \langle\bm{k}, \bm{l}^r\rangle \bm{l}^r$ recovers
the first intermediate basis vector $\bm{\varepsilon}_1 = A_1 (1, 0, 0)^\top$. -/
theorem normalized_proj_e2_eq_rotMatrixA1_e0 {α β : ℝ} (hβ : 0 < Real.sin β) :
    let w : Fin 3 → ℝ := ![0, 0, 1] - (![0, 0, 1] ⬝ᵥ unitAngMomRef α β) • unitAngMomRef α β
    (Real.sqrt (w ⬝ᵥ w))⁻¹ • w = rotMatrixA1 α β *ᵥ ![1, 0, 0] := by
  intro w
  have hw : w = Real.sin β • (rotMatrixA1 α β *ᵥ ![1, 0, 0]) := by
    have hdot : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ unitAngMomRef α β = Real.cos β := by
      simp [dotProduct, Fin.sum_univ_three]
    dsimp only [w]; rw [hdot, sub_eq_iff_eq_add]
    exact e2_eq_sin_smul_rotMatrixA1_e0_add_cos_smul_unitAngMomRef α β
  have hnorm : w ⬝ᵥ w = Real.sin β ^ 2 := by
    rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, rotMatrixA1_mulVec_e0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination
      Real.sin β ^ 2 * Real.cos β ^ 2 * Real.cos_sq_add_sin_sq α +
        Real.sin β ^ 2 * Real.cos_sq_add_sin_sq β
  rw [hnorm, Real.sqrt_sq hβ.le, hw, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]

/-- The second column $\bm{\varepsilon}_2$ of $A_1$ equals the cross product
$\bm{l}^r \times \bm{\varepsilon}_1$. -/
theorem rotMatrixA1_cross_e2_e0 (α β : ℝ) :
    (rotMatrixA1 α β *ᵥ ![0, 0, 1]) ⨯₃ (rotMatrixA1 α β *ᵥ ![1, 0, 0]) =
      rotMatrixA1 α β *ᵥ ![0, 1, 0] := by
  rw [Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup
    (rotMatrixA1_mem_specialOrthogonalGroup α β)]
  congr 1; ext i; fin_cases i <;> simp

/-- Rotation matrix $A_2(\varphi, \theta, \psi)$ mapping body-frame coordinates to
intermediate-frame coordinates. -/
noncomputable def rotMatrixA2 (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Real.sin ψ * Real.sin φ - Real.cos ψ * Real.cos θ * Real.cos φ,
      Real.sin ψ * Real.cos φ - Real.cos ψ * Real.cos θ * Real.sin φ, Real.cos ψ * Real.sin θ;
     Real.cos ψ * Real.sin φ - Real.sin ψ * Real.cos θ * Real.cos φ,
      -Real.cos ψ * Real.cos φ - Real.sin ψ * Real.cos θ * Real.sin φ, Real.sin ψ * Real.sin θ;
     Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

theorem rotMatrixA2_def (φ θ ψ : ℝ) :
    rotMatrixA2 φ θ ψ =
      !![-Real.sin ψ * Real.sin φ - Real.cos ψ * Real.cos θ * Real.cos φ,
          Real.sin ψ * Real.cos φ - Real.cos ψ * Real.cos θ * Real.sin φ, Real.cos ψ * Real.sin θ;
         Real.cos ψ * Real.sin φ - Real.sin ψ * Real.cos θ * Real.cos φ,
          -Real.cos ψ * Real.cos φ - Real.sin ψ * Real.cos θ * Real.sin φ, Real.sin ψ * Real.sin θ;
         Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

@[simp, grind =]
theorem rotMatrixA2_apply (φ θ ψ : ℝ) (i j : Fin 3) :
    rotMatrixA2 φ θ ψ i j =
      (!![-Real.sin ψ * Real.sin φ - Real.cos ψ * Real.cos θ * Real.cos φ,
           Real.sin ψ * Real.cos φ - Real.cos ψ * Real.cos θ * Real.sin φ, Real.cos ψ * Real.sin θ;
          Real.cos ψ * Real.sin φ - Real.sin ψ * Real.cos θ * Real.cos φ,
           -Real.cos ψ * Real.cos φ - Real.sin ψ * Real.cos θ * Real.sin φ, Real.sin ψ * Real.sin θ;
          Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]) i j := rfl

/-- First Euler-angle parameterization $(\psi + \frac{\pi}{2}, \theta, \frac{\pi}{2} - \varphi)$ of
`rotMatrixA2 φ θ ψ`. -/
theorem eulerMatrix_add_pi_div_two_eq_rotMatrixA2 (φ θ ψ : ℝ) :
    eulerMatrix (ψ + Real.pi / 2) θ (Real.pi / 2 - φ) = rotMatrixA2 φ θ ψ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub] <;> ring

/-- Second Euler-angle parameterization
$(\psi - \frac{\pi}{2}, -\theta, -\frac{\pi}{2} - \varphi)$ of `rotMatrixA2 φ θ ψ`. -/
theorem eulerMatrix_sub_pi_div_two_eq_rotMatrixA2 (φ θ ψ : ℝ) :
    eulerMatrix (ψ - Real.pi / 2) (-θ) (-Real.pi / 2 - φ) = rotMatrixA2 φ θ ψ := by
  have hcos : Real.cos (-Real.pi / 2 - φ) = -Real.sin φ := by
    rw [show -Real.pi / 2 - φ = -(φ + Real.pi / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2 - φ) = -Real.cos φ := by
    rw [show -Real.pi / 2 - φ = -(φ + Real.pi / 2) by ring, Real.sin_neg, Real.sin_add_pi_div_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hcos, hsin] <;> ring

/-- Every `rotMatrixA2 φ θ ψ` lies in $\mathrm{SO}(3)$. -/
theorem rotMatrixA2_mem_specialOrthogonalGroup (φ θ ψ : ℝ) :
    rotMatrixA2 φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [← eulerMatrix_add_pi_div_two_eq_rotMatrixA2]
  exact eulerMatrix_mem_specialOrthogonalGroup _ _ _

/-- Pullback of $\bm{l} = (0, 0, 1)^\top$ from the intermediate frame to the body frame:
$A_2^\top (0, 0, 1)^\top = \bm{l}^b$. -/
theorem transpose_rotMatrixA2_mulVec_e2 (φ θ ψ : ℝ) :
    (rotMatrixA2 φ θ ψ)ᵀ *ᵥ ![0, 0, 1] = unitAngMomBody φ θ := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Pushforward of $\bm{l}^b$ from the body frame to the intermediate frame:
$A_2\,\bm{l}^b = (0, 0, 1)^\top$. -/
theorem rotMatrixA2_mulVec_unitAngMomBody (φ θ ψ : ℝ) :
    rotMatrixA2 φ θ ψ *ᵥ unitAngMomBody φ θ = ![0, 0, 1] := by
  rw [← transpose_rotMatrixA2_mulVec_e2 φ θ ψ, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff _ _).mp (rotMatrixA2_mem_specialOrthogonalGroup φ θ ψ).1,
    Matrix.one_mulVec]

/-- Composite body-to-reference attitude matrix $R = A_1(\alpha, \beta)\,A_2(\varphi, \theta, \psi)$
in $\mathrm{SO}(3)$. -/
noncomputable def coinAttitude (α β φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotMatrixA1 α β * rotMatrixA2 φ θ ψ

theorem coinAttitude_def (α β φ θ ψ : ℝ) :
    coinAttitude α β φ θ ψ = rotMatrixA1 α β * rotMatrixA2 φ θ ψ := rfl

@[simp, grind =]
theorem coinAttitude_apply (α β φ θ ψ : ℝ) (i j : Fin 3) :
    coinAttitude α β φ θ ψ i j = (rotMatrixA1 α β * rotMatrixA2 φ θ ψ) i j := rfl

/-- Every `coinAttitude α β φ θ ψ` lies in $\mathrm{SO}(3)$. -/
theorem coinAttitude_mem_specialOrthogonalGroup (α β φ θ ψ : ℝ) :
    coinAttitude α β φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (rotMatrixA1_mem_specialOrthogonalGroup α β)
    (rotMatrixA2_mem_specialOrthogonalGroup φ θ ψ)

/-- `coinAttitude` maps the body-frame unit angular momentum $\bm{l}^b$ to the conserved
reference-frame unit angular momentum $\bm{l}^r$. -/
theorem coinAttitude_mulVec_unitAngMomBody (α β φ θ ψ : ℝ) :
    coinAttitude α β φ θ ψ *ᵥ unitAngMomBody φ θ = unitAngMomRef α β := by
  rw [coinAttitude_def, ← Matrix.mulVec_mulVec, rotMatrixA2_mulVec_unitAngMomBody,
    rotMatrixA1_mulVec_e2]

/-! ### 3. Euler–Poinsot Dynamic Equations and Rotational Kinetic Energy -/

/-- Repaired Euler–Poinsot angular-momentum ODE in the principal-axis body frame:
$\dot{L}_x^b = (I_z^{-1} - I_y^{-1}) L_y^b L_z^b$,
$\dot{L}_y^b = (I_x^{-1} - I_z^{-1}) L_z^b L_x^b$,
$\dot{L}_z^b = (I_y^{-1} - I_x^{-1}) L_x^b L_y^b$. -/
def IsBodyAngMomSolution (c : CoinInertia) (Lb : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ Lb s 0) ((c.Iz⁻¹ - c.Iy⁻¹) * Lb t 1 * Lb t 2) t ∧
    HasDerivAt (fun s ↦ Lb s 1) ((c.Ix⁻¹ - c.Iz⁻¹) * Lb t 2 * Lb t 0) t ∧
    HasDerivAt (fun s ↦ Lb s 2) ((c.Iy⁻¹ - c.Ix⁻¹) * Lb t 0 * Lb t 1) t

theorem isBodyAngMomSolution_def (c : CoinInertia) (Lb : ℝ → Fin 3 → ℝ) :
    IsBodyAngMomSolution c Lb =
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ Lb s 0) ((c.Iz⁻¹ - c.Iy⁻¹) * Lb t 1 * Lb t 2) t ∧
        HasDerivAt (fun s ↦ Lb s 1) ((c.Ix⁻¹ - c.Iz⁻¹) * Lb t 2 * Lb t 0) t ∧
        HasDerivAt (fun s ↦ Lb s 2) ((c.Iy⁻¹ - c.Ix⁻¹) * Lb t 0 * Lb t 1) t := rfl

@[simp, grind =]
theorem isBodyAngMomSolution_iff {c : CoinInertia} {Lb : ℝ → Fin 3 → ℝ} :
    IsBodyAngMomSolution c Lb ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ Lb s 0) ((c.Iz⁻¹ - c.Iy⁻¹) * Lb t 1 * Lb t 2) t ∧
        HasDerivAt (fun s ↦ Lb s 1) ((c.Ix⁻¹ - c.Iz⁻¹) * Lb t 2 * Lb t 0) t ∧
        HasDerivAt (fun s ↦ Lb s 2) ((c.Iy⁻¹ - c.Ix⁻¹) * Lb t 0 * Lb t 1) t := Iff.rfl

/-- Literal compiled form of Section 3.1 Eq. (8), which prints $L_x^b L_z^b$ in place of
$L_y^b L_z^b$ in the first component. -/
def IsLiteralEq8Solution (c : CoinInertia) (Lb : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ Lb s 0) ((c.Iz⁻¹ - c.Iy⁻¹) * Lb t 0 * Lb t 2) t ∧
    HasDerivAt (fun s ↦ Lb s 1) ((c.Ix⁻¹ - c.Iz⁻¹) * Lb t 2 * Lb t 0) t ∧
    HasDerivAt (fun s ↦ Lb s 2) ((c.Iy⁻¹ - c.Ix⁻¹) * Lb t 0 * Lb t 1) t

theorem isLiteralEq8Solution_def (c : CoinInertia) (Lb : ℝ → Fin 3 → ℝ) :
    IsLiteralEq8Solution c Lb =
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ Lb s 0) ((c.Iz⁻¹ - c.Iy⁻¹) * Lb t 0 * Lb t 2) t ∧
        HasDerivAt (fun s ↦ Lb s 1) ((c.Ix⁻¹ - c.Iz⁻¹) * Lb t 2 * Lb t 0) t ∧
        HasDerivAt (fun s ↦ Lb s 2) ((c.Iy⁻¹ - c.Ix⁻¹) * Lb t 0 * Lb t 1) t := rfl

@[simp, grind =]
theorem isLiteralEq8Solution_iff {c : CoinInertia} {Lb : ℝ → Fin 3 → ℝ} :
    IsLiteralEq8Solution c Lb ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ Lb s 0) ((c.Iz⁻¹ - c.Iy⁻¹) * Lb t 0 * Lb t 2) t ∧
        HasDerivAt (fun s ↦ Lb s 1) ((c.Ix⁻¹ - c.Iz⁻¹) * Lb t 2 * Lb t 0) t ∧
        HasDerivAt (fun s ↦ Lb s 2) ((c.Iy⁻¹ - c.Ix⁻¹) * Lb t 0 * Lb t 1) t := Iff.rfl

/-- Rotational kinetic energy
$E = \frac{1}{2}\bigl(\frac{(L_x^b)^2}{I_x} + \frac{(L_y^b)^2}{I_y} +
\frac{(L_z^b)^2}{I_z}\bigr)$. -/
noncomputable def rotEnergy (c : CoinInertia) (Lb : Fin 3 → ℝ) : ℝ :=
  ((Lb 0) ^ 2 / c.Ix + (Lb 1) ^ 2 / c.Iy + (Lb 2) ^ 2 / c.Iz) / 2

theorem rotEnergy_def (c : CoinInertia) (Lb : Fin 3 → ℝ) :
    rotEnergy c Lb = ((Lb 0) ^ 2 / c.Ix + (Lb 1) ^ 2 / c.Iy + (Lb 2) ^ 2 / c.Iz) / 2 := rfl

@[simp, grind =]
theorem rotEnergy_apply (c : CoinInertia) (Lb : Fin 3 → ℝ) :
    rotEnergy c Lb = ((Lb 0) ^ 2 / c.Ix + (Lb 1) ^ 2 / c.Iy + (Lb 2) ^ 2 / c.Iz) / 2 := rfl

/-- Scaling identity $E(\|\bm{L}\|\,\bm{l}^b) = \frac{\|\bm{L}\|^2}{2}
\bigl(\frac{(l_x^b)^2}{I_x} + \frac{(l_y^b)^2}{I_y} + \frac{(l_z^b)^2}{I_z}\bigr)$. -/
theorem rotEnergy_smul (c : CoinInertia) (normL : ℝ) (lb : Fin 3 → ℝ) :
    rotEnergy c (normL • lb) =
      normL ^ 2 / 2 * ((lb 0) ^ 2 / c.Ix + (lb 1) ^ 2 / c.Iy + (lb 2) ^ 2 / c.Iz) := by
  simp only [rotEnergy_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma eq_const_of_hasDerivAt_zero (f : ℝ → ℝ) (hf : ∀ t, HasDerivAt f 0 t) (t₁ t₂ : ℝ) :
    f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt) (fun t ↦ (hf t).deriv) t₁ t₂

/-- Equivalence between `IsBodyAngMomSolution c Lb` and `Dynamics.IsPrincipalEulerSolution` for the
body angular velocity $\Omega_i(t) = L_i^b(t) / I_i$ when `c.IsPhysical`. -/
theorem isBodyAngMomSolution_iff_isPrincipalEulerSolution {c : CoinInertia} (hc : c.IsPhysical)
    (Lb : ℝ → Fin 3 → ℝ) :
    IsBodyAngMomSolution c Lb ↔
      Dynamics.IsPrincipalEulerSolution c.vec (fun t i ↦ Lb t i / c.vec i) := by
  obtain ⟨hx, hy, hz⟩ := hc
  rw [isBodyAngMomSolution_iff, Dynamics.isPrincipalEulerSolution_iff_coords]
  refine forall_congr' fun t ↦ ?_
  simp only [CoinInertia.vec_zero, CoinInertia.vec_one, CoinInertia.vec_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(h0.div_const c.Ix).congr_deriv ?_, (h1.div_const c.Iy).congr_deriv ?_,
      (h2.div_const c.Iz).congr_deriv ?_⟩ <;>
      field_simp [hx.ne', hy.ne', hz.ne']
  · rintro ⟨h0, h1, h2⟩
    have h0' := (h0.const_mul c.Ix).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (mul_div_cancel₀ (Lb s 0) hx.ne').symm)
    have h1' := (h1.const_mul c.Iy).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (mul_div_cancel₀ (Lb s 1) hy.ne').symm)
    have h2' := (h2.const_mul c.Iz).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (mul_div_cancel₀ (Lb s 2) hz.ne').symm)
    refine ⟨h0'.congr_deriv ?_, h1'.congr_deriv ?_, h2'.congr_deriv ?_⟩ <;>
      field_simp [hx.ne', hy.ne', hz.ne']

/-- Conservation of squared angular-momentum norm $\|\bm{L}^b(t)\|^2$ along any
`IsBodyAngMomSolution`. -/
theorem IsBodyAngMomSolution.normSq_const {c : CoinInertia} {Lb : ℝ → Fin 3 → ℝ}
    (hLb : IsBodyAngMomSolution c Lb) (t₁ t₂ : ℝ) :
    Lb t₁ ⬝ᵥ Lb t₁ = Lb t₂ ⬝ᵥ Lb t₂ := by
  refine eq_const_of_hasDerivAt_zero (fun t ↦ Lb t ⬝ᵥ Lb t) (fun t ↦ ?_) t₁ t₂
  obtain ⟨h0, h1, h2⟩ := hLb t
  have hsum : (fun s ↦ Lb s ⬝ᵥ Lb s) = fun s ↦ Lb s 0 ^ 2 + Lb s 1 ^ 2 + Lb s 2 ^ 2 := by
    ext s; simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hsum]
  exact (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).congr_deriv (by ring)

/-- Conservation of rotational kinetic energy `rotEnergy c (Lb t)` along any
`IsBodyAngMomSolution`. -/
theorem IsBodyAngMomSolution.rotEnergy_const {c : CoinInertia} {Lb : ℝ → Fin 3 → ℝ}
    (hLb : IsBodyAngMomSolution c Lb) (t₁ t₂ : ℝ) :
    rotEnergy c (Lb t₁) = rotEnergy c (Lb t₂) := by
  refine eq_const_of_hasDerivAt_zero (fun t ↦ rotEnergy c (Lb t)) (fun t ↦ ?_) t₁ t₂
  obtain ⟨h0, h1, h2⟩ := hLb t
  exact (((((h0.pow 2).div_const c.Ix).add ((h1.pow 2).div_const c.Iy)).add
    ((h2.pow 2).div_const c.Iz)).div_const 2).congr_deriv (by
      simp only [div_eq_mul_inv]
      ring)

/-! ### 4. Euler-Angle Dynamic Equations, Global Smooth Trajectories, and $\mathrm{SO}(3)$ Motion -/

/-- Euler-angle dynamic equations for precession $\psi_t$, intrinsic angle $\varphi_t$, and
nutation $\theta_t$:
$$\dot{\psi}_t = \|\bm{L}\|\Bigl(\frac{\cos^2\varphi_t}{I_x} + \frac{\sin^2\varphi_t}{I_y}\Bigr),
\quad
\dot{\varphi}_t = \|\bm{L}\|\cos\theta_t
  \Bigl(\frac{\cos^2\varphi_t}{I_x} + \frac{\sin^2\varphi_t}{I_y} - \frac{1}{I_z}\Bigr),$$
$$\dot{\theta}_t = \frac{\|\bm{L}\|}{2}(I_x^{-1} - I_y^{-1})\sin\theta_t\sin(2\varphi_t).$$ -/
def IsEulerAngleSolution (c : CoinInertia) (normL : ℝ) (φ θ ψ : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt ψ (normL * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy)) t) ∧
  (∀ t, HasDerivAt φ
    (normL * Real.cos (θ t) * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy -
      1 / c.Iz)) t) ∧
  (∀ t, HasDerivAt θ ((normL / 2) * (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (θ t) * Real.sin (2 * φ t)) t)

theorem isEulerAngleSolution_def (c : CoinInertia) (normL : ℝ) (φ θ ψ : ℝ → ℝ) :
    IsEulerAngleSolution c normL φ θ ψ =
      ((∀ t, HasDerivAt ψ (normL * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy)) t) ∧
      (∀ t, HasDerivAt φ
        (normL * Real.cos (θ t) * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy -
          1 / c.Iz)) t) ∧
      (∀ t, HasDerivAt θ
        ((normL / 2) * (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (θ t) * Real.sin (2 * φ t)) t)) := rfl

@[simp, grind =]
theorem isEulerAngleSolution_iff {c : CoinInertia} {normL : ℝ} {φ θ ψ : ℝ → ℝ} :
    IsEulerAngleSolution c normL φ θ ψ ↔
      (∀ t, HasDerivAt ψ (normL * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy)) t) ∧
      (∀ t, HasDerivAt φ
        (normL * Real.cos (θ t) * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy -
          1 / c.Iz)) t) ∧
      (∀ t, HasDerivAt θ
        ((normL / 2) * (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (θ t) * Real.sin (2 * φ t)) t) := Iff.rfl

/-- Every solution $(\varphi, \theta, \psi)$ of `IsEulerAngleSolution c normL` induces a solution
$\bm{L}^b(t) = \|\bm{L}\|\,\bm{l}^b(\varphi_t, \theta_t)$ of `IsBodyAngMomSolution c` with zero
extra hypotheses. -/
theorem IsEulerAngleSolution.isBodyAngMomSolution {c : CoinInertia} {normL : ℝ} {φ θ ψ : ℝ → ℝ}
    (h : IsEulerAngleSolution c normL φ θ ψ) :
    IsBodyAngMomSolution c (fun t ↦ normL • unitAngMomBody (φ t) (θ t)) := by
  obtain ⟨_, hφ, hθ⟩ := h
  rw [isBodyAngMomSolution_iff]
  intro t
  have hcφ := (Real.hasDerivAt_cos (φ t)).comp t (hφ t)
  have hsφ := (Real.hasDerivAt_sin (φ t)).comp t (hφ t)
  have hcθ := (Real.hasDerivAt_cos (θ t)).comp t (hθ t)
  have hsθ := (Real.hasDerivAt_sin (θ t)).comp t (hθ t)
  have h2φ : Real.sin (2 * φ t) = 2 * Real.sin (φ t) * Real.cos (φ t) := Real.sin_two_mul (φ t)
  have hscφ : Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ t)
  refine ⟨(((hcφ.mul hsθ).const_mul normL).congr_deriv ?_),
    (((hsφ.mul hsθ).const_mul normL).congr_deriv ?_),
    ((hcθ.const_mul normL).congr_deriv ?_)⟩
  · simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, unitAngMomBody_one,
      unitAngMomBody_two, h2φ, div_eq_mul_inv]
    linear_combination
      -(normL ^ 2 * Real.sin (φ t) * Real.sin (θ t) * Real.cos (θ t) * c.Iy⁻¹ * hscφ)
  · simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, unitAngMomBody_zero,
      unitAngMomBody_two, h2φ, div_eq_mul_inv]
    linear_combination
      normL ^ 2 * Real.cos (φ t) * Real.sin (θ t) * Real.cos (θ t) * c.Ix⁻¹ * hscφ
  · simp only [Pi.smul_apply, smul_eq_mul, unitAngMomBody_zero, unitAngMomBody_one, h2φ]
    ring

/-- Rotational kinetic energy is globally constant along any `IsEulerAngleSolution`. -/
theorem IsEulerAngleSolution.rotEnergy_const {c : CoinInertia} {normL : ℝ} {φ θ ψ : ℝ → ℝ}
    (h : IsEulerAngleSolution c normL φ θ ψ) (t₁ t₂ : ℝ) :
    rotEnergy c (normL • unitAngMomBody (φ t₁) (θ t₁)) =
      rotEnergy c (normL • unitAngMomBody (φ t₂) (θ t₂)) :=
  h.isBodyAngMomSolution.rotEnergy_const t₁ t₂

/-- Along any `IsEulerAngleSolution`, the composite attitude curve
$R(t) = A_1(\alpha, \beta)\,A_2(\varphi_t, \theta_t, \psi_t) \in \mathrm{SO}(3)$ has principal
body angular velocity $\Omega_i(t) = \|\bm{L}\|\,l_i^b(\varphi_t, \theta_t) / I_i$, satisfies
`Dynamics.IsMatrixEulerSolution c.diagMat`, and conserves the spatial angular momentum
$R(t)\,I\,\Omega(t) = \bm{L}^r$. -/
theorem IsEulerAngleSolution.attitude_rigidBody_motion {c : CoinInertia} (hc : c.IsPhysical)
    {normL α β : ℝ} {φ θ ψ : ℝ → ℝ} (h : IsEulerAngleSolution c normL φ θ ψ) :
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ coinAttitude α β (φ t) (θ t) (ψ t)
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦ Dynamics.bodyAngularVel (R t) (Dynamics.matrixEntryDeriv R t)
    (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t, c.diagMat *ᵥ Ω t = normL • unitAngMomBody (φ t) (θ t)) ∧
      (∀ t, R t *ᵥ (c.diagMat *ᵥ Ω t) = angMomRef normL α β) ∧
      Dynamics.IsMatrixEulerSolution c.diagMat Ω := by
  intro R Ω
  obtain ⟨hψ, hφ, hθ⟩ := h
  obtain ⟨hx, hy, hz⟩ := hc
  have hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t ↦
    coinAttitude_mem_specialOrthogonalGroup α β (φ t) (θ t) (ψ t)
  let Ωe : ℝ → Fin 3 → ℝ := fun t ↦
    ![(normL * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy)) *
          Real.sin (θ t) * Real.sin (Real.pi / 2 - φ t) +
        ((normL / 2) * (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (θ t) * Real.sin (2 * φ t)) *
          Real.cos (Real.pi / 2 - φ t),
      (normL * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy)) *
          Real.sin (θ t) * Real.cos (Real.pi / 2 - φ t) -
        ((normL / 2) * (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (θ t) * Real.sin (2 * φ t)) *
          Real.sin (Real.pi / 2 - φ t),
      (normL * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy)) * Real.cos (θ t) +
        -(normL * Real.cos (θ t) * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy -
          1 / c.Iz))]
  have hR_deriv : ∀ t i j,
      HasDerivAt (fun s ↦ R s i j) ((R t * TauCeti.crossProductMatrix ℝ (Ωe t)) i j) t := by
    intro t i j
    have hA2_eq : ∀ s, rotMatrixA2 (φ s) (θ s) (ψ s) =
        Dynamics.eulerZXZ (ψ s + Real.pi / 2) (θ s) (Real.pi / 2 - φ s) := fun s ↦ by
      rw [← eulerMatrix_eq_eulerZXZ, eulerMatrix_add_pi_div_two_eq_rotMatrixA2]
    have hA2_d : ∀ a b, HasDerivAt (fun s ↦ rotMatrixA2 (φ s) (θ s) (ψ s) a b)
        ((rotMatrixA2 (φ t) (θ t) (ψ t) * TauCeti.crossProductMatrix ℝ (Ωe t)) a b) t := by
      intro a b
      have hd := Dynamics.hasDerivAt_eulerZXZ
        ((hψ t).add_const (Real.pi / 2)) (hθ t) ((hφ t).const_sub (Real.pi / 2)) a b
      simpa only [← hA2_eq] using hd
    have hmul : (fun s ↦ R s i j) =
        fun s ↦ ∑ k : Fin 3, rotMatrixA1 α β i k * rotMatrixA2 (φ s) (θ s) (ψ s) k j := by
      ext s; simp [R, coinAttitude_def, Matrix.mul_apply]
    rw [hmul]
    refine (HasDerivAt.fun_sum fun k _ ↦ (hA2_d k j).const_mul (rotMatrixA1 α β i k)).congr_deriv ?_
    have hassoc : R t * TauCeti.crossProductMatrix ℝ (Ωe t) =
        rotMatrixA1 α β * (rotMatrixA2 (φ t) (θ t) (ψ t) * TauCeti.crossProductMatrix ℝ (Ωe t)) :=
      Matrix.mul_assoc _ _ _
    rw [hassoc, Matrix.mul_apply]
  have hΩ_eq : ∀ t, Ω t = Ωe t := fun t ↦
    Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix (hSO t).1
      (Dynamics.matrixEntryDeriv_eq (hR_deriv t))
  have hIΩ : ∀ t, c.diagMat *ᵥ Ω t = normL • unitAngMomBody (φ t) (θ t) := by
    intro t
    rw [hΩ_eq t]
    have h2φ : Real.sin (2 * φ t) = 2 * Real.sin (φ t) * Real.cos (φ t) := Real.sin_two_mul (φ t)
    have hscφ : Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ t)
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, CoinInertia.diagMat_def, Matrix.mulVec_diagonal,
        CoinInertia.vec_zero, Ωe, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        unitAngMomBody_zero, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, h2φ]
      field_simp [hx.ne', hy.ne']
      linear_combination normL * c.Iy * Real.cos (φ t) * Real.sin (θ t) * hscφ
    · simp only [Fin.mk_one, Fin.isValue, CoinInertia.diagMat_def, Matrix.mulVec_diagonal,
        CoinInertia.vec_one, Ωe, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
        smul_eq_mul, unitAngMomBody_one, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, h2φ]
      field_simp [hx.ne', hy.ne']
      linear_combination normL * c.Ix * Real.sin (φ t) * Real.sin (θ t) * hscφ
    · simp only [Fin.reduceFinMk, Fin.isValue, CoinInertia.diagMat_def, Matrix.mulVec_diagonal,
        CoinInertia.vec_two, Ωe, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.smul_apply, smul_eq_mul, unitAngMomBody_two]
      field_simp [hx.ne', hy.ne', hz.ne']
      ring
  have hspatial : ∀ t, R t *ᵥ (c.diagMat *ᵥ Ω t) = angMomRef normL α β := fun t ↦ by
    rw [hIΩ t, Matrix.mulVec_smul, coinAttitude_mulVec_unitAngMomBody, angMomRef_def]
  have hEuler : Dynamics.IsMatrixEulerSolution c.diagMat Ω := by
    have hR' : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (Dynamics.matrixEntryDeriv R t i j) t := by
      intro t i j
      rw [Dynamics.matrixEntryDeriv_eq (hR_deriv t)]
      exact hR_deriv t i j
    refine (Dynamics.isMatrixEulerSolution_iff_spatialAngularMomentum_const
      (I := c.diagMat) (R := R) (R' := Dynamics.matrixEntryDeriv R) (Ω := Ω)
      (fun t ↦ (hSO t).1) hR' (fun _ ↦ rfl)).mp fun t ↦ ?_
    exact (hasDerivAt_const t (angMomRef normL α β)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hspatial)
  exact ⟨hSO, hIΩ, hspatial, hEuler⟩

end Papers.arxiv_2310_02662
