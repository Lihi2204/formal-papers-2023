module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kinematics and Newton–Euler Equations of the Rocking Can

Formalizes rigid-body cylinder parameters, Euler reference frames, no-slip rolling kinematics,
translational and rotational Newton–Euler equations, non-dimensionalization, and the planar
non-spinning inverted-pendulum subsystem for `arXiv:2302.08335v1` (Collins, Hall, and Hogan).

## Main declarations

* `Papers.arxiv_2302_08335.RockingCan`, `benchmarkCan`, `nondimBenchmarkCan`,
  `uniformSolidCylinder`, and non-dimensional parameters (`h`, `a`, `c`, `aP`, `cP`, `k`, `gamma`,
  `beta`, `timeScale`).
* `Papers.arxiv_2302_08335.rotGI`, `rotIB`, `rotGB`, `rotBG`, `comVelocity`, `comAcceleration`,
  `contactForceG`, `rotational_newton_euler_iff`, `dimensional_eom_iff_nondim` (`nondimPsiRHS`,
  `nondimThetaRHS`, `nondimPhiRHS`).
* `Papers.arxiv_2302_08335.RockingCan.planar_pendulum_ode_iff`,
  `Papers.arxiv_2302_08335.pendulum_first_integral_const`,
  `Papers.arxiv_2302_08335.pendulum_inverse_quadrature_hasDerivAt`, and
  `Papers.arxiv_2302_08335.pendulum_quadrature_inverse_ode`.

## Source correspondence

* , , ,
  , , ,
  , , , ,
  , , ,
  , ,
   (`main.tex`, lines 166–372).

## Formalization Notes

* Statement discrepancies witnessed on `RockingCan.benchmarkCan`:
  `rotGI_mul_rotIB_ne_rotGB_benchmark` (`\mathrm{R}_{\mathcal{G}\mathcal{B}} =
  \mathrm{R}_{\mathcal{I}\mathcal{B}} \mathrm{R}_{\mathcal{G}\mathcal{I}}` vs reversed product on
  line 228), `printed_comAccelX_ne_deriv_comVelX_benchmark` (sign of `-M \sin\psi` in `\ddot{x}_G`
  and `F_x`, lines 248 and 264), `printed_material_parameters_ne_si_benchmark` (SI vs scaled
  inertia ratios in , line 327),
  `printed_pendulum_quadrature_ne_ode` (inverted dependent/independent variables in the
  elliptic quadrature, line 369), and `printed_pendulumFreq_ne_benchmark` (nested square root in
  `\tau = \sqrt{\sqrt{h^2+1}/(a_p+1)}\,t`, line 371).
-/

public section
noncomputable section

open scoped Matrix Topology

namespace Papers.arxiv_2302_08335
/-- Rigid, rotationally symmetric cylinder rolling or slipping on a horizontal plane. -/
@[ext]
structure RockingCan where
  /-- Mass $m > 0$. -/
  mass : ℝ
  /-- Half-height $H > 0$ (total cylinder height $2 H$). -/
  halfHeight : ℝ
  /-- Radius $R > 0$. -/
  radius : ℝ
  /-- Transverse moment of inertia $A > 0$ about axes perpendicular to the symmetry axis. -/
  transverseInertia : ℝ
  /-- Axial moment of inertia $C > 0$ about the symmetry axis. -/
  axialInertia : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  gravity : ℝ
  /-- Positivity of $m$. -/
  mass_pos : 0 < mass
  /-- Positivity of $H$. -/
  halfHeight_pos : 0 < halfHeight
  /-- Positivity of $R$. -/
  radius_pos : 0 < radius
  /-- Positivity of $A$. -/
  transverseInertia_pos : 0 < transverseInertia
  /-- Positivity of $C$. -/
  axialInertia_pos : 0 < axialInertia
  /-- Positivity of $g$. -/
  gravity_pos : 0 < gravity

namespace RockingCan

section ScaledParameters

variable (can : RockingCan)
/-- Aspect ratio $h = H / R$. -/
def h : ℝ := can.halfHeight / can.radius
theorem h_def : can.h = can.halfHeight / can.radius := by rfl
/-- Non-dimensional transverse inertia $a = A / (m R^2)$. -/
def a : ℝ := can.transverseInertia / (can.mass * can.radius ^ 2)
theorem a_def : can.a = can.transverseInertia / (can.mass * can.radius ^ 2) := by rfl
/-- Non-dimensional axial inertia $c = C / (m R^2)$. -/
def c : ℝ := can.axialInertia / (can.mass * can.radius ^ 2)
theorem c_def : can.c = can.axialInertia / (can.mass * can.radius ^ 2) := by rfl
/-- Contact-point transverse inertia $a_p = a + h^2$. -/
def aP : ℝ := can.a + can.h ^ 2
theorem aP_def : can.aP = can.a + can.h ^ 2 := by rfl
/-- Contact-point axial inertia $c_p = c + 1$. -/
def cP : ℝ := can.c + 1
theorem cP_def : can.cP = can.c + 1 := by rfl
/-- Inertial coupling parameter $k = c / (a + c a_p)$. -/
def k : ℝ := can.c / (can.a + can.c * can.aP)
theorem k_def : can.k = can.c / (can.a + can.c * can.aP) := by rfl
/-- Frobenius parameter $\gamma = 2 + k$. -/
def gamma : ℝ := 2 + can.k
theorem gamma_def : can.gamma = 2 + can.k := by rfl
/-- Frobenius parameter $\beta = k h$. -/
def beta : ℝ := can.k * can.h
theorem beta_def : can.beta = can.k * can.h := by rfl
/-- Gravitational time scale $\sqrt{R / g}$. -/
def timeScale : ℝ := Real.sqrt (can.radius / can.gravity)
theorem timeScale_def : can.timeScale = Real.sqrt (can.radius / can.gravity) := by rfl
/-- Positivity of $h > 0$. -/
theorem h_pos : 0 < can.h := div_pos can.halfHeight_pos can.radius_pos
/-- Positivity of $a > 0$. -/
theorem a_pos : 0 < can.a :=
  div_pos can.transverseInertia_pos (mul_pos can.mass_pos (sq_pos_of_pos can.radius_pos))
/-- Positivity of $c > 0$. -/
theorem c_pos : 0 < can.c :=
  div_pos can.axialInertia_pos (mul_pos can.mass_pos (sq_pos_of_pos can.radius_pos))
/-- Positivity of $a_p > 0$. -/
theorem aP_pos : 0 < can.aP := add_pos can.a_pos (sq_pos_of_pos can.h_pos)
/-- Strict lower bound $1 < c_p$. -/
theorem one_lt_cP : 1 < can.cP := by linarith [can.cP_def, can.c_pos]
/-- Positivity of $c_p > 0$. -/
theorem cP_pos : 0 < can.cP := zero_lt_one.trans can.one_lt_cP
@[simp, grind =]
theorem cP_sub_one : can.cP - 1 = can.c := by rw [cP_def, add_sub_cancel_right]
/-- Positivity of $a + c a_p > 0$. -/
theorem denom_k_pos : 0 < can.a + can.c * can.aP := add_pos can.a_pos (mul_pos can.c_pos can.aP_pos)
/-- Positivity of $k > 0$. -/
theorem k_pos : 0 < can.k := div_pos can.c_pos can.denom_k_pos
/-- Positivity of $k c_p > 0$. -/
theorem k_mul_cP_pos : 0 < can.k * can.cP := mul_pos can.k_pos can.cP_pos
/-- Identity $a_p c_p - h^2 = a + c a_p$. -/
theorem aP_mul_cP_sub_h_sq_eq : can.aP * can.cP - can.h ^ 2 = can.a + can.c * can.aP := by
  rw [aP_def, cP_def]; ring
/-- Identity $k (a_p c_p - h^2) = c$. -/
theorem k_mul_aP_mul_cP_sub_h_sq : can.k * (can.aP * can.cP - can.h ^ 2) = can.c := by
  rw [aP_mul_cP_sub_h_sq_eq, k_def]; exact div_mul_cancel₀ can.c can.denom_k_pos.ne'
/-- Dimensional formula $a_p = (A + m H^2) / (m R^2)$. -/
theorem aP_eq_dim : can.aP =
    (can.transverseInertia + can.mass * can.halfHeight ^ 2) / (can.mass * can.radius ^ 2) := by
  have hm := can.mass_pos.ne'; have hR := can.radius_pos.ne'; rw [aP_def, a_def, h_def]; field_simp
/-- Dimensional formula $c_p = (C + m R^2) / (m R^2)$. -/
theorem cP_eq_dim :
    can.cP = (can.axialInertia + can.mass * can.radius ^ 2) / (can.mass * can.radius ^ 2) := by
  have hm := can.mass_pos.ne'; have hR := can.radius_pos.ne'; rw [cP_def, c_def]; field_simp
/-- Strict lower bound $2 < \gamma$. -/
theorem two_lt_gamma : 2 < can.gamma := by linarith [can.gamma_def, can.k_pos]
/-- Positivity of $\gamma > 0$. -/
theorem gamma_pos : 0 < can.gamma := by linarith [can.two_lt_gamma]
/-- Positivity of $\beta > 0$. -/
theorem beta_pos : 0 < can.beta := mul_pos can.k_pos can.h_pos
/-- Positivity of $\sqrt{R / g} > 0$. -/
theorem timeScale_pos : 0 < can.timeScale :=
  Real.sqrt_pos_of_pos (div_pos can.radius_pos can.gravity_pos)
@[simp, grind =]
theorem timeScale_sq : can.timeScale ^ 2 = can.radius / can.gravity :=
  Real.sq_sqrt (div_pos can.radius_pos can.gravity_pos).le
/-- Scaling relation $A = a m R^2$. -/
theorem transverseInertia_eq_a_dim :
    can.transverseInertia = can.a * (can.mass * can.radius ^ 2) := by
  rw [a_def]
  exact (div_mul_cancel₀ _ (mul_pos can.mass_pos (sq_pos_of_pos can.radius_pos)).ne').symm
/-- Scaling relation $C = c m R^2$. -/
theorem axialInertia_eq_c_dim : can.axialInertia = can.c * (can.mass * can.radius ^ 2) := by
  rw [c_def]
  exact (div_mul_cancel₀ _ (mul_pos can.mass_pos (sq_pos_of_pos can.radius_pos)).ne').symm
/-- Scaling relation $H = h R$. -/
theorem halfHeight_eq_h_dim : can.halfHeight = can.h * can.radius := by
  rw [h_def]; exact (div_mul_cancel₀ _ can.radius_pos.ne').symm

end ScaledParameters

/-! ### Benchmark Cylinders and Uniform Solid Cylinder Family -/
/-- Benchmark cylinder instantiated with the SI parameters $m = 4.3 \times 10^{-2}$,
$H = 5.45 \times 10^{-2}$, $R = 3.7 \times 10^{-2}$, $A = 6.97 \times 10^{-5}$,
$C = 5.89 \times 10^{-5}$, and $g = 9.81$. -/
def benchmarkCan : RockingCan :=
  { mass := 43 / 1000, halfHeight := 545 / 10000, radius := 37 / 1000,
    transverseInertia := 697 / 10000000, axialInertia := 589 / 10000000, gravity := 981 / 100,
    mass_pos := (by norm_num), halfHeight_pos := (by norm_num), radius_pos := (by norm_num),
    transverseInertia_pos := (by norm_num), axialInertia_pos := (by norm_num),
    gravity_pos := (by norm_num) }
@[simp, grind =] theorem benchmarkCan_mass : benchmarkCan.mass = 43 / 1000 := by rfl
@[simp, grind =] theorem benchmarkCan_halfHeight : benchmarkCan.halfHeight = 545 / 10000 := by rfl
@[simp, grind =] theorem benchmarkCan_radius : benchmarkCan.radius = 37 / 1000 := by rfl
@[simp, grind =]
theorem benchmarkCan_transverseInertia : benchmarkCan.transverseInertia = 697 / 10000000 := by rfl
@[simp, grind =]
theorem benchmarkCan_axialInertia : benchmarkCan.axialInertia = 589 / 10000000 := by rfl
@[simp, grind =] theorem benchmarkCan_gravity : benchmarkCan.gravity = 981 / 100 := by rfl
/-- Tight rational bounds on $(h, a, c, a_p, c_p, k)$ of `benchmarkCan`. -/
theorem benchmarkCan_si_scaled_approx :
    |benchmarkCan.h - 1.473| < 1e-3 ∧ |benchmarkCan.a - 1.184| < 1e-3 ∧
      |benchmarkCan.c - 1.001| < 1e-3 ∧ |benchmarkCan.aP - 3.354| < 1e-3 ∧
      |benchmarkCan.cP - 2.001| < 1e-3 ∧ |benchmarkCan.k - 0.2204| < 1e-3 := by
  rw [k_def, aP_def, cP_def, a_def, c_def, h_def]; simp; norm_num
/-- On `benchmarkCan`, the SI ratios $a = A / (m R^2)$ and $c = C / (m R^2)$ differ from
$0.727$ and $0.615$ by more than $0.38$. -/
theorem printed_material_parameters_ne_si_benchmark :
    (0.45 : ℝ) < |benchmarkCan.a - 0.727| ∧ (0.38 : ℝ) < |benchmarkCan.c - 0.615| := by
  rw [a_def, c_def]; simp; norm_num
/-- Benchmark cylinder matching the non-dimensional parameter table $(a, c, h) \approx
(0.727, 0.6156, 1.473)$. -/
def nondimBenchmarkCan : RockingCan :=
  { mass := 43 / 1000, halfHeight := 545 / 10000, radius := 37 / 1000,
    transverseInertia := 727 / 1000 * ((43 / 1000) * (37 / 1000) ^ 2),
    axialInertia := 6156 / 10000 * ((43 / 1000) * (37 / 1000) ^ 2), gravity := 981 / 100,
    mass_pos := (by norm_num), halfHeight_pos := (by norm_num), radius_pos := (by norm_num),
    transverseInertia_pos := (by norm_num), axialInertia_pos := (by norm_num),
    gravity_pos := (by norm_num) }
@[simp, grind =] theorem nondimBenchmarkCan_mass : nondimBenchmarkCan.mass = 43 / 1000 := by rfl
@[simp, grind =]
theorem nondimBenchmarkCan_halfHeight : nondimBenchmarkCan.halfHeight = 545 / 10000 := by rfl
@[simp, grind =] theorem nondimBenchmarkCan_radius : nondimBenchmarkCan.radius = 37 / 1000 := by rfl
@[simp, grind =] theorem nondimBenchmarkCan_transverseInertia :
    nondimBenchmarkCan.transverseInertia = 727 / 1000 * ((43 / 1000) * (37 / 1000) ^ 2) := by rfl
@[simp, grind =] theorem nondimBenchmarkCan_axialInertia :
    nondimBenchmarkCan.axialInertia = 6156 / 10000 * ((43 / 1000) * (37 / 1000) ^ 2) := by rfl
@[simp, grind =]
theorem nondimBenchmarkCan_gravity : nondimBenchmarkCan.gravity = 981 / 100 := by rfl
/-- Verification that `nondimBenchmarkCan` matches the non-dimensional parameter table within
$10^{-3}$. -/
theorem nondimBenchmarkCan_approx :
    |nondimBenchmarkCan.a - 0.727| < 1e-3 ∧ |nondimBenchmarkCan.c - 0.615| < 1e-3 ∧
      |nondimBenchmarkCan.aP - 2.897| < 1e-3 ∧ |nondimBenchmarkCan.cP - 1.6156| < 1e-3 ∧
      |nondimBenchmarkCan.h - 1.473| < 1e-3 ∧ |nondimBenchmarkCan.k - 0.245| < 1e-3 := by
  rw [k_def, aP_def, cP_def, a_def, c_def, h_def]; simp; norm_num
/-- Homogeneous solid cylinder of mass $m$, height $2 H$, and radius $R$, with principal moments
of inertia $A = m (3 R^2 + 4 H^2) / 12$ and $C = m R^2 / 2$. -/
def uniformSolidCylinder (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H) (hR : 0 < R)
    (hg : 0 < g) : RockingCan :=
  { mass := m, halfHeight := H, radius := R, transverseInertia := m * (3 * R ^ 2 + 4 * H ^ 2) / 12,
    axialInertia := m * R ^ 2 / 2, gravity := g, mass_pos := hm, halfHeight_pos := hH,
    radius_pos := hR, transverseInertia_pos := (by positivity),
    axialInertia_pos := (by positivity), gravity_pos := hg }
@[simp, grind =] theorem uniformSolidCylinder_mass (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) : (uniformSolidCylinder m H R g hm hH hR hg).mass = m := by rfl
@[simp, grind =] theorem uniformSolidCylinder_halfHeight (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) : (uniformSolidCylinder m H R g hm hH hR hg).halfHeight = H := by rfl
@[simp, grind =] theorem uniformSolidCylinder_radius (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) : (uniformSolidCylinder m H R g hm hH hR hg).radius = R := by rfl
@[simp, grind =] theorem uniformSolidCylinder_transverseInertia (m H R g : ℝ) (hm : 0 < m)
    (hH : 0 < H) (hR : 0 < R) (hg : 0 < g) :
    (uniformSolidCylinder m H R g hm hH hR hg).transverseInertia =
      m * (3 * R ^ 2 + 4 * H ^ 2) / 12 := by rfl
@[simp, grind =] theorem uniformSolidCylinder_axialInertia (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) :
    (uniformSolidCylinder m H R g hm hH hR hg).axialInertia = m * R ^ 2 / 2 := by rfl
@[simp, grind =] theorem uniformSolidCylinder_gravity (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) : (uniformSolidCylinder m H R g hm hH hR hg).gravity = g := by rfl
@[simp, grind =] theorem uniformSolidCylinder_c (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) : (uniformSolidCylinder m H R g hm hH hR hg).c = 1 / 2 := by
  have hm' := hm.ne'; have hR' := hR.ne'; rw [c_def]; simp; field_simp
@[simp, grind =] theorem uniformSolidCylinder_a (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) :
    (uniformSolidCylinder m H R g hm hH hR hg).a = (3 + 4 * (H / R) ^ 2) / 12 := by
  have hm' := hm.ne'; have hR' := hR.ne'; rw [a_def]; simp; field_simp
@[simp, grind =] theorem uniformSolidCylinder_h (m H R g : ℝ) (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) : (uniformSolidCylinder m H R g hm hH hR hg).h = H / R := by
  rw [h_def]; simp

end RockingCan
/-- Standard non-dimensional initial condition $(\psi, \dot{\psi}, \phi, \dot{\phi}, \theta,
\dot{\theta}) = (0, 0.1001, \pi / 100, 0, 0, -0.1000)$. -/
def benchmarkInitialCondition : Fin 6 → ℝ := ![0, 0.1001, Real.pi / 100, 0, 0, -0.1000]
theorem benchmarkInitialCondition_def :
    benchmarkInitialCondition = ![0, 0.1001, Real.pi / 100, 0, 0, -0.1000] := by rfl
/-- Initial nutation $\phi_0 = \pi / 100$ lies in $(0, \pi / 2)$. -/
theorem benchmarkInitialCondition_nutation_mem_Ioo :
    benchmarkInitialCondition 2 ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [benchmarkInitialCondition_def]; simp only [Matrix.cons_val, Set.mem_Ioo]
  constructor <;> linarith [Real.pi_pos]

/-! ### Reference Frames, Rotation Matrices, and Rolling Kinematics -/
/-- Rotation $\mathrm{R}_{\mathcal{G}\mathcal{I}}(\psi)$ from $\mathcal{G}$ to $\mathcal{I}$. -/
def rotGI (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos ψ, Real.sin ψ, 0], ![-Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]]
theorem rotGI_def (ψ : ℝ) : rotGI ψ =
    Matrix.of ![![Real.cos ψ, Real.sin ψ, 0], ![-Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]] := by rfl
/-- Rotation $\mathrm{R}_{\mathcal{I}\mathcal{B}}(\phi)$ from $\mathcal{I}$ to $\mathcal{B}$. -/
def rotIB (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos φ, 0, Real.sin φ], ![0, 1, 0], ![-Real.sin φ, 0, Real.cos φ]]
theorem rotIB_def (φ : ℝ) : rotIB φ =
    Matrix.of ![![Real.cos φ, 0, Real.sin φ], ![0, 1, 0], ![-Real.sin φ, 0, Real.cos φ]] := by rfl
/-- Global-to-body rotation $\mathrm{R}_{\mathcal{G}\mathcal{B}}(\psi, \phi) =
\mathrm{R}_{\mathcal{I}\mathcal{B}}(\phi)\, \mathrm{R}_{\mathcal{G}\mathcal{I}}(\psi)$. -/
def rotGB (ψ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotIB φ * rotGI ψ
theorem rotGB_def (ψ φ : ℝ) : rotGB ψ φ = rotIB φ * rotGI ψ := by rfl
/-- Inverse body-to-global rotation $\mathrm{R}_{\mathcal{B}\mathcal{G}} =
\mathrm{R}_{\mathcal{G}\mathcal{B}}^{\mathsf{T}}$. -/
def rotBG (ψ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (rotGB ψ φ).transpose
theorem rotBG_def (ψ φ : ℝ) : rotBG ψ φ = (rotGB ψ φ).transpose := by rfl
/-- Transpose factorization $\mathrm{R}_{\mathcal{B}\mathcal{G}} =
\mathrm{R}_{\mathcal{G}\mathcal{I}}^{\mathsf{T}} \mathrm{R}_{\mathcal{I}\mathcal{B}}^{\mathsf{T}}$.
-/
theorem rotBG_eq_transpose_mul (ψ φ : ℝ) :
    rotBG ψ φ = (rotGI ψ).transpose * (rotIB φ).transpose := by
  rw [rotBG_def, rotGB_def, Matrix.transpose_mul]
/-- Membership $\mathrm{R}_{\mathcal{G}\mathcal{I}}(\psi) \in \mathrm{SO}(3)$. -/
theorem rotGI_mem_specialOrthogonalGroup (ψ : ℝ) :
    rotGI ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]; constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotGI_def, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [Real.cos_sq_add_sin_sq ψ]
  · simp [rotGI_def, Matrix.det_fin_three]; linarith [Real.cos_sq_add_sin_sq ψ]
/-- Membership $\mathrm{R}_{\mathcal{I}\mathcal{B}}(\phi) \in \mathrm{SO}(3)$. -/
theorem rotIB_mem_specialOrthogonalGroup (φ : ℝ) :
    rotIB φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]; constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotIB_def, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [Real.cos_sq_add_sin_sq φ]
  · simp [rotIB_def, Matrix.det_fin_three]; linarith [Real.cos_sq_add_sin_sq φ]
/-- Membership $\mathrm{R}_{\mathcal{G}\mathcal{B}}(\psi, \phi) \in \mathrm{SO}(3)$. -/
theorem rotGB_mem_specialOrthogonalGroup (ψ φ : ℝ) :
    rotGB ψ φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (rotIB_mem_specialOrthogonalGroup φ) (rotGI_mem_specialOrthogonalGroup ψ)
/-- Body-frame angular velocity $\underline{\Omega}^{\mathcal{B}} =
(\dot{\psi} \sin\phi, -\dot{\phi}, \dot{\psi} \cos\phi + \dot{\theta})^{\mathsf{T}}$. -/
def bodyAngVel (φ dψ dφ dθ : ℝ) : Fin 3 → ℝ := ![dψ * Real.sin φ, -dφ, dψ * Real.cos φ + dθ]
theorem bodyAngVel_def (φ dψ dφ dθ : ℝ) :
    bodyAngVel φ dψ dφ dθ = ![dψ * Real.sin φ, -dφ, dψ * Real.cos φ + dθ] := by rfl
/-- Coordinate-frame angular velocity $\underline{\omega}^{\mathcal{B}} =
(\dot{\psi} \sin\phi, -\dot{\phi}, \dot{\psi} \cos\phi)^{\mathsf{T}}$. -/
def frameAngVel (φ dψ dφ : ℝ) : Fin 3 → ℝ := ![dψ * Real.sin φ, -dφ, dψ * Real.cos φ]
theorem frameAngVel_def (φ dψ dφ : ℝ) :
    frameAngVel φ dψ dφ = ![dψ * Real.sin φ, -dφ, dψ * Real.cos φ] := by rfl
/-- Time derivative $\dot{\underline{\Omega}}^{\mathcal{B}}$ in the body frame. -/
def bodyAngAccel (φ dψ dφ ddψ ddφ ddθ : ℝ) : Fin 3 → ℝ :=
  ![ddψ * Real.sin φ + dψ * dφ * Real.cos φ, -ddφ, ddψ * Real.cos φ - dψ * dφ * Real.sin φ + ddθ]
theorem bodyAngAccel_def (φ dψ dφ ddψ ddφ ddθ : ℝ) : bodyAngAccel φ dψ dφ ddψ ddφ ddθ =
    ![ddψ * Real.sin φ + dψ * dφ * Real.cos φ, -ddφ,
      ddψ * Real.cos φ - dψ * dφ * Real.sin φ + ddθ] := by rfl
/-- Componentwise differentiation of `bodyAngVel` yields `bodyAngAccel`. -/
theorem hasDerivAt_bodyAngVel {ψ φ θ : ℝ → ℝ} {t ddψ ddφ ddθ : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hdψ : HasDerivAt (deriv ψ) ddψ t)
    (hdφ : HasDerivAt (deriv φ) ddφ t) (hdθ : HasDerivAt (deriv θ) ddθ t) (i : Fin 3) :
    HasDerivAt (fun s ↦ bodyAngVel (φ s) (deriv ψ s) (deriv φ s) (deriv θ s) i)
      (bodyAngAccel (φ t) (deriv ψ t) (deriv φ t) ddψ ddφ ddθ i) t := by
  fin_cases i
  · simp only [bodyAngVel_def, bodyAngAccel_def, Fin.zero_eta, Matrix.cons_val_zero]
    convert hdψ.mul ((Real.hasDerivAt_sin (φ t)).comp t hφ.hasDerivAt) using 1
    · ext s; simp [Pi.mul_apply]
    · simp only [Function.comp_apply]; ring
  · simp only [bodyAngVel_def, bodyAngAccel_def, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]; exact hdφ.neg
  · simp only [bodyAngVel_def, bodyAngAccel_def, Fin.reduceFinMk, Matrix.cons_val]
    convert (hdψ.mul ((Real.hasDerivAt_cos (φ t)).comp t hφ.hasDerivAt)).add hdθ using 1
    · ext s; simp [Pi.add_apply, Pi.mul_apply]
    · simp only [Function.comp_apply]; ring

namespace RockingCan

section KinematicsAndForces

variable (can : RockingCan)
/-- Contact vector $\underline{GP}^{\mathcal{B}} = (-R, 0, -H)^{\mathsf{T}}$ from center of mass
to instantaneous rim contact point. -/
def contactVecB : Fin 3 → ℝ := ![-can.radius, 0, -can.halfHeight]
theorem contactVecB_def : can.contactVecB = ![-can.radius, 0, -can.halfHeight] := by rfl
/-- Principal inertia tensor $\mathrm{I} = \mathrm{diag}(A, A, C)$ in $\mathcal{B}$. -/
def inertiaMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![can.transverseInertia, can.transverseInertia, can.axialInertia]
theorem inertiaMatrix_def : can.inertiaMatrix =
    Matrix.diagonal ![can.transverseInertia, can.transverseInertia, can.axialInertia] := by rfl
/-- No-slip center-of-mass velocity $\underline{v}_G^{\mathcal{G}}$ in the global frame. -/
def comVelocity (ψ φ dψ dφ dθ : ℝ) : Fin 3 → ℝ :=
  ![-Real.cos ψ * (dφ * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)) -
      Real.sin ψ * (dψ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) + can.radius * dθ),
    Real.cos ψ * (dψ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) + can.radius * dθ) -
      Real.sin ψ * (dφ * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)),
    dφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ)]
theorem comVelocity_def (ψ φ dψ dφ dθ : ℝ) : can.comVelocity ψ φ dψ dφ dθ =
    ![-Real.cos ψ * (dφ * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)) -
        Real.sin ψ * (dψ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) +
          can.radius * dθ),
      Real.cos ψ * (dψ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) +
          can.radius * dθ) -
        Real.sin ψ * (dφ * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)),
      dφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ)] := by rfl
/-- Equivalence of the no-slip constraint $\underline{v}_P^{\mathcal{G}} = 0$ with
`vG = can.comVelocity ψ φ dψ dφ dθ`. -/
theorem rolling_constraint_iff_comVelocity (vG : Fin 3 → ℝ) (ψ φ dψ dφ dθ : ℝ) :
    vG + (rotBG ψ φ).mulVec (bodyAngVel φ dψ dφ dθ ⨯₃ can.contactVecB) = 0 ↔
      vG = can.comVelocity ψ φ dψ dφ dθ := by
  rw [add_eq_zero_iff_eq_neg]
  constructor <;> intro h <;> ext i <;> rw [h] <;> fin_cases i <;>
    simp [rotBG_def, rotGB_def, rotIB_def, rotGI_def, bodyAngVel_def, contactVecB_def,
      comVelocity_def, cross_apply] <;> ring
/-- Radial horizontal acceleration coefficient $L$ in $\mathcal{I}$. -/
def accelCoeffL (φ dφ ddφ dψ dθ : ℝ) : ℝ :=
  -(can.radius * Real.sin φ + can.halfHeight * Real.cos φ) * ddφ -
    (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) * dψ ^ 2 -
    can.radius * dθ * dψ - (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) * dφ ^ 2
theorem accelCoeffL_def (φ dφ ddφ dψ dθ : ℝ) : can.accelCoeffL φ dφ ddφ dψ dθ =
    -(can.radius * Real.sin φ + can.halfHeight * Real.cos φ) * ddφ -
      (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) * dψ ^ 2 -
      can.radius * dθ * dψ - (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) * dφ ^ 2 := by
  rfl
/-- Tangential horizontal acceleration coefficient $M$ in $\mathcal{I}$. -/
def accelCoeffM (φ dφ dψ ddψ ddθ : ℝ) : ℝ :=
  (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) * ddψ + can.radius * ddθ -
    2 * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ) * dφ * dψ
theorem accelCoeffM_def (φ dφ dψ ddψ ddθ : ℝ) : can.accelCoeffM φ dφ dψ ddψ ddθ =
    (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) * ddψ + can.radius * ddθ -
      2 * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ) * dφ * dψ := by rfl
/-- Center-of-mass acceleration $\underline{a}_G^{\mathcal{G}}$ in the global frame. -/
def comAcceleration (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) : Fin 3 → ℝ :=
  ![can.accelCoeffL φ dφ ddφ dψ dθ * Real.cos ψ - can.accelCoeffM φ dφ dψ ddψ ddθ * Real.sin ψ,
    can.accelCoeffM φ dφ dψ ddψ ddθ * Real.cos ψ + can.accelCoeffL φ dφ ddφ dψ dθ * Real.sin ψ,
    ddφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) -
      dφ ^ 2 * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)]
theorem comAcceleration_def (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) :
    can.comAcceleration ψ φ dψ dφ dθ ddψ ddφ ddθ =
      ![can.accelCoeffL φ dφ ddφ dψ dθ * Real.cos ψ -
          can.accelCoeffM φ dφ dψ ddψ ddθ * Real.sin ψ,
        can.accelCoeffM φ dφ dψ ddψ ddθ * Real.cos ψ +
          can.accelCoeffL φ dφ ddφ dψ dθ * Real.sin ψ,
        ddφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) -
          dφ ^ 2 * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)] := by rfl
/-- Differentiating `comVelocity` yields `comAcceleration`. -/
theorem hasDerivAt_comVelocity {ψ φ θ : ℝ → ℝ} {t ddψ ddφ ddθ : ℝ}
    (hψ : DifferentiableAt ℝ ψ t) (hφ : DifferentiableAt ℝ φ t)
    (hdψ : HasDerivAt (deriv ψ) ddψ t) (hdφ : HasDerivAt (deriv φ) ddφ t)
    (hdθ : HasDerivAt (deriv θ) ddθ t) (i : Fin 3) :
    HasDerivAt (fun s ↦ can.comVelocity (ψ s) (φ s) (deriv ψ s) (deriv φ s) (deriv θ s) i)
      (can.comAcceleration (ψ t) (φ t) (deriv ψ t) (deriv φ t) (deriv θ t) ddψ ddφ ddθ i) t := by
  have hcψ := (Real.hasDerivAt_cos (ψ t)).comp t hψ.hasDerivAt
  have hsψ := (Real.hasDerivAt_sin (ψ t)).comp t hψ.hasDerivAt
  have hcφ := (Real.hasDerivAt_cos (φ t)).comp t hφ.hasDerivAt
  have hsφ := (Real.hasDerivAt_sin (φ t)).comp t hφ.hasDerivAt
  have hU := hdφ.mul ((hsφ.const_mul can.radius).add (hcφ.const_mul can.halfHeight))
  have hB := (hcφ.const_mul can.radius).sub (hsφ.const_mul can.halfHeight)
  have hV := (hdψ.mul hB).add (hdθ.const_mul can.radius)
  fin_cases i
  · simp only [comVelocity_def, comAcceleration_def, accelCoeffL_def, accelCoeffM_def,
      Fin.zero_eta, Matrix.cons_val_zero]
    convert (hcψ.neg.mul hU).sub (hsψ.mul hV) using 1
    · ext s; simp [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply]
    · simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply]; ring
  · simp only [comVelocity_def, comAcceleration_def, accelCoeffL_def, accelCoeffM_def,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    convert (hcψ.mul hV).sub (hsψ.mul hU) using 1
    · ext s; simp [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    · simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply]; ring
  · simp only [comVelocity_def, comAcceleration_def, Fin.reduceFinMk, Matrix.cons_val]
    convert hdφ.mul hB using 1
    · ext s; simp [Pi.mul_apply, Pi.sub_apply]
    · simp only [Pi.sub_apply, Function.comp_apply]; ring
/-- Friction force component $F_x$ along $x^{\mathcal{G}}$. -/
def contactForceX (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) : ℝ := can.mass *
  (can.accelCoeffL φ dφ ddφ dψ dθ * Real.cos ψ - can.accelCoeffM φ dφ dψ ddψ ddθ * Real.sin ψ)
theorem contactForceX_def (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) :
    can.contactForceX ψ φ dψ dφ dθ ddψ ddφ ddθ = can.mass *
      (can.accelCoeffL φ dφ ddφ dψ dθ * Real.cos ψ -
        can.accelCoeffM φ dφ dψ ddψ ddθ * Real.sin ψ) := by rfl
/-- Friction force component $F_y$ along $y^{\mathcal{G}}$. -/
def contactForceY (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) : ℝ := can.mass *
  (can.accelCoeffM φ dφ dψ ddψ ddθ * Real.cos ψ + can.accelCoeffL φ dφ ddφ dψ dθ * Real.sin ψ)
theorem contactForceY_def (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) :
    can.contactForceY ψ φ dψ dφ dθ ddψ ddφ ddθ = can.mass *
      (can.accelCoeffM φ dφ dψ ddψ ddθ * Real.cos ψ +
        can.accelCoeffL φ dφ ddφ dψ dθ * Real.sin ψ) := by rfl
/-- Normal reaction force $N$ along $z^{\mathcal{G}}$. -/
def normalForce (φ dφ ddφ : ℝ) : ℝ := can.mass * can.gravity +
  can.mass * ddφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) -
  can.mass * dφ ^ 2 * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)
theorem normalForce_def (φ dφ ddφ : ℝ) : can.normalForce φ dφ ddφ = can.mass * can.gravity +
    can.mass * ddφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) -
    can.mass * dφ ^ 2 * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ) := by rfl
/-- Total contact force vector $(F_x, F_y, N)^{\mathsf{T}}$ in $\mathcal{G}$. -/
def contactForceG (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) : Fin 3 → ℝ :=
  ![can.contactForceX ψ φ dψ dφ dθ ddψ ddφ ddθ,
    can.contactForceY ψ φ dψ dφ dθ ddψ ddφ ddθ, can.normalForce φ dφ ddφ]
theorem contactForceG_def (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) :
    can.contactForceG ψ φ dψ dφ dθ ddψ ddφ ddθ =
      ![can.contactForceX ψ φ dψ dφ dθ ddψ ddφ ddθ,
        can.contactForceY ψ φ dψ dφ dθ ddψ ddφ ddθ, can.normalForce φ dφ ddφ] := by rfl
/-- Equivalence of translational Newton balance with `(contactForceX, contactForceY, normalForce)`.
-/
theorem linear_force_balance_iff (ψ φ dψ dφ dθ ddψ ddφ ddθ Fx Fy N : ℝ) :
    can.mass • can.comAcceleration ψ φ dψ dφ dθ ddψ ddφ ddθ =
        -(can.mass * can.gravity) • ![0, 0, 1] + ![0, 0, N] + ![Fx, Fy, 0] ↔
      Fx = can.contactForceX ψ φ dψ dφ dθ ddψ ddφ ddθ ∧
        Fy = can.contactForceY ψ φ dψ dφ dθ ddψ ddφ ddθ ∧ N = can.normalForce φ dφ ddφ := by
  constructor
  · intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
    simp only [comAcceleration_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Matrix.cons_val] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> [rw [contactForceX_def]; rw [contactForceY_def]; rw [normalForce_def]]
      <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩; ext i; fin_cases i
    · simp [comAcceleration_def, contactForceX_def]
    · simp [comAcceleration_def, contactForceY_def]
    · simp [comAcceleration_def, normalForce_def]; ring
/-- Rotational invariance $F_x^2 + F_y^2 = m^2 (L^2 + M^2)$. -/
theorem contactForce_sq_add_sq (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) :
    can.contactForceX ψ φ dψ dφ dθ ddψ ddφ ddθ ^ 2 +
        can.contactForceY ψ φ dψ dφ dθ ddψ ddφ ddθ ^ 2 =
      can.mass ^ 2 *
        (can.accelCoeffL φ dφ ddφ dψ dθ ^ 2 + can.accelCoeffM φ dφ dψ ddψ ddθ ^ 2) := by
  rw [contactForceX_def, contactForceY_def]
  calc (can.mass * (can.accelCoeffL φ dφ ddφ dψ dθ * Real.cos ψ -
          can.accelCoeffM φ dφ dψ ddψ ddθ * Real.sin ψ)) ^ 2 +
        (can.mass * (can.accelCoeffM φ dφ dψ ddψ ddθ * Real.cos ψ +
          can.accelCoeffL φ dφ ddφ dψ dθ * Real.sin ψ)) ^ 2
      = can.mass ^ 2 * (can.accelCoeffL φ dφ ddφ dψ dθ ^ 2 +
          can.accelCoeffM φ dφ dψ ddψ ddθ ^ 2) * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    _ = can.mass ^ 2 * (can.accelCoeffL φ dφ ddφ dψ dθ ^ 2 +
          can.accelCoeffM φ dφ dψ ddψ ddθ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
/-- Transforming `contactForceG` into $\mathcal{I}$ yields $(m L, m M, N)^{\mathsf{T}}$. -/
theorem rotGI_mulVec_contactForceG (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) :
    (rotGI ψ).mulVec (can.contactForceG ψ φ dψ dφ dθ ddψ ddφ ddθ) =
      ![can.mass * can.accelCoeffL φ dφ ddφ dψ dθ,
        can.mass * can.accelCoeffM φ dφ dψ ddψ ddθ, can.normalForce φ dφ ddφ] := by
  have hsc := Real.cos_sq_add_sin_sq ψ
  ext i; fin_cases i <;>
    simp only [rotGI_def, contactForceG_def, contactForceX_def, contactForceY_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination can.mass * can.accelCoeffL φ dφ ddφ dψ dθ * hsc
  · linear_combination can.mass * can.accelCoeffM φ dφ dψ ddψ ddθ * hsc
  · simp

/-! ### Rotational Newton–Euler Equations and Non-Dimensionalization -/
/-- Equivalence of body-frame Newton–Euler moment balance with the three dimensional scalar
equations of motion. -/
theorem rotational_newton_euler_iff (ψ φ dψ dφ dθ ddψ ddφ ddθ : ℝ) :
    can.inertiaMatrix.mulVec (bodyAngAccel φ dψ dφ ddψ ddφ ddθ) +
        frameAngVel φ dψ dφ ⨯₃ (can.inertiaMatrix.mulVec (bodyAngVel φ dψ dφ dθ)) =
      can.contactVecB ⨯₃
        ((rotGB ψ φ).mulVec (can.contactForceG ψ φ dψ dφ dθ ddψ ddφ ddθ)) ↔
      (((can.transverseInertia + can.mass * can.halfHeight ^ 2) * Real.sin φ -
          can.mass * can.halfHeight * can.radius * Real.cos φ) * ddψ -
        can.mass * can.halfHeight * can.radius * ddθ =
        (can.axialInertia - 2 * can.transverseInertia - 2 * can.mass * can.halfHeight ^ 2) *
          dψ * dφ * Real.cos φ + can.axialInertia * dφ * dθ -
        2 * can.mass * can.halfHeight * can.radius * dψ * dφ * Real.sin φ) ∧
      ((can.mass * can.radius ^ 2 + can.mass * can.halfHeight ^ 2 + can.transverseInertia) * ddφ =
        ((can.transverseInertia + can.mass * can.halfHeight ^ 2 - can.axialInertia -
            can.mass * can.radius ^ 2) * Real.sin φ * Real.cos φ -
          can.mass * can.radius * can.halfHeight * Real.cos (2 * φ)) * dψ ^ 2 -
        can.mass * can.gravity * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) -
        ((can.axialInertia + can.mass * can.radius ^ 2) * Real.sin φ +
          can.mass * can.radius * can.halfHeight * Real.cos φ) * dθ * dψ) ∧
      (((can.axialInertia + can.mass * can.radius ^ 2) * Real.cos φ -
          can.mass * can.radius * can.halfHeight * Real.sin φ) * ddψ +
        (can.axialInertia + can.mass * can.radius ^ 2) * ddθ =
        can.axialInertia * dψ * dφ * Real.sin φ + 2 * can.mass * can.radius * dψ * dφ *
          (can.radius * Real.sin φ + can.halfHeight * Real.cos φ)) := by
  rw [rotGB_def, ← Matrix.mulVec_mulVec, rotGI_mulVec_contactForceG]
  have hsc := Real.sin_sq_add_cos_sq φ; have hc2 := Real.cos_two_mul' φ
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [inertiaMatrix_def, bodyAngAccel_def, frameAngVel_def, bodyAngVel_def,
    contactVecB_def, rotIB_def, accelCoeffL_def, accelCoeffM_def, normalForce_def,
    cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    ↓reduceIte]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨e0, e1, e2⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · linear_combination h0
  · rw [hc2]; linear_combination -h1 -
      (can.mass * can.radius ^ 2 + can.mass * can.halfHeight ^ 2) * ddφ * hsc
  · linear_combination h2
  · linear_combination e0
  · rw [hc2] at e1; linear_combination -e1 -
      (can.mass * can.radius ^ 2 + can.mass * can.halfHeight ^ 2) * ddφ * hsc
  · linear_combination e2
/-- Right-hand side of the non-dimensional precession rate equation $\dot{\Psi} \sin\phi$. -/
def nondimPsiRHS (Ψ Θ Φ φ : ℝ) : ℝ := can.k * can.cP * Φ * Θ +
  ((can.k * can.cP - 2) * Real.cos φ - can.h * can.k * Real.sin φ) * Φ * Ψ
theorem nondimPsiRHS_def (Ψ Θ Φ φ : ℝ) : can.nondimPsiRHS Ψ Θ Φ φ = can.k * can.cP * Φ * Θ +
    ((can.k * can.cP - 2) * Real.cos φ - can.h * can.k * Real.sin φ) * Φ * Ψ := by rfl
/-- Right-hand side of the non-dimensional spin rate equation $\dot{\Theta} \sin\phi$. -/
def nondimThetaRHS (Ψ Θ Φ φ : ℝ) : ℝ :=
  (-can.k * can.cP * Real.cos φ + can.h * can.k * Real.sin φ) * Φ * Θ +
    (-can.k * can.cP * Real.cos φ ^ 2 - can.k * can.aP * Real.sin φ ^ 2 +
      can.h * can.k * Real.sin (2 * φ) + 2) * Φ * Ψ
theorem nondimThetaRHS_def (Ψ Θ Φ φ : ℝ) : can.nondimThetaRHS Ψ Θ Φ φ =
    (-can.k * can.cP * Real.cos φ + can.h * can.k * Real.sin φ) * Φ * Θ +
      (-can.k * can.cP * Real.cos φ ^ 2 - can.k * can.aP * Real.sin φ ^ 2 +
        can.h * can.k * Real.sin (2 * φ) + 2) * Φ * Ψ := by rfl
/-- Right-hand side of the non-dimensional nutation acceleration equation $\dot{\Phi}$. -/
def nondimPhiRHS (Ψ Θ φ : ℝ) : ℝ :=
  (((can.aP - can.cP) * Real.sin φ * Real.cos φ - can.h * Real.cos (2 * φ)) * Ψ ^ 2 -
      (can.cP * Real.sin φ + can.h * Real.cos φ) * Θ * Ψ +
      (can.h * Real.sin φ - Real.cos φ)) / (can.aP + 1)
theorem nondimPhiRHS_def (Ψ Θ φ : ℝ) : can.nondimPhiRHS Ψ Θ φ =
    (((can.aP - can.cP) * Real.sin φ * Real.cos φ - can.h * Real.cos (2 * φ)) * Ψ ^ 2 -
        (can.cP * Real.sin φ + can.h * Real.cos φ) * Θ * Ψ +
        (can.h * Real.sin φ - Real.cos φ)) / (can.aP + 1) := by rfl
/-- Non-dimensional radial horizontal acceleration $L / g$. -/
def nondimAccelL (dΦ Φ Ψ Θ φ : ℝ) : ℝ := -(Real.sin φ + can.h * Real.cos φ) * dΦ -
  (Real.cos φ - can.h * Real.sin φ) * Ψ ^ 2 - Θ * Ψ - (Real.cos φ - can.h * Real.sin φ) * Φ ^ 2
theorem nondimAccelL_def (dΦ Φ Ψ Θ φ : ℝ) : can.nondimAccelL dΦ Φ Ψ Θ φ =
    -(Real.sin φ + can.h * Real.cos φ) * dΦ - (Real.cos φ - can.h * Real.sin φ) * Ψ ^ 2 -
      Θ * Ψ - (Real.cos φ - can.h * Real.sin φ) * Φ ^ 2 := by rfl
/-- Non-dimensional tangential horizontal acceleration $M / g$. -/
def nondimAccelM (dΨ dΘ Φ Ψ φ : ℝ) : ℝ :=
  (Real.cos φ - can.h * Real.sin φ) * dΨ + dΘ - 2 * (Real.sin φ + can.h * Real.cos φ) * Φ * Ψ
theorem nondimAccelM_def (dΨ dΘ Φ Ψ φ : ℝ) : can.nondimAccelM dΨ dΘ Φ Ψ φ =
    (Real.cos φ - can.h * Real.sin φ) * dΨ + dΘ -
      2 * (Real.sin φ + can.h * Real.cos φ) * Φ * Ψ := by rfl
/-- Non-dimensional normal reaction $N / (m g)$. -/
def nondimNormalForce (dΦ Φ φ : ℝ) : ℝ :=
  1 + dΦ * (Real.cos φ - can.h * Real.sin φ) - Φ ^ 2 * (Real.sin φ + can.h * Real.cos φ)
theorem nondimNormalForce_def (dΦ Φ φ : ℝ) : can.nondimNormalForce dΦ Φ φ =
    1 + dΦ * (Real.cos φ - can.h * Real.sin φ) -
      Φ ^ 2 * (Real.sin φ + can.h * Real.cos φ) := by rfl
/-- Scaling relation `accelCoeffL = g * nondimAccelL`. -/
theorem accelCoeffL_eq_gravity_mul_nondimAccelL (dΦ Φ Ψ Θ φ : ℝ) :
    can.accelCoeffL φ (Φ / can.timeScale) (dΦ / can.timeScale ^ 2) (Ψ / can.timeScale)
        (Θ / can.timeScale) = can.gravity * can.nondimAccelL dΦ Φ Ψ Θ φ := by
  have hR := can.radius_pos.ne'; have hg := can.gravity_pos.ne'; have hT := can.timeScale_pos.ne'
  rw [accelCoeffL_def, nondimAccelL_def, h_def, timeScale_sq]
  field_simp [hT]; rw [timeScale_sq]; field_simp
/-- Scaling relation `accelCoeffM = g * nondimAccelM`. -/
theorem accelCoeffM_eq_gravity_mul_nondimAccelM (dΨ dΘ Φ Ψ φ : ℝ) :
    can.accelCoeffM φ (Φ / can.timeScale) (Ψ / can.timeScale) (dΨ / can.timeScale ^ 2)
        (dΘ / can.timeScale ^ 2) = can.gravity * can.nondimAccelM dΨ dΘ Φ Ψ φ := by
  have hR := can.radius_pos.ne'; have hg := can.gravity_pos.ne'; have hT := can.timeScale_pos.ne'
  rw [accelCoeffM_def, nondimAccelM_def, h_def, timeScale_sq]
  field_simp [hT]; rw [timeScale_sq]; field_simp
/-- Scaling relation `normalForce = m * g * nondimNormalForce`. -/
theorem normalForce_eq_mass_mul_gravity_mul_nondimNormalForce (dΦ Φ φ : ℝ) :
    can.normalForce φ (Φ / can.timeScale) (dΦ / can.timeScale ^ 2) =
      can.mass * can.gravity * can.nondimNormalForce dΦ Φ φ := by
  have hR := can.radius_pos.ne'; have hg := can.gravity_pos.ne'
  rw [normalForce_def, nondimNormalForce_def, h_def, div_pow, timeScale_sq]; field_simp
/-- Equivalence of the dimensional rotational equations with the non-dimensional system when
$\sin\phi \ne 0$. -/
theorem dimensional_eom_iff_nondim {Ψ Θ Φ dΨ dΘ dΦ φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    let dψ := Ψ / can.timeScale; let dφ := Φ / can.timeScale; let dθ := Θ / can.timeScale
    let ddψ := dΨ / can.timeScale ^ 2; let ddφ := dΦ / can.timeScale ^ 2
    let ddθ := dΘ / can.timeScale ^ 2
    ((((can.transverseInertia + can.mass * can.halfHeight ^ 2) * Real.sin φ -
          can.mass * can.halfHeight * can.radius * Real.cos φ) * ddψ -
        can.mass * can.halfHeight * can.radius * ddθ =
        (can.axialInertia - 2 * can.transverseInertia - 2 * can.mass * can.halfHeight ^ 2) *
          dψ * dφ * Real.cos φ + can.axialInertia * dφ * dθ -
        2 * can.mass * can.halfHeight * can.radius * dψ * dφ * Real.sin φ) ∧
      ((can.mass * can.radius ^ 2 + can.mass * can.halfHeight ^ 2 + can.transverseInertia) * ddφ =
        ((can.transverseInertia + can.mass * can.halfHeight ^ 2 - can.axialInertia -
            can.mass * can.radius ^ 2) * Real.sin φ * Real.cos φ -
          can.mass * can.radius * can.halfHeight * Real.cos (2 * φ)) * dψ ^ 2 -
        can.mass * can.gravity * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) -
        ((can.axialInertia + can.mass * can.radius ^ 2) * Real.sin φ +
          can.mass * can.radius * can.halfHeight * Real.cos φ) * dθ * dψ) ∧
      (((can.axialInertia + can.mass * can.radius ^ 2) * Real.cos φ -
          can.mass * can.radius * can.halfHeight * Real.sin φ) * ddψ +
        (can.axialInertia + can.mass * can.radius ^ 2) * ddθ =
        can.axialInertia * dψ * dφ * Real.sin φ + 2 * can.mass * can.radius * dψ * dφ *
          (can.radius * Real.sin φ + can.halfHeight * Real.cos φ))) ↔
      (dΨ * Real.sin φ = can.nondimPsiRHS Ψ Θ Φ φ ∧
        dΘ * Real.sin φ = can.nondimThetaRHS Ψ Θ Φ φ ∧ dΦ = can.nondimPhiRHS Ψ Θ φ) := by
  intro dψ dφ dθ ddψ ddφ ddθ
  have hm := can.mass_pos.ne'; have hR := can.radius_pos.ne'; have hg := can.gravity_pos.ne'
  have hT := can.timeScale_pos.ne'; have hT2 := can.timeScale_sq
  have hA_eq := can.transverseInertia_eq_a_dim; have hC_eq := can.axialInertia_eq_c_dim
  have hH_eq := can.halfHeight_eq_h_dim; have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  refine Iff.trans (b := ((can.aP * Real.sin φ - can.h * Real.cos φ) * dΨ - can.h * dΘ =
        (can.c - 2 * can.aP) * Ψ * Φ * Real.cos φ + can.c * Φ * Θ -
          2 * can.h * Ψ * Φ * Real.sin φ) ∧ dΦ = can.nondimPhiRHS Ψ Θ φ ∧
      ((can.cP * Real.cos φ - can.h * Real.sin φ) * dΨ + can.cP * dΘ =
        (can.cP + 1) * Ψ * Φ * Real.sin φ + 2 * can.h * Ψ * Φ * Real.cos φ)) ?_ ?_
  · dsimp only [dψ, dφ, dθ, ddψ, ddφ, ddθ]
    rw [nondimPhiRHS_def, eq_div_iff haP1, hA_eq, hC_eq, hH_eq, aP_def, cP_def]
    refine and_congr ?_ (and_congr ?_ ?_)
    · constructor <;> intro h <;> (field_simp [hT] at *; linear_combination h)
    · constructor <;> intro h
      · field_simp [hT] at h; rw [hT2] at h; field_simp at h; linear_combination h
      · field_simp [hT]; rw [hT2]; field_simp; linear_combination h
    · constructor <;> intro h <;> (field_simp [hT] at *; linear_combination h)
  · have hden' : can.a + can.c * (can.a + can.h ^ 2) ≠ 0 := by
      rw [← aP_def]; exact can.denom_k_pos.ne'
    have hsc := Real.sin_sq_add_cos_sq φ; have hs2φ := Real.sin_two_mul φ
    constructor
    · rintro ⟨e1, e2, e3⟩; rw [aP_def] at e1; rw [cP_def] at e3; refine ⟨?_, ?_, e2⟩
      · rw [nondimPsiRHS_def, k_def, aP_def, cP_def]; field_simp [hden']
        linear_combination (can.c + 1) * e1 + can.h * e3
      · rw [nondimThetaRHS_def, k_def, aP_def, cP_def, hs2φ]; field_simp [hden']
        linear_combination -((can.c + 1) * Real.cos φ - can.h * Real.sin φ) * e1 +
          ((can.a + can.h ^ 2) * Real.sin φ - can.h * Real.cos φ) * e3 +
          2 * (can.a + can.c * (can.a + can.h ^ 2)) * Φ * Ψ * hsc
    · rintro ⟨n1, n2, n3⟩; rw [nondimPsiRHS_def, k_def, aP_def, cP_def] at n1
      rw [nondimThetaRHS_def, k_def, aP_def, cP_def, hs2φ] at n2
      field_simp [hden'] at n1 n2; refine ⟨?_, n3, ?_⟩
      · apply mul_left_cancel₀ (mul_ne_zero hsin hden'); rw [aP_def]
        linear_combination ((can.a + can.h ^ 2) * Real.sin φ - can.h * Real.cos φ) * n1 -
          can.h * n2 + 2 * can.h * (can.a + can.c * (can.a + can.h ^ 2)) * Φ * Ψ * hsc
      · apply mul_left_cancel₀ (mul_ne_zero hsin hden'); rw [cP_def]
        linear_combination ((can.c + 1) * Real.cos φ - can.h * Real.sin φ) * n1 +
          (can.c + 1) * n2 - 2 * (can.c + 1) * (can.a + can.c * (can.a + can.h ^ 2)) * Φ * Ψ * hsc

/-! ### Planar Non-Spinning Subsystem (Inverted Compound Pendulum) -/
@[simp, grind =]
theorem nondimPhiRHS_zero_zero (φ : ℝ) :
    can.nondimPhiRHS 0 0 φ = (can.h * Real.sin φ - Real.cos φ) / (can.aP + 1) := by
  simp [nondimPhiRHS_def]
/-- Static rim-balancing nutation angle $\phi^* = \arctan(1 / h)$. -/
def balancingAngle : ℝ := Real.arctan (1 / can.h)
theorem balancingAngle_def : can.balancingAngle = Real.arctan (1 / can.h) := by rfl
/-- Natural inverted-pendulum frequency $\omega = \sqrt{\sqrt{h^2 + 1} / (a_p + 1)}$. -/
def pendulumFreq : ℝ := Real.sqrt (Real.sqrt (can.h ^ 2 + 1) / (can.aP + 1))
theorem pendulumFreq_def :
    can.pendulumFreq = Real.sqrt (Real.sqrt (can.h ^ 2 + 1) / (can.aP + 1)) := by rfl
/-- Positivity of $\omega > 0$. -/
theorem pendulumFreq_pos : 0 < can.pendulumFreq := by
  rw [pendulumFreq_def]
  exact Real.sqrt_pos_of_pos (div_pos (by positivity) (by linarith [can.aP_pos]))
/-- Shift identity $h \sin(x + \arctan(1 / h)) - \cos(x + \arctan(1 / h)) =
\sqrt{h^2 + 1} \sin x$. -/
theorem h_mul_sin_add_balancingAngle_sub_cos (x : ℝ) :
    can.h * Real.sin (x + can.balancingAngle) - Real.cos (x + can.balancingAngle) =
      Real.sqrt (can.h ^ 2 + 1) * Real.sin x := by
  have hh := can.h_pos; have hh2 : 0 < can.h ^ 2 + 1 := by positivity
  have hsq_eq : Real.sqrt (1 + (1 / can.h) ^ 2) = Real.sqrt (can.h ^ 2 + 1) / can.h := by
    calc Real.sqrt (1 + (1 / can.h) ^ 2) = Real.sqrt ((can.h ^ 2 + 1) / can.h ^ 2) := by
          congr 1; field_simp
      _ = Real.sqrt (can.h ^ 2 + 1) / can.h := by rw [Real.sqrt_div hh2.le, Real.sqrt_sq hh.le]
  rw [balancingAngle_def, Real.sin_add, Real.cos_add, Real.sin_arctan, Real.cos_arctan, hsq_eq]
  have hsq_ne := (Real.sqrt_pos_of_pos hh2).ne'; have hh_ne := hh.ne'
  field_simp; rw [Real.sq_sqrt hh2.le]; ring
/-- Under $\phi(t) = x(\omega t) + \arctan(1 / h)$, the planar non-spinning ODE reduces to
$x''(\omega t) = \sin(x(\omega t))$. -/
theorem planar_pendulum_ode_iff {x : ℝ → ℝ} {t ddx : ℝ}
    (hx : ∀ᶠ u in 𝓝 (can.pendulumFreq * t), DifferentiableAt ℝ x u)
    (hddx : HasDerivAt (deriv x) ddx (can.pendulumFreq * t)) :
    let φ := fun s ↦ x (can.pendulumFreq * s) + can.balancingAngle
    HasDerivAt (deriv φ) (can.pendulumFreq ^ 2 * ddx) t ∧
      (can.pendulumFreq ^ 2 * ddx = (can.h * Real.sin (φ t) - Real.cos (φ t)) / (can.aP + 1) ↔
        ddx = Real.sin (x (can.pendulumFreq * t))) := by
  intro φ; have hω2 : can.pendulumFreq ^ 2 = Real.sqrt (can.h ^ 2 + 1) / (can.aP + 1) := by
    rw [pendulumFreq_def]
    exact Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (by linarith [can.aP_pos]))
  have hcont : ContinuousAt (fun s ↦ can.pendulumFreq * s) t := by fun_prop
  have hderiv_ev : deriv φ =ᶠ[𝓝 t] fun s ↦ can.pendulumFreq * deriv x (can.pendulumFreq * s) := by
    filter_upwards [hcont.preimage_mem_nhds hx] with s hs
    have hmul : HasDerivAt (fun u ↦ can.pendulumFreq * u) can.pendulumFreq s := by
      simpa using (hasDerivAt_id s).const_mul can.pendulumFreq
    have hd := ((hs.hasDerivAt.comp s hmul).add_const can.balancingAngle).deriv
    dsimp only [Function.comp_apply] at hd; dsimp only [φ]; rw [hd]; ring
  have hmul_t : HasDerivAt (fun s ↦ can.pendulumFreq * s) can.pendulumFreq t := by
    simpa using (hasDerivAt_id t).const_mul can.pendulumFreq
  have hcomp : HasDerivAt (fun s ↦ can.pendulumFreq * deriv x (can.pendulumFreq * s))
      (can.pendulumFreq ^ 2 * ddx) t := by
    convert (hddx.comp t hmul_t).const_mul can.pendulumFreq using 1
    · ext s; simp [Function.comp_apply]
    · ring
  refine ⟨hcomp.congr_of_eventuallyEq hderiv_ev, ?_⟩
  rw [hω2, can.h_mul_sin_add_balancingAngle_sub_cos, div_mul_eq_mul_div]
  have hsq : Real.sqrt (can.h ^ 2 + 1) ≠ 0 := by positivity
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  rw [div_left_inj₀ haP1, mul_right_inj' hsq]

end KinematicsAndForces

end RockingCan
/-- First-integral conservation $\frac{1}{2} (x')^2 + \cos x = \text{const}$ for
$x'' = \sin x$. -/
theorem pendulum_first_integral_const {x : ℝ → ℝ} {τ : ℝ}
    (hx : DifferentiableAt ℝ x τ) (hddx : HasDerivAt (deriv x) (Real.sin (x τ)) τ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * deriv x s ^ 2 + Real.cos (x s)) 0 τ := by
  convert ((hddx.pow 2).const_mul (1 / 2 : ℝ)).add ((Real.hasDerivAt_cos (x τ)).comp τ
    hx.hasDerivAt) using 1
  · ext s; simp [Pi.add_apply, Pi.pow_apply, Function.comp_apply]
  · ring

/-- Repaired separated-variables quadrature for $x'' = \sin x$ (`main.tex` line 369): when
$-2\cos s + C_1 > 0$ on $(a, b)$ and $x_0, x \in (a, b)$, the time coordinate
$\tau(x) = \mathrm{sign}\int_{x_0}^x (-2\cos s + C_1)^{-1/2}\,\mathrm{d}s + C_2$ satisfies
$\frac{d\tau}{dx} = \mathrm{sign}(-2\cos x + C_1)^{-1/2}$. -/
theorem pendulum_inverse_quadrature_hasDerivAt {a b C₁ x₀ x : ℝ} (sign C₂ : ℝ)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hx : x ∈ Set.Ioo a b)
    (hpos : ∀ s ∈ Set.Ioo a b, 0 < -2 * Real.cos s + C₁) :
    HasDerivAt
      (fun u : ℝ ↦ sign * (∫ s in x₀..u, (-2 * Real.cos s + C₁) ^ (-1 / 2 : ℝ)) + C₂)
      (sign * (-2 * Real.cos x + C₁) ^ (-1 / 2 : ℝ)) x := by
  let f : ℝ → ℝ := fun s ↦ (-2 * Real.cos s + C₁) ^ (-1 / 2 : ℝ)
  have hcontOn : ContinuousOn f (Set.Ioo a b) := by
    refine ContinuousOn.rpow_const ?_ (fun s hs ↦ Or.inl (hpos s hs).ne')
    exact (Real.continuous_cos.continuousOn.const_mul (-2)).add continuousOn_const
  have hcontAt : ContinuousAt f x := hcontOn.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hint : IntervalIntegrable f MeasureTheory.volume x₀ x :=
    (hcontOn.mono (Set.ordConnected_Ioo.uIcc_subset hx₀ hx)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) MeasureTheory.volume :=
    hcontOn.stronglyMeasurableAtFilter isOpen_Ioo x hx
  exact ((intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt).const_mul sign).add_const
    C₂

/-- Inverting the repaired quadrature $\tau(x(t)) = t$ recovers the differential equation
$x''(\tau) = \sin(x(\tau))$ (`main.tex` line 369) on any open interval where
$-2\cos s + C_1 > 0$. -/
theorem pendulum_quadrature_inverse_ode {a b C₁ x₀ sign C₂ : ℝ} (hsign : sign ^ 2 = 1)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hpos : ∀ s ∈ Set.Ioo a b, 0 < -2 * Real.cos s + C₁)
    {x : ℝ → ℝ} {τ : ℝ} (hxτ : x τ ∈ Set.Ioo a b)
    (hx_diff : ∀ᶠ u in 𝓝 τ, DifferentiableAt ℝ x u)
    (hinv : ∀ᶠ u in 𝓝 τ,
      sign * (∫ s in x₀..(x u), (-2 * Real.cos s + C₁) ^ (-1 / 2 : ℝ)) + C₂ = u) :
    HasDerivAt (deriv x) (Real.sin (x τ)) τ := by
  let G : ℝ → ℝ := fun u ↦ sign * (∫ s in x₀..u, (-2 * Real.cos s + C₁) ^ (-1 / 2 : ℝ)) + C₂
  have hx_cont : ContinuousAt x τ := hx_diff.self_of_nhds.continuousAt
  have hx_mem : ∀ᶠ u in 𝓝 τ, x u ∈ Set.Ioo a b :=
    hx_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hxτ)
  have hderiv_ev : deriv x =ᶠ[𝓝 τ] fun u ↦ sign * Real.sqrt (-2 * Real.cos (x u) + C₁) := by
    have hinv_nhds : ∀ᶠ u in 𝓝 τ, ∀ᶠ v in 𝓝 u, G (x v) = v := eventually_eventually_nhds.mpr hinv
    filter_upwards [hx_diff, hx_mem, hinv_nhds] with u hu_diff hu_mem hu_inv
    have hG := pendulum_inverse_quadrature_hasDerivAt sign C₂ hx₀ hu_mem hpos
    have hcomp := hG.comp u hu_diff.hasDerivAt
    have hid : HasDerivAt (fun v ↦ G (x v)) 1 u := (hasDerivAt_id u).congr_of_eventuallyEq hu_inv
    have hmul : sign * (-2 * Real.cos (x u) + C₁) ^ (-1 / 2 : ℝ) * deriv x u = 1 :=
      hcomp.unique hid
    have hpos_u : 0 < -2 * Real.cos (x u) + C₁ := hpos (x u) hu_mem
    have hinv_sq : (-2 * Real.cos (x u) + C₁) ^ (-1 / 2 : ℝ) *
        Real.sqrt (-2 * Real.cos (x u) + C₁) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos_u]; norm_num
    calc deriv x u
        = (sign ^ 2) *
            (((-2 * Real.cos (x u) + C₁) ^ (-1 / 2 : ℝ) *
              Real.sqrt (-2 * Real.cos (x u) + C₁)) * deriv x u) := by
          rw [hsign, one_mul, hinv_sq, one_mul]
      _ = (sign * Real.sqrt (-2 * Real.cos (x u) + C₁)) *
            (sign * (-2 * Real.cos (x u) + C₁) ^ (-1 / 2 : ℝ) * deriv x u) := by ring
      _ = sign * Real.sqrt (-2 * Real.cos (x u) + C₁) := by rw [hmul, mul_one]
  have hpos_τ : 0 < -2 * Real.cos (x τ) + C₁ := hpos (x τ) hxτ
  have hrad : HasDerivAt (fun u ↦ -2 * Real.cos (x u) + C₁)
      (2 * Real.sin (x τ) * deriv x τ) τ := by
    have hcos := (Real.hasDerivAt_cos (x τ)).comp τ hx_diff.self_of_nhds.hasDerivAt
    convert ((hcos.const_mul (-2)).add_const C₁) using 1
    · ext u; simp [Function.comp_apply]
    · ring
  have hsq : HasDerivAt (fun u ↦ sign * Real.sqrt (-2 * Real.cos (x u) + C₁))
      (sign * ((2 * Real.sin (x τ) * deriv x τ) /
        (2 * Real.sqrt (-2 * Real.cos (x τ) + C₁)))) τ :=
    (hrad.sqrt hpos_τ.ne').const_mul sign
  have hderiv_τ : deriv x τ = sign * Real.sqrt (-2 * Real.cos (x τ) + C₁) :=
    hderiv_ev.self_of_nhds
  refine (hsq.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
  have hsr : Real.sqrt (-2 * Real.cos (x τ) + C₁) ≠ 0 := (Real.sqrt_pos.mpr hpos_τ).ne'
  rw [hderiv_τ]
  calc sign * ((2 * Real.sin (x τ) * (sign * Real.sqrt (-2 * Real.cos (x τ) + C₁))) /
        (2 * Real.sqrt (-2 * Real.cos (x τ) + C₁)))
      = sign ^ 2 * (Real.sin (x τ) *
          (2 * Real.sqrt (-2 * Real.cos (x τ) + C₁)) /
          (2 * Real.sqrt (-2 * Real.cos (x τ) + C₁))) := by ring
    _ = Real.sin (x τ) := by
          rw [hsign, one_mul, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hsr)]

/-! ### Discrepancy Counterexamples on `benchmarkCan` -/
/-- Reversing the rotation matrix product gives $\mathrm{R}_{\mathcal{G}\mathcal{I}}(\pi / 2)\,
\mathrm{R}_{\mathcal{I}\mathcal{B}}(\pi / 2) \ne \mathrm{R}_{\mathcal{G}\mathcal{B}}(\pi / 2,
\pi / 2)$. -/
theorem rotGI_mul_rotIB_ne_rotGB_benchmark :
    rotGI (Real.pi / 2) * rotIB (Real.pi / 2) ≠ rotGB (Real.pi / 2) (Real.pi / 2) := by
  intro h; have h02 := congr_fun (congr_fun h 0) 2
  simp [rotGB_def, rotGI_def, rotIB_def, Matrix.mul_apply, Fin.sum_univ_three] at h02
/-- Using $+M \sin\psi$ instead of $-M \sin\psi$ disagrees with the time derivative of the
$x^{\mathcal{G}}$-component of `comVelocity` on `RockingCan.benchmarkCan`. -/
theorem printed_comAccelX_ne_deriv_comVelX_benchmark :
    let ψ : ℝ → ℝ := fun _ ↦ Real.pi / 2; let φ : ℝ → ℝ := fun _ ↦ 0
    let θ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let L := RockingCan.benchmarkCan.accelCoeffL 0 0 0 0 0
    let M := RockingCan.benchmarkCan.accelCoeffM 0 0 0 0 1
    deriv (fun s ↦ RockingCan.benchmarkCan.comVelocity (ψ s) (φ s) (deriv ψ s) (deriv φ s)
      (deriv θ s) 0) 0 ≠ L * Real.cos (Real.pi / 2) + M * Real.sin (Real.pi / 2) := by
  intro ψ φ θ L M
  have hdθ : ∀ s, deriv θ s = s := fun s ↦ (by simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ) :
    HasDerivAt θ s s).deriv
  have hdψ : ∀ s, deriv ψ s = 0 := fun s ↦ (hasDerivAt_const s (Real.pi / 2)).deriv
  have hdφ : ∀ s, deriv φ s = 0 := fun s ↦ (hasDerivAt_const s (0 : ℝ)).deriv
  have hcom : (fun s ↦ RockingCan.benchmarkCan.comVelocity (ψ s) (φ s) (deriv ψ s) (deriv φ s)
      (deriv θ s) 0) = fun s ↦ -RockingCan.benchmarkCan.radius * s := by
    ext s; rw [RockingCan.comVelocity_def, hdψ, hdφ, hdθ]
    simp [ψ, φ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hd0 : deriv (fun s : ℝ ↦ -RockingCan.benchmarkCan.radius * s) 0 =
      -RockingCan.benchmarkCan.radius := by simp
  rw [hcom, hd0]; simp [L, M, RockingCan.accelCoeffL_def, RockingCan.accelCoeffM_def,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
/-- Omitting the inner square root in $\sqrt{\sqrt{h^2 + 1} / (a_p + 1)}$ disagrees with
`pendulumFreq` on `RockingCan.benchmarkCan`. -/
theorem printed_pendulumFreq_ne_benchmark :
    Real.sqrt ((RockingCan.benchmarkCan.h ^ 2 + 1) / (RockingCan.benchmarkCan.aP + 1)) ≠
      RockingCan.benchmarkCan.pendulumFreq := by
  intro h; have hsq := congr_arg (· ^ 2) h; have := RockingCan.benchmarkCan.aP_pos
  rw [RockingCan.pendulumFreq_def, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at hsq
  have h1 : RockingCan.benchmarkCan.h ^ 2 + 1 = Real.sqrt (RockingCan.benchmarkCan.h ^ 2 + 1) :=
    (div_left_inj₀ (by linarith)).mp hsq
  have h2 : 2 < RockingCan.benchmarkCan.h ^ 2 + 1 := by
    rw [RockingCan.h_def]; simp; norm_num
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ RockingCan.benchmarkCan.h ^ 2 + 1),
    Real.sqrt_nonneg (RockingCan.benchmarkCan.h ^ 2 + 1)]
/-- Discrepancy in `main.tex` line 369: literally taking
$x(\tau) = \int_0^\tau (-2\cos s + 3)^{-1/2}\,\mathrm{d}s + \pi / 2$ ($C_1 = 3, C_2 = \pi / 2$)
gives $x''(0) = 0 \ne 1 = \sin(x(0))$, so $\phi(t) = \phi^* + x(\omega t)$ fails
`eq01:nonlin_pendulum` on `RockingCan.benchmarkCan`. -/
theorem printed_pendulum_quadrature_ne_ode :
    let x : ℝ → ℝ := fun τ ↦
      (∫ s in (0 : ℝ)..τ, (-2 * Real.cos s + 3) ^ (-1 / 2 : ℝ)) + Real.pi / 2
    let φ : ℝ → ℝ := fun t ↦
      RockingCan.benchmarkCan.balancingAngle + x (RockingCan.benchmarkCan.pendulumFreq * t)
    deriv (deriv x) 0 ≠ Real.sin (x 0) ∧
      deriv (deriv φ) 0 ≠ RockingCan.benchmarkCan.nondimPhiRHS 0 0 (φ 0) := by
  intro x φ
  have hpos : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 < -2 * Real.cos s + 3 := fun s _ ↦ by
    linarith [Real.cos_le_one s]
  have hx_deriv : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt x ((-2 * Real.cos τ + 3) ^ (-1 / 2 : ℝ)) τ := fun τ hτ ↦ by
    simpa [x] using pendulum_inverse_quadrature_hasDerivAt 1 (Real.pi / 2)
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1) 1) hτ hpos
  have hdx_ev : deriv x =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ (-2 * Real.cos τ + 3) ^ (-1 / 2 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1) 1)]
      with τ hτ
    exact (hx_deriv τ hτ).deriv
  have hrad0 : HasDerivAt (fun τ : ℝ ↦ -2 * Real.cos τ + 3) 0 0 := by
    have hcos := (Real.hasDerivAt_cos (0 : ℝ)).const_mul (-2)
    simpa [Real.sin_zero] using hcos.add_const (3 : ℝ)
  have hdr0 : HasDerivAt (fun τ : ℝ ↦ (-2 * Real.cos τ + 3) ^ (-1 / 2 : ℝ)) 0 0 := by
    have hpow := hrad0.rpow_const (p := (-1 / 2 : ℝ))
      (Or.inl (by norm_num : -2 * Real.cos 0 + 3 ≠ 0))
    simpa using hpow
  have hddx0 : HasDerivAt (deriv x) 0 0 := hdr0.congr_of_eventuallyEq hdx_ev
  have hx0 : x 0 = Real.pi / 2 := by simp [x]
  have hne_x : deriv (deriv x) 0 ≠ Real.sin (x 0) := by
    rw [hddx0.deriv, hx0, Real.sin_pi_div_two]; norm_num
  have hx_diff : ∀ᶠ u in 𝓝 (RockingCan.benchmarkCan.pendulumFreq * 0),
      DifferentiableAt ℝ x u := by
    rw [mul_zero]
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1) 1)]
      with τ hτ
    exact (hx_deriv τ hτ).differentiableAt
  have hddx_at0 : HasDerivAt (deriv x) 0 (RockingCan.benchmarkCan.pendulumFreq * 0) := by
    simpa [mul_zero] using hddx0
  have hode := RockingCan.benchmarkCan.planar_pendulum_ode_iff hx_diff hddx_at0
  have hφ_eq : φ = fun s ↦ x (RockingCan.benchmarkCan.pendulumFreq * s) +
      RockingCan.benchmarkCan.balancingAngle := by ext s; simp [φ]; ring
  have hddφ0 : deriv (deriv φ) 0 = 0 := by
    rw [hφ_eq, hode.1.deriv, mul_zero]
  have hrhs0 : RockingCan.benchmarkCan.nondimPhiRHS 0 0 (φ 0) ≠ 0 := by
    rw [RockingCan.nondimPhiRHS_zero_zero,
      show φ 0 = x (RockingCan.benchmarkCan.pendulumFreq * 0) +
        RockingCan.benchmarkCan.balancingAngle by simp [φ]; ring,
      RockingCan.h_mul_sin_add_balancingAngle_sub_cos, mul_zero, hx0, Real.sin_pi_div_two, mul_one]
    have haP1 : 0 < RockingCan.benchmarkCan.aP + 1 := by linarith [RockingCan.benchmarkCan.aP_pos]
    positivity
  exact ⟨hne_x, by rw [hddφ0]; exact hrhs0.symm⟩

end Papers.arxiv_2302_08335
