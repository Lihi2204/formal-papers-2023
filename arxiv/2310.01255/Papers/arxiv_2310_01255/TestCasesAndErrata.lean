module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Idealised Test Case Fields, Thermodynamic Relations, and Shifted-Mesh Erratum Disproof

Analytical prognostic relations and idealised test-case fields from Sections 2.1, 5.1, and 5.2 of
Brown, Bendall, Boutle, Melvin, and Shipway (`arXiv:2310.01255`), together with a counterexample
disproving the literal index range printed in Section 4.5, Eq. (`\ref{eqn:shifted_mesh_operator}`).
All results use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_01255.exnerPressureEOS`: Ideal-gas Exner pressure EOS (Section 2.1).
- `Papers.arxiv_2310_01255.sphereDeformationalZonalWind`,
  `Papers.arxiv_2310_01255.sphereDeformationalMeridionalWind`: Spherical deformational wind
  (Section 5.1).
- `Papers.arxiv_2310_01255.greatCircleDistance`,
  `Papers.arxiv_2310_01255.sphereTestDryDensity`,
  `Papers.arxiv_2310_01255.sphereTestTracerMixingRatio`: Great-circle distance, dry density, and
  twin Gaussian-hill tracer mixing ratio (Section 5.1, Eq. `\ref{eqn:conservation_config}`).
- `Papers.arxiv_2310_01255.wetEquivalentPotentialTemp`: Wet equivalent potential temperature
  (Section 5.2, Eq. `\ref{equation:wet equivalent pot temp}`).
- `Papers.arxiv_2310_01255.printedShiftedDensityOp`,
  `Papers.arxiv_2310_01255.printedShiftedDensityOp_not_mass_conserving`,
  `Papers.arxiv_2310_01255.printedShiftedDensityOp_not_const_preserving`,
  `Papers.arxiv_2310_01255.printedShiftedDensityOp_three_layer_inbounds_not_const`,
  `Papers.arxiv_2310_01255.printedShiftedDensityOp_three_layer_no_mass_conservation`,
  `Papers.arxiv_2310_01255.printedShiftedDensityOp_three_layer_fails_conservation`,
  `Papers.arxiv_2310_01255.correctedShiftedDensityOp`,
  `Papers.arxiv_2310_01255.correctedShiftedDensityOp_three_layer_exact`: Shifted-mesh
  density operator erratum disproof and corrected formulation (Section 4.5, Eq.
  `\ref{eqn:shifted_mesh_operator}`).

## Source correspondence

- Section 2.1: Exner pressure equation of state.
- Section 4.5, Eq. (`\ref{eqn:shifted_mesh_operator}`): Shifted-mesh
  density operator $\mathcal{Q}$.
- Section 5.1, Eq. (`\ref{eqn:conservation_config}`):
  Spherical deformational flow and Gaussian-hill tracer test case.
- Section 5.2, Eq. (`\ref{equation:wet equivalent pot temp}`):
  Wet equivalent potential temperature.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_01255

section IdealGasEOS

/-- Ideal gas equation of state for Exner pressure $\Pi$ in Section 2.1:
$\Pi = \left(\rho_d R_d \theta (1 + m_v R_v / R_d) / p_0\right)^{R_d / (c_p + R_d)}$. -/
def exnerPressureEOS (R_d R_v c_p p_0 rho_d theta m_v : ℝ) : ℝ :=
  ((rho_d * R_d * theta * (1 + m_v * R_v / R_d)) / p_0) ^ (R_d / (c_p + R_d))

theorem exnerPressureEOS_def : exnerPressureEOS = fun R_d R_v c_p p_0 rho_d theta m_v =>
    ((rho_d * R_d * theta * (1 + m_v * R_v / R_d)) / p_0) ^ (R_d / (c_p + R_d)) := by rfl

@[simp] theorem exnerPressureEOS_apply (R_d R_v c_p p_0 rho_d theta m_v : ℝ) :
    exnerPressureEOS R_d R_v c_p p_0 rho_d theta m_v =
      ((rho_d * R_d * theta * (1 + m_v * R_v / R_d)) / p_0) ^ (R_d / (c_p + R_d)) := by rfl

/-- For physically positive gas constants, reference pressure, dry density, potential temperature,
and non-negative vapour mixing ratio, `exnerPressureEOS` is strictly positive. -/
theorem exnerPressureEOS_pos {R_d R_v c_p p_0 rho_d theta m_v : ℝ}
    (hRd : 0 < R_d) (hRv : 0 < R_v) (hp0 : 0 < p_0) (hrho : 0 < rho_d) (htheta : 0 < theta)
    (hmv : 0 ≤ m_v) : 0 < exnerPressureEOS R_d R_v c_p p_0 rho_d theta m_v := by
  rw [exnerPressureEOS_apply]
  apply Real.rpow_pos_of_pos
  have hmoist : 0 < 1 + m_v * R_v / R_d := by
    have : 0 ≤ m_v * R_v / R_d := div_nonneg (mul_nonneg hmv hRv.le) hRd.le
    linarith
  exact div_pos (mul_pos (mul_pos (mul_pos hrho hRd) htheta) hmoist) hp0

/-- In a dry atmosphere ($m_v = 0$), `exnerPressureEOS` reduces to
$(\rho_d R_d \theta / p_0)^{R_d / (c_p + R_d)}$. -/
theorem exnerPressureEOS_dry (R_d R_v c_p p_0 rho_d theta : ℝ) :
    exnerPressureEOS R_d R_v c_p p_0 rho_d theta 0 =
      ((rho_d * R_d * theta) / p_0) ^ (R_d / (c_p + R_d)) := by simp [exnerPressureEOS_apply]

/-- Increasing water-vapour mixing ratio at fixed positive $\rho_d$ and $\theta$ increases the
Exner pressure when $c_p > 0$ and $R_d > 0$. -/
theorem exnerPressureEOS_mono_moisture {R_d R_v c_p p_0 rho_d theta m₁ m₂ : ℝ}
    (hRd : 0 < R_d) (hRv : 0 < R_v) (hcp : 0 < c_p) (hp0 : 0 < p_0) (hrho : 0 < rho_d)
    (htheta : 0 < theta) (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) :
    exnerPressureEOS R_d R_v c_p p_0 rho_d theta m₁ ≤
      exnerPressureEOS R_d R_v c_p p_0 rho_d theta m₂ := by
  rw [exnerPressureEOS_apply, exnerPressureEOS_apply]
  apply Real.rpow_le_rpow
  · have hmoist : 0 ≤ 1 + m₁ * R_v / R_d := by
      have : 0 ≤ m₁ * R_v / R_d := div_nonneg (mul_nonneg hm₁ hRv.le) hRd.le
      linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrho.le hRd.le) htheta.le) hmoist) hp0.le
  · apply div_le_div_of_nonneg_right _ hp0.le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hrho.le hRd.le) htheta.le)
    have hdiv : m₁ * R_v / R_d ≤ m₂ * R_v / R_d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm₁₂ hRv.le) hRd.le
    linarith
  · exact div_nonneg hRd.le (by linarith)

end IdealGasEOS

section SphericalTransportTest

/-- Earth radius $R = 6.3781 \times 10^6\;\mathrm{m}$ in Section 5.1. -/
def earthRadiusMeters : ℝ := 6.3781e6
theorem earthRadiusMeters_def : earthRadiusMeters = 6.3781e6 := by rfl

/-- Simulation period $\tau = 2000\;\mathrm{s}$ in Section 5.1. -/
def sphereTestPeriodSec : ℝ := 2000
theorem sphereTestPeriodSec_def : sphereTestPeriodSec = 2000 := by rfl

/-- Zonal reference speed $u_0 = 2 \pi R / \tau$ for the spherical deformational flow. -/
def sphereU0 (R tau : ℝ) : ℝ := 2 * Real.pi * R / tau
theorem sphereU0_def : sphereU0 = fun R tau => 2 * Real.pi * R / tau := by rfl
@[simp] theorem sphereU0_apply (R tau : ℝ) : sphereU0 R tau = 2 * Real.pi * R / tau := by rfl

/-- Meridional reference speed $v_0 = R / \tau$ for the spherical deformational flow. -/
def sphereV0 (R tau : ℝ) : ℝ := R / tau
theorem sphereV0_def : sphereV0 = fun R tau => R / tau := by rfl
@[simp] theorem sphereV0_apply (R tau : ℝ) : sphereV0 R tau = R / tau := by rfl

/-- Zonal wind component $u(\lambda, \phi, t)$ of the spherical deformational flow (Section 5.1):
$u = u_0 \cos(\phi) - v_0 \cos(\pi t / \tau) \sin(\phi) \cos(\lambda - u_0 t / R)$. -/
def sphereDeformationalZonalWind (R tau lam phi t : ℝ) : ℝ :=
  sphereU0 R tau * Real.cos phi -
    sphereV0 R tau * Real.cos (Real.pi * t / tau) * Real.sin phi *
      Real.cos (lam - sphereU0 R tau * t / R)

theorem sphereDeformationalZonalWind_def :
    sphereDeformationalZonalWind = fun R tau lam phi t =>
      sphereU0 R tau * Real.cos phi -
        sphereV0 R tau * Real.cos (Real.pi * t / tau) * Real.sin phi *
          Real.cos (lam - sphereU0 R tau * t / R) := by rfl

@[simp] theorem sphereDeformationalZonalWind_apply (R tau lam phi t : ℝ) :
    sphereDeformationalZonalWind R tau lam phi t =
      sphereU0 R tau * Real.cos phi -
        sphereV0 R tau * Real.cos (Real.pi * t / tau) * Real.sin phi *
          Real.cos (lam - sphereU0 R tau * t / R) := by rfl

/-- Meridional wind component $v(\lambda, t)$ of the spherical deformational flow (Section 5.1):
$v = v_0 \cos(\pi t / \tau) \sin(\lambda - u_0 t / R)$. -/
def sphereDeformationalMeridionalWind (R tau lam t : ℝ) : ℝ :=
  sphereV0 R tau * Real.cos (Real.pi * t / tau) * Real.sin (lam - sphereU0 R tau * t / R)

theorem sphereDeformationalMeridionalWind_def : sphereDeformationalMeridionalWind =
    fun R tau lam t =>
      sphereV0 R tau * Real.cos (Real.pi * t / tau) * Real.sin (lam - sphereU0 R tau * t / R) := by
  rfl

@[simp] theorem sphereDeformationalMeridionalWind_apply (R tau lam t : ℝ) :
    sphereDeformationalMeridionalWind R tau lam t =
      sphereV0 R tau * Real.cos (Real.pi * t / tau) * Real.sin (lam - sphereU0 R tau * t / R) := by
  rfl

/-- At the half-period $t = \tau / 2$ ($\tau \neq 0$), the deformational wind has zero meridional
component and purely zonal solid-body rotation $u = u_0 \cos \phi$. -/
theorem sphereDeformationalWind_half_period {tau : ℝ} (htau : tau ≠ 0) (R lam phi : ℝ) :
    sphereDeformationalMeridionalWind R tau lam (tau / 2) = 0 ∧
      sphereDeformationalZonalWind R tau lam phi (tau / 2) = sphereU0 R tau * Real.cos phi := by
  have harg : Real.pi * (tau / 2) / tau = Real.pi / 2 := by field_simp
  simp [sphereDeformationalMeridionalWind_apply, sphereDeformationalZonalWind_apply, harg,
    Real.cos_pi_div_two]

/-- At the full period $t = \tau$ ($\tau \neq 0$, $R \neq 0$), the deformational velocity field
reverses its meridional deformation term relative to $t = 0$. -/
theorem sphereDeformationalWind_full_period {R tau : ℝ} (hR : R ≠ 0) (htau : tau ≠ 0)
    (lam phi : ℝ) :
    sphereDeformationalMeridionalWind R tau lam tau = -(sphereV0 R tau * Real.sin lam) ∧
      sphereDeformationalZonalWind R tau lam phi tau =
        sphereU0 R tau * Real.cos phi + sphereV0 R tau * Real.sin phi * Real.cos lam := by
  have hpi : Real.pi * tau / tau = Real.pi := mul_div_cancel_right₀ Real.pi htau
  have hshift : sphereU0 R tau * tau / R = 2 * Real.pi := by
    simp only [sphereU0_apply]; field_simp
  simp only [sphereDeformationalMeridionalWind_apply, sphereDeformationalZonalWind_apply, hpi,
    hshift, Real.cos_pi, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
  constructor <;> ring

/-- Euclidean inner product of unit spherical direction vectors at $(\lambda, \phi)$ and
$(\lambda_c, \phi_c)$ appearing inside the great-circle distance formula in Section 5.1. -/
def greatCircleDot (lam phi lam_c phi_c : ℝ) : ℝ :=
  Real.sin phi * Real.sin phi_c + Real.cos phi * Real.cos phi_c * Real.cos (lam - lam_c)

theorem greatCircleDot_def : greatCircleDot = fun lam phi lam_c phi_c =>
    Real.sin phi * Real.sin phi_c + Real.cos phi * Real.cos phi_c * Real.cos (lam - lam_c) := by
  rfl

@[simp] theorem greatCircleDot_apply (lam phi lam_c phi_c : ℝ) :
    greatCircleDot lam phi lam_c phi_c =
      Real.sin phi * Real.sin phi_c + Real.cos phi * Real.cos phi_c * Real.cos (lam - lam_c) := by
  rfl

/-- The spherical direction dot product always lies in $[-1, 1]$. -/
theorem greatCircleDot_mem_Icc (lam phi lam_c phi_c : ℝ) :
    greatCircleDot lam phi lam_c phi_c ∈ Set.Icc (-1) 1 := by
  rw [greatCircleDot_apply, Set.mem_Icc]
  set s1 := Real.sin phi; set s2 := Real.sin phi_c
  set c1 := Real.cos phi; set c2 := Real.cos phi_c; set cd := Real.cos (lam - lam_c)
  have h1 : s1 ^ 2 + c1 ^ 2 = 1 := Real.sin_sq_add_cos_sq phi
  have h2 : s2 ^ 2 + c2 ^ 2 = 1 := Real.sin_sq_add_cos_sq phi_c
  have hcd1 : -1 ≤ cd := Real.neg_one_le_cos (lam - lam_c)
  have hcd2 : cd ≤ 1 := Real.cos_le_one (lam - lam_c)
  by_cases hc : 0 ≤ c1 * c2
  · have := mul_le_mul_of_nonneg_left hcd1 hc
    have := mul_le_mul_of_nonneg_left hcd2 hc
    exact ⟨by nlinarith [sq_nonneg (s1 + s2), sq_nonneg (c1 - c2)],
      by nlinarith [sq_nonneg (s1 - s2), sq_nonneg (c1 - c2)]⟩
  · have hc' : c1 * c2 ≤ 0 := le_of_not_ge hc
    have := mul_le_mul_of_nonpos_left hcd2 hc'
    have := mul_le_mul_of_nonpos_left hcd1 hc'
    exact ⟨by nlinarith [sq_nonneg (s1 + s2), sq_nonneg (c1 + c2)],
      by nlinarith [sq_nonneg (s1 - s2), sq_nonneg (c1 + c2)]⟩

/-- Unit-sphere great-circle distance $L(\bm{x}, \bm{x}_c)$ between $(\lambda, \phi)$ and
$(\lambda_c, \phi_c)$ in Section 5.1. -/
def greatCircleDistance (lam phi lam_c phi_c : ℝ) : ℝ :=
  Real.arccos (greatCircleDot lam phi lam_c phi_c)

theorem greatCircleDistance_def : greatCircleDistance = fun lam phi lam_c phi_c =>
    Real.arccos (greatCircleDot lam phi lam_c phi_c) := by rfl

@[simp] theorem greatCircleDistance_apply (lam phi lam_c phi_c : ℝ) :
    greatCircleDistance lam phi lam_c phi_c = Real.arccos (greatCircleDot lam phi lam_c phi_c) := by
  rfl

/-- Great-circle distance is non-negative. -/
theorem greatCircleDistance_nonneg (lam phi lam_c phi_c : ℝ) :
    0 ≤ greatCircleDistance lam phi lam_c phi_c := Real.arccos_nonneg _

/-- Great-circle distance on the unit sphere is bounded above by $\pi$. -/
theorem greatCircleDistance_le_pi (lam phi lam_c phi_c : ℝ) :
    greatCircleDistance lam phi lam_c phi_c ≤ Real.pi := Real.arccos_le_pi _

/-- Great-circle distance from a point to itself vanishes. -/
theorem greatCircleDistance_self (lam phi : ℝ) :
    greatCircleDistance lam phi lam phi = 0 := by
  rw [greatCircleDistance_apply, greatCircleDot_apply, sub_self, Real.cos_zero, mul_one]
  have h1 : Real.sin phi * Real.sin phi + Real.cos phi * Real.cos phi = 1 := by
    simpa [sq] using Real.sin_sq_add_cos_sq phi
  rw [h1, Real.arccos_one]

/-- Great-circle distance is symmetric in its two spherical points. -/
theorem greatCircleDistance_symm (lam₁ phi₁ lam₂ phi₂ : ℝ) :
    greatCircleDistance lam₁ phi₁ lam₂ phi₂ = greatCircleDistance lam₂ phi₂ lam₁ phi₁ := by
  rw [greatCircleDistance_apply, greatCircleDistance_apply, greatCircleDot_apply,
    greatCircleDot_apply]
  have hcos : Real.cos (lam₁ - lam₂) = Real.cos (lam₂ - lam₁) := by
    rw [← Real.cos_neg (lam₁ - lam₂), neg_sub]
  rw [hcos]
  ring_nf

/-- Initial dry density profile $\rho_d = \rho_0 + (\rho_t - \rho_0) \cos \phi$ in Section 5.1,
Eq. (`\ref{eqn:conservation_config}`). -/
def sphereTestDryDensity (rho_0 rho_t phi : ℝ) : ℝ := rho_0 + (rho_t - rho_0) * Real.cos phi

theorem sphereTestDryDensity_def :
    sphereTestDryDensity = fun rho_0 rho_t phi => rho_0 + (rho_t - rho_0) * Real.cos phi := by rfl

@[simp] theorem sphereTestDryDensity_apply (rho_0 rho_t phi : ℝ) :
    sphereTestDryDensity rho_0 rho_t phi = rho_0 + (rho_t - rho_0) * Real.cos phi := by rfl

/-- Across latitudes $\phi \in [-\pi/2, \pi/2]$, when $\rho_0 \le \rho_t$, the initial dry
density lies in $[\rho_0, \rho_t]$. -/
theorem sphereTestDryDensity_mem_Icc {rho_0 rho_t phi : ℝ} (h : rho_0 ≤ rho_t)
    (hphi : phi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    sphereTestDryDensity rho_0 rho_t phi ∈ Set.Icc rho_0 rho_t := by
  rw [sphereTestDryDensity_apply, Set.mem_Icc]
  have hcos_nonneg : 0 ≤ Real.cos phi := Real.cos_nonneg_of_mem_Icc hphi
  have hcos_le_one : Real.cos phi ≤ 1 := Real.cos_le_one phi
  have hdiff : 0 ≤ rho_t - rho_0 := sub_nonneg.mpr h
  constructor <;> nlinarith

/-- For $\rho_0 = 0.5\;\mathrm{kg\,m^{-3}}$ and $\rho_t = 1.0\;\mathrm{kg\,m^{-3}}$, the initial
dry density is at least $0.5$ across $\phi \in [-\pi/2, \pi/2]$. -/
theorem sphereTestDryDensity_std_pos {phi : ℝ}
    (hphi : phi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    (0.5 : ℝ) ≤ sphereTestDryDensity 0.5 1.0 phi :=
  (sphereTestDryDensity_mem_Icc (by norm_num) hphi).1

/-- Initial twin Gaussian-hill tracer mixing ratio
$\overline{a}_Y = a_0 + a_t e^{-(L_{c_1}/R_{c_1})^2} + a_t e^{-(L_{c_2}/R_{c_2})^2}$
centred at $(-\pi/4, 0)$ and $(\pi/4, 0)$ in Section 5.1, Eq. (`\ref{eqn:conservation_config}`). -/
def sphereTestTracerMixingRatio (a_0 a_t R_c1 R_c2 lam phi : ℝ) : ℝ :=
  a_0 + a_t * Real.exp (-((greatCircleDistance lam phi (-(Real.pi / 4)) 0 / R_c1) ^ 2)) +
    a_t * Real.exp (-((greatCircleDistance lam phi (Real.pi / 4) 0 / R_c2) ^ 2))

theorem sphereTestTracerMixingRatio_def :
    sphereTestTracerMixingRatio = fun a_0 a_t R_c1 R_c2 lam phi =>
      a_0 + a_t * Real.exp (-((greatCircleDistance lam phi (-(Real.pi / 4)) 0 / R_c1) ^ 2)) +
        a_t * Real.exp (-((greatCircleDistance lam phi (Real.pi / 4) 0 / R_c2) ^ 2)) := by rfl

@[simp] theorem sphereTestTracerMixingRatio_apply (a_0 a_t R_c1 R_c2 lam phi : ℝ) :
    sphereTestTracerMixingRatio a_0 a_t R_c1 R_c2 lam phi =
      a_0 + a_t * Real.exp (-((greatCircleDistance lam phi (-(Real.pi / 4)) 0 / R_c1) ^ 2)) +
        a_t * Real.exp (-((greatCircleDistance lam phi (Real.pi / 4) 0 / R_c2) ^ 2)) := by rfl

/-- For $a_t \ge 0$, the Gaussian-hill tracer mixing ratio is at least $a_0$. -/
theorem sphereTestTracerMixingRatio_ge_base {a_t : ℝ} (hat : 0 ≤ a_t)
    (a_0 R_c1 R_c2 lam phi : ℝ) :
    a_0 ≤ sphereTestTracerMixingRatio a_0 a_t R_c1 R_c2 lam phi := by
  rw [sphereTestTracerMixingRatio_apply]
  have h1 : 0 ≤ a_t * Real.exp (-((greatCircleDistance lam phi (-(Real.pi / 4)) 0 / R_c1) ^ 2)) :=
    mul_nonneg hat (Real.exp_pos _).le
  have h2 : 0 ≤ a_t * Real.exp (-((greatCircleDistance lam phi (Real.pi / 4) 0 / R_c2) ^ 2)) :=
    mul_nonneg hat (Real.exp_pos _).le
  linarith

/-- For $a_0 = 0.5\;\mathrm{kg\,kg^{-1}}$ and $a_t = 1.0\;\mathrm{kg\,kg^{-1}}$, the initial
tracer mixing ratio satisfies $\overline{a}_Y \ge 0.5$ everywhere. -/
theorem sphereTestTracerMixingRatio_std_pos (R_c1 R_c2 lam phi : ℝ) :
    (0.5 : ℝ) ≤ sphereTestTracerMixingRatio 0.5 1.0 R_c1 R_c2 lam phi :=
  sphereTestTracerMixingRatio_ge_base (by norm_num) 0.5 R_c1 R_c2 lam phi

end SphericalTransportTest

section GravityWaveTest

/-- Wet equivalent potential temperature $\theta_e = \theta e^{L_v m_v / (c_p T)}$ defined in
Section 5.2 (, Eq. `\ref{equation:wet equivalent pot temp}`) with
constant latent heat $L_v$ and dry heat capacity $c_p$. -/
def wetEquivalentPotentialTemp (L_v c_p theta m_v T : ℝ) : ℝ :=
  theta * Real.exp (L_v * m_v / (c_p * T))

theorem wetEquivalentPotentialTemp_def : wetEquivalentPotentialTemp =
    fun L_v c_p theta m_v T => theta * Real.exp (L_v * m_v / (c_p * T)) := by rfl

@[simp] theorem wetEquivalentPotentialTemp_apply (L_v c_p theta m_v T : ℝ) :
    wetEquivalentPotentialTemp L_v c_p theta m_v T =
      theta * Real.exp (L_v * m_v / (c_p * T)) := by rfl

/-- In dry air ($m_v = 0$), the wet equivalent potential temperature coincides with $\theta$. -/
theorem wetEquivalentPotentialTemp_dry (L_v c_p theta T : ℝ) :
    wetEquivalentPotentialTemp L_v c_p theta 0 T = theta := by
  simp [wetEquivalentPotentialTemp_apply]

/-- Whenever dry potential temperature $\theta > 0$, $\theta_e > 0$. -/
theorem wetEquivalentPotentialTemp_pos {theta : ℝ} (htheta : 0 < theta) (L_v c_p m_v T : ℝ) :
    0 < wetEquivalentPotentialTemp L_v c_p theta m_v T := mul_pos htheta (Real.exp_pos _)

/-- For $L_v \ge 0$, $c_p > 0$, $\theta \ge 0$, $m_v \ge 0$, and $T > 0$, moistening increases
equivalent potential temperature above $\theta$. -/
theorem wetEquivalentPotentialTemp_ge_theta {L_v c_p theta m_v T : ℝ}
    (hL : 0 ≤ L_v) (hcp : 0 < c_p) (htheta : 0 ≤ theta) (hm : 0 ≤ m_v) (hT : 0 < T) :
    theta ≤ wetEquivalentPotentialTemp L_v c_p theta m_v T := by
  rw [wetEquivalentPotentialTemp_apply]
  have hexp : 1 ≤ Real.exp (L_v * m_v / (c_p * T)) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hL hm) (mul_pos hcp hT).le)
  nlinarith

end GravityWaveTest

section ShiftedMeshErratum

/-- Literal column formula printed in Section 4.5, Eq. (`\ref{eqn:shifted_mesh_operator}`):
for $N_k$ primary layers (`Fin N_k`) and $N_k + 1$ vertically-shifted layers (`Fin (N_k + 1)`),
bottom and top shifted cells use primary layers $0$ and $N_k - 1$ (1-based $1$ and $N_k$),
while interior shifted cells $0 < k < N_k$ (1-based $k \in [2, N_k]$) evaluate primary indices
$k$ and $k + 1$ (zero-padded when $k + 1 = N_k$). -/
def printedShiftedDensityOp {N_k : ℕ} (V : Fin N_k → ℝ) (Vtilde : Fin (N_k + 1) → ℝ)
    (rho : Fin N_k → ℝ) (k : Fin (N_k + 1)) : ℝ :=
  if k.val = 0 then if hN : 0 < N_k then (V ⟨0, hN⟩ / (2 * Vtilde k)) * rho ⟨0, hN⟩ else 0
  else if htop : k.val = N_k then
    if hN : 0 < N_k then (V ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ / (2 * Vtilde k)) *
      rho ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0
  else
    have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
    (rho ⟨k.val, hk⟩ * V ⟨k.val, hk⟩ + (if h1 : k.val + 1 < N_k then
      rho ⟨k.val + 1, h1⟩ * V ⟨k.val + 1, h1⟩ else 0)) / (2 * Vtilde k)

@[simp] theorem printedShiftedDensityOp_apply {N_k : ℕ} (V : Fin N_k → ℝ)
    (Vtilde : Fin (N_k + 1) → ℝ) (rho : Fin N_k → ℝ) (k : Fin (N_k + 1)) :
    printedShiftedDensityOp V Vtilde rho k =
      if k.val = 0 then if hN : 0 < N_k then (V ⟨0, hN⟩ / (2 * Vtilde k)) * rho ⟨0, hN⟩ else 0
      else if htop : k.val = N_k then
        if hN : 0 < N_k then (V ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ / (2 * Vtilde k)) *
          rho ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0
      else
        have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
        (rho ⟨k.val, hk⟩ * V ⟨k.val, hk⟩ + (if h1 : k.val + 1 < N_k then
          rho ⟨k.val + 1, h1⟩ * V ⟨k.val + 1, h1⟩ else 0)) / (2 * Vtilde k) := by rfl

/-- Defining formula for `printedShiftedDensityOp` as a function on `Fin (N_k + 1)`. -/
theorem printedShiftedDensityOp_def {N_k : ℕ} (V : Fin N_k → ℝ) (Vtilde : Fin (N_k + 1) → ℝ)
    (rho : Fin N_k → ℝ) :
    printedShiftedDensityOp V Vtilde rho = fun k =>
      if k.val = 0 then if hN : 0 < N_k then (V ⟨0, hN⟩ / (2 * Vtilde k)) * rho ⟨0, hN⟩ else 0
      else if htop : k.val = N_k then
        if hN : 0 < N_k then (V ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ / (2 * Vtilde k)) *
          rho ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0
      else
        have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
        (rho ⟨k.val, hk⟩ * V ⟨k.val, hk⟩ + (if h1 : k.val + 1 < N_k then
          rho ⟨k.val + 1, h1⟩ * V ⟨k.val + 1, h1⟩ else 0)) / (2 * Vtilde k) := by rfl

/-- Corrected shifted-mesh density operator $\mathcal{Q}[\rho]$ in which interior shifted levels
$0 < k < N_k$ (1-based $k \in [2, N_k]$) straddle primary levels $k - 1$ and $k$ rather than $k$
and $k + 1$. -/
def correctedShiftedDensityOp {N_k : ℕ} (V : Fin N_k → ℝ) (Vtilde : Fin (N_k + 1) → ℝ)
    (rho : Fin N_k → ℝ) (k : Fin (N_k + 1)) : ℝ :=
  if k.val = 0 then if hN : 0 < N_k then (V ⟨0, hN⟩ / (2 * Vtilde k)) * rho ⟨0, hN⟩ else 0
  else if htop : k.val = N_k then
    if hN : 0 < N_k then (V ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ / (2 * Vtilde k)) *
      rho ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0
  else
    have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
    have hk_pred : k.val - 1 < N_k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
    (rho ⟨k.val - 1, hk_pred⟩ * V ⟨k.val - 1, hk_pred⟩ + rho ⟨k.val, hk⟩ * V ⟨k.val, hk⟩) /
      (2 * Vtilde k)

@[simp] theorem correctedShiftedDensityOp_apply {N_k : ℕ} (V : Fin N_k → ℝ)
    (Vtilde : Fin (N_k + 1) → ℝ) (rho : Fin N_k → ℝ) (k : Fin (N_k + 1)) :
    correctedShiftedDensityOp V Vtilde rho k =
      if k.val = 0 then if hN : 0 < N_k then (V ⟨0, hN⟩ / (2 * Vtilde k)) * rho ⟨0, hN⟩ else 0
      else if htop : k.val = N_k then
        if hN : 0 < N_k then (V ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ / (2 * Vtilde k)) *
          rho ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0
      else
        have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
        have hk_pred : k.val - 1 < N_k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
        (rho ⟨k.val - 1, hk_pred⟩ * V ⟨k.val - 1, hk_pred⟩ + rho ⟨k.val, hk⟩ * V ⟨k.val, hk⟩) /
          (2 * Vtilde k) := by rfl

/-- Defining formula for `correctedShiftedDensityOp` as a function on `Fin (N_k + 1)`. -/
theorem correctedShiftedDensityOp_def {N_k : ℕ} (V : Fin N_k → ℝ) (Vtilde : Fin (N_k + 1) → ℝ)
    (rho : Fin N_k → ℝ) :
    correctedShiftedDensityOp V Vtilde rho = fun k =>
      if k.val = 0 then if hN : 0 < N_k then (V ⟨0, hN⟩ / (2 * Vtilde k)) * rho ⟨0, hN⟩ else 0
      else if htop : k.val = N_k then
        if hN : 0 < N_k then (V ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ / (2 * Vtilde k)) *
          rho ⟨N_k - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0
      else
        have hk : k.val < N_k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) htop
        have hk_pred : k.val - 1 < N_k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
        (rho ⟨k.val - 1, hk_pred⟩ * V ⟨k.val - 1, hk_pred⟩ + rho ⟨k.val, hk⟩ * V ⟨k.val, hk⟩) /
          (2 * Vtilde k) := by rfl

/-- Concrete erratum disproof (`\ref{eqn:shifted_mesh_operator}`): on a 2-layer column ($N_k = 2$)
with unit primary cell volumes $V = (1, 1)$, consistent midpoint shifted cell volumes
$\widetilde{V} = (1/2, 1, 1/2)$, and uniform unit density $\rho = (1, 1)$, the literal printed
formula `printedShiftedDensityOp` yields total shifted mass $3/2 \neq 2$, violating column mass
conservation. -/
theorem printedShiftedDensityOp_not_mass_conserving :
    let V : Fin 2 → ℝ := fun _ => 1
    let Vtilde : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
    let rho : Fin 2 → ℝ := fun _ => 1
    ∑ k : Fin 3, printedShiftedDensityOp V Vtilde rho k * Vtilde k ≠
      ∑ r : Fin 2, rho r * V r := by
  intro V Vtilde rho
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  simp [V, Vtilde, rho, printedShiftedDensityOp_apply]
  norm_num

/-- Concrete erratum disproof (`\ref{eqn:shifted_mesh_operator}`): on the same 2-layer column with
uniform unit density $\rho = (1, 1)$ and midpoint shifted cell volumes
$\widetilde{V} = (1/2, 1, 1/2)$, the literal printed formula evaluates to $1/2 \neq 1$ at the
interior shifted level $k = 1$, failing to preserve a constant density field. -/
theorem printedShiftedDensityOp_not_const_preserving :
    let V : Fin 2 → ℝ := fun _ => 1
    let Vtilde : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
    let rho : Fin 2 → ℝ := fun _ => 1
    printedShiftedDensityOp V Vtilde rho ⟨1, by decide⟩ ≠ 1 := by
  intro V Vtilde rho
  simp [V, Vtilde, rho, printedShiftedDensityOp_apply]

/-- On the same 2-layer column, the corrected operator `correctedShiftedDensityOp` with interior
primary indices $k - 1$ and $k$ preserves the constant unit density field across all three shifted
layers and conserves total column mass. -/
theorem correctedShiftedDensityOp_two_layer_exact :
    let V : Fin 2 → ℝ := fun _ => 1
    let Vtilde : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
    let rho : Fin 2 → ℝ := fun _ => 1
    (∀ k : Fin 3, correctedShiftedDensityOp V Vtilde rho k = 1) ∧
      ∑ k : Fin 3, correctedShiftedDensityOp V Vtilde rho k * Vtilde k =
        ∑ r : Fin 2, rho r * V r := by
  intro V Vtilde rho
  refine ⟨?_, ?_⟩
  · intro k; fin_cases k <;> simp [V, Vtilde, rho, correctedShiftedDensityOp_apply]
  · simp [Fin.sum_univ_three, V, Vtilde, rho, correctedShiftedDensityOp_apply]
    norm_num

/-- On a stretched 3-layer column ($N_k = 3$) with primary volumes $V = (3, 2, 1)$, consistent
midpoint shifted volumes $\widetilde{V} = (3/2, 5/2, 3/2, 1/2)$ ($\sum_r V_r = 6 = \sum_k
\widetilde{V}_k$), and uniform unit density $\rho = (1, 1, 1)$, the strictly interior shifted
level $k = 1$ (1-based $k = 2 \in [2, 3]$, referencing only in-bounds primary indices $1, 2 < 3$
with no out-of-bounds fallback) evaluates `printedShiftedDensityOp` to $3/5 \neq 1$, whereas
`correctedShiftedDensityOp` equals $1$ everywhere and conserves total column mass for every
$\rho$. -/
theorem printedShiftedDensityOp_three_layer_inbounds_not_const :
    let V : Fin 3 → ℝ := ![3, 2, 1]
    let Vtilde : Fin 4 → ℝ := ![3 / 2, 5 / 2, 3 / 2, 1 / 2]
    let rho : Fin 3 → ℝ := fun _ => 1
    (∑ r : Fin 3, V r = 6 ∧ ∑ k : Fin 4, Vtilde k = 6) ∧
      printedShiftedDensityOp V Vtilde rho ⟨1, by decide⟩ = 3 / 5 ∧
      printedShiftedDensityOp V Vtilde rho ⟨1, by decide⟩ ≠ 1 ∧
      (∀ k : Fin 4, correctedShiftedDensityOp V Vtilde rho k = 1) ∧
      (∀ rho' : Fin 3 → ℝ,
        ∑ k : Fin 4, correctedShiftedDensityOp V Vtilde rho' k * Vtilde k =
          ∑ r : Fin 3, rho' r * V r) := by
  intro V Vtilde rho
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three, V]; norm_num
  · simp [Fin.sum_univ_four, Vtilde]; norm_num
  · simp [V, Vtilde, rho, printedShiftedDensityOp_apply]; norm_num
  · simp [V, Vtilde, rho, printedShiftedDensityOp_apply]; norm_num
  · intro k
    fin_cases k <;> simp [V, Vtilde, rho, correctedShiftedDensityOp_apply] <;> norm_num
  · intro rho'
    simp [Fin.sum_univ_four, Fin.sum_univ_three, V, Vtilde, correctedShiftedDensityOp_apply]
    ring

/-- For any 3-layer operator $Q : (\mathrm{Fin}\;3 \to \mathbb{R}) \to (\mathrm{Fin}\;4 \to
\mathbb{R})$ agreeing with the strictly in-bounds boundary and interior formulas of Eq.
(`\ref{eqn:shifted_mesh_operator}`) on shifted levels $k \in \{0, 1, 3\}$ and whose top interior
entry $Q[\rho](2)$ is independent of the bottom primary value $\rho(0)$ (holding for any
boundary-ghost completion of the 1-based $k = 3$, 0-based $k = 2$ term), $Q$ cannot conserve
total column mass on both $\rho_1 = (1, 1, 1)$ and $\rho_2 = (2, 1, 1)$ for $V = (3, 2, 1)$ and
$\widetilde{V} = (3/2, 5/2, 3/2, 1/2)$. -/
theorem printedShiftedDensityOp_three_layer_no_mass_conservation
    (Q : (Fin 3 → ℝ) → (Fin 4 → ℝ)) :
    let V : Fin 3 → ℝ := ![3, 2, 1]
    let Vtilde : Fin 4 → ℝ := ![3 / 2, 5 / 2, 3 / 2, 1 / 2]
    let rho₁ : Fin 3 → ℝ := ![1, 1, 1]
    let rho₂ : Fin 3 → ℝ := ![2, 1, 1]
    (∀ rho : Fin 3 → ℝ, Q rho 0 = (rho 0 * V 0) / (2 * Vtilde 0)) →
      (∀ rho : Fin 3 → ℝ, Q rho 1 = (rho 1 * V 1 + rho 2 * V 2) / (2 * Vtilde 1)) →
      (∀ rho : Fin 3 → ℝ, Q rho 3 = (rho 2 * V 2) / (2 * Vtilde 3)) →
      (∀ rho rho' : Fin 3 → ℝ, rho' 1 = rho 1 → rho' 2 = rho 2 → Q rho' 2 = Q rho 2) →
      ∑ k : Fin 4, Q rho₁ k * Vtilde k ≠ ∑ r : Fin 3, rho₁ r * V r ∨
        ∑ k : Fin 4, Q rho₂ k * Vtilde k ≠ ∑ r : Fin 3, rho₂ r * V r := by
  intro V Vtilde rho₁ rho₂ h0 h1 h3 h2
  by_contra h
  push Not at h
  have hq2 : Q rho₂ 2 = Q rho₁ 2 := h2 rho₁ rho₂ rfl rfl
  have hm1 := h.1
  have hm2 := h.2
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue] at hm1 hm2
  rw [h0 rho₁, h1 rho₁, h3 rho₁] at hm1
  rw [h0 rho₂, h1 rho₂, h3 rho₂, hq2] at hm2
  simp [V, Vtilde, rho₁, rho₂] at hm1 hm2
  linarith

/-- The literal printed operator `printedShiftedDensityOp` satisfies all hypotheses of
`printedShiftedDensityOp_three_layer_no_mass_conservation`, hence violates column mass
conservation on at least one of $\rho_1 = (1, 1, 1)$ or $\rho_2 = (2, 1, 1)$. -/
theorem printedShiftedDensityOp_three_layer_fails_conservation :
    let V : Fin 3 → ℝ := ![3, 2, 1]
    let Vtilde : Fin 4 → ℝ := ![3 / 2, 5 / 2, 3 / 2, 1 / 2]
    let rho₁ : Fin 3 → ℝ := ![1, 1, 1]
    let rho₂ : Fin 3 → ℝ := ![2, 1, 1]
    ∑ k : Fin 4, printedShiftedDensityOp V Vtilde rho₁ k * Vtilde k ≠
        ∑ r : Fin 3, rho₁ r * V r ∨
      ∑ k : Fin 4, printedShiftedDensityOp V Vtilde rho₂ k * Vtilde k ≠
        ∑ r : Fin 3, rho₂ r * V r := by
  intro V Vtilde rho₁ rho₂
  apply printedShiftedDensityOp_three_layer_no_mass_conservation (printedShiftedDensityOp V Vtilde)
  · intro rho; simp [printedShiftedDensityOp_apply, V, Vtilde]; ring
  · intro rho; simp [printedShiftedDensityOp_apply, V, Vtilde]
  · intro rho; simp [printedShiftedDensityOp_apply, V, Vtilde]
  · intro rho rho' _ h2
    simp [printedShiftedDensityOp_apply, h2]

/-- On the stretched 3-layer column ($V = (3, 2, 1)$, $\widetilde{V} = (3/2, 5/2, 3/2, 1/2)$),
`correctedShiftedDensityOp` preserves every constant density field $c \in \mathbb{R}$ across
all four shifted layers and conserves total column mass for every primary density profile
$\rho$. -/
theorem correctedShiftedDensityOp_three_layer_exact :
    let V : Fin 3 → ℝ := ![3, 2, 1]
    let Vtilde : Fin 4 → ℝ := ![3 / 2, 5 / 2, 3 / 2, 1 / 2]
    (∀ (c : ℝ) (k : Fin 4), correctedShiftedDensityOp V Vtilde (fun _ => c) k = c) ∧
      (∀ rho : Fin 3 → ℝ,
        ∑ k : Fin 4, correctedShiftedDensityOp V Vtilde rho k * Vtilde k =
          ∑ r : Fin 3, rho r * V r) := by
  intro V Vtilde
  refine ⟨?_, ?_⟩
  · intro c k
    fin_cases k <;> simp [V, Vtilde, correctedShiftedDensityOp_apply] <;> ring
  · intro rho
    simp [Fin.sum_univ_four, Fin.sum_univ_three, V, Vtilde, correctedShiftedDensityOp_apply]
    ring

end ShiftedMeshErratum

end Papers.arxiv_2310_01255
