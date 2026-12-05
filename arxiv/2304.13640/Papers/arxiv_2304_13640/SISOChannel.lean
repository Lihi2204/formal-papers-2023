module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Abdulhamid N. M. Ansari,
   Maurizio Magarini, "Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive
   Molecular Communication Channels", arXiv:2304.13640 (v1), https://arxiv.org/abs/2304.13640.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Single-Input Single-Output (SISO) Diffusive Molecular Communication Channel

Formalization of Section II-A (`sec:system_model`) of Vakilipoor, Ansari, and Magarini,
*Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive Molecular Communication
Channels* (`arXiv:2304.13640v1`):

- **Fick's second law in 3D spherical symmetry** (`eq:2nd Fick`): radial Laplacian operator
  `radialLaplacian` and verification that the 3D absorbing-sphere concentration profile satisfies
  `∂p/∂t = D ∇²p` on `(R, ∞) × (0, ∞)`.
- **SISO hitting rate and absorption rate** (`eq:imp_SISO`, `eq:n_R(t)`): `sisoHittingRate`
  `f(d, R, D, t)` and `sisoAbsorptionRate` `n(N_T, d, R, D, t) = N_T * f(d, R, D, t)`.
- **Cumulative absorbed molecules** (`eq:integ`): `sisoCumulativeAbsorbed`
  `N(t) = (N_T * R / d) * erfc ((d - R) / (2 * √(D * t)))`, proved equal to the improper time
  integral `∫ u in Set.Ioc 0 t, n(u)` (`sisoCumulativeAbsorbed_eq_integral`).
- **Laplace-domain channel transfer function**: `laplaceHittingRate`
  `f̂(d, R, D, s) = (R / d) * exp (-(d - R) * √(s / D))`, proved equal to
  `∫ t in Set.Ioi 0, exp (-s * t) * f(d, R, D, t)` (`sisoHittingRate_laplace`).

## Main declarations

- `radialLaplacian`, `absorbingSphereConc`, `absorbingSphereConc_satisfies_fick`: Fick's second law
  (Eq. 1) in 3D radial coordinates.
- `sisoHittingRate`, `sisoAbsorptionRate`, `sisoCumulativeAbsorbed`: SISO impulse response (Eq. 2),
  absorption rate (Eq. 3), and cumulative absorbed molecule count (Eqs. 4–5).
- `sisoCumulativeAbsorbed_eq_integral`: fundamental theorem of calculus identity
  `∫ u in Set.Ioc 0 t, sisoAbsorptionRate N_T d R D u = sisoCumulativeAbsorbed N_T d R D t`.
- `laplaceHittingRate`, `sisoHittingRate_laplace`, `sisoCumulativeAbsorbed_laplace`: exact
  Laplace transforms of the SISO hitting rate and cumulative absorbed molecule count.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_13640

/-! ### Fick's second law in 3D radial coordinates (Eq. 1) -/

/-- Radial part of the 3D Laplacian `∇²p(r) = p''(r) + (2 / r) p'(r)` in spherical symmetry
(Eq. 1 of `arXiv:2304.13640v1`). -/
def radialLaplacian (p : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv p) r + (2 / r) * deriv p r

/-- Unfolding lemma for `radialLaplacian`. -/
theorem radialLaplacian_def (p : ℝ → ℝ) (r : ℝ) :
    radialLaplacian p r = deriv (deriv p) r + (2 / r) * deriv p r := rfl

/-- Fundamental 3D absorbing-sphere concentration kernel at radius `r > R` and time `t > 0`
for an impulsive point release at distance `d > R` from the sphere center. -/
def absorbingSphereConc (N_T d R D r t : ℝ) : ℝ :=
  if 0 < t then
    (N_T / (4 * Real.pi * d * r * Real.sqrt (4 * Real.pi * D * t))) *
      (Real.exp (-((r - d) ^ 2) / (4 * D * t)) -
        Real.exp (-((r + d - 2 * R) ^ 2) / (4 * D * t)))
  else 0

/-- Unfolding lemma for `absorbingSphereConc` at positive times `0 < t`. -/
theorem absorbingSphereConc_of_pos {N_T d R D r t : ℝ} (ht : 0 < t) :
    absorbingSphereConc N_T d R D r t =
      (N_T / (4 * Real.pi * d * r * Real.sqrt (4 * Real.pi * D * t))) *
        (Real.exp (-((r - d) ^ 2) / (4 * D * t)) -
          Real.exp (-((r + d - 2 * R) ^ 2) / (4 * D * t))) := by
  simp [absorbingSphereConc, ht]

/-- Boundary vanishing of the absorbing-sphere concentration at `r = R` for `0 < t`. -/
theorem absorbingSphereConc_at_boundary {N_T d R D t : ℝ} (ht : 0 < t) :
    absorbingSphereConc N_T d R D R t = 0 := by
  rw [absorbingSphereConc_of_pos ht]
  have hsq : (R + d - 2 * R) ^ 2 = (R - d) ^ 2 := by ring
  rw [hsq, sub_self, mul_zero]

/-- Auxiliary 1D Gaussian fundamental solution `G(x, t) = exp(-x^2 / (4 D t)) / √(4 π D t)`. -/
private def heatKernel1D (D x t : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / (4 * D * t)) / Real.sqrt (4 * Real.pi * D * t)

private theorem hasDerivAt_heatKernel1D_space {D x t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun y ↦ heatKernel1D D y t)
      (-(x / (2 * D * t)) * heatKernel1D D x t) x := by
  have h4Dt : 4 * D * t ≠ 0 := by positivity
  have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / (4 * D * t)) (-(2 * x) / (4 * D * t)) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 x).neg.div_const (4 * D * t))
  have hexp : HasDerivAt (fun y ↦ Real.exp (-(y ^ 2) / (4 * D * t)))
      (Real.exp (-(x ^ 2) / (4 * D * t)) * (-(2 * x) / (4 * D * t))) x :=
    Real.hasDerivAt_exp _ |>.comp x hsq
  refine (hexp.div_const (Real.sqrt (4 * Real.pi * D * t))).congr_deriv ?_
  unfold heatKernel1D
  field_simp [h4Dt]
  ring

private theorem hasDerivAt_heatKernel1D_space2 {D x t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ heatKernel1D D z t) y)
      (((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) * heatKernel1D D x t) x := by
  have h4Dt : 4 * D * t ≠ 0 := by positivity
  have heq : (fun y ↦ deriv (fun z ↦ heatKernel1D D z t) y) =
      fun y ↦ -(y / (2 * D * t)) * heatKernel1D D y t := by
    ext y
    exact (hasDerivAt_heatKernel1D_space hD ht).deriv
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (2 * D * t))) (-(1 / (2 * D * t))) x := by
    refine ((hasDerivAt_id x).div_const (2 * D * t)).neg.congr_deriv ?_
    ring
  have hprod := hlin.fun_mul (hasDerivAt_heatKernel1D_space hD ht)
  refine hprod.congr_deriv ?_
  field_simp [h4Dt]
  ring

private theorem hasDerivAt_heatKernel1D_time {D x t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun u ↦ heatKernel1D D x u)
      (D * ((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) * heatKernel1D D x t) t := by
  have h4Dt : 4 * D * t ≠ 0 := by positivity
  have hpiDt : 0 < 4 * Real.pi * D * t := by positivity
  have harg : HasDerivAt (fun u : ℝ ↦ -(x ^ 2) / (4 * D * u))
      ((x ^ 2) / (4 * D * t ^ 2)) t := by
    have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have hmul : HasDerivAt (fun u : ℝ ↦ (-(x ^ 2) / (4 * D)) * u⁻¹)
        ((-(x ^ 2) / (4 * D)) * (-(t ^ 2)⁻¹)) t := hinv.const_mul _
    convert hmul using 1
    · ext u; ring
    · field_simp [h4Dt]
  have hexp : HasDerivAt (fun u ↦ Real.exp (-(x ^ 2) / (4 * D * u)))
      (Real.exp (-(x ^ 2) / (4 * D * t)) * ((x ^ 2) / (4 * D * t ^ 2))) t :=
    Real.hasDerivAt_exp _ |>.comp t harg
  have hlin : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi * D * u) (4 * Real.pi * D) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (4 * Real.pi * D * u))
      ((4 * Real.pi * D) / (2 * Real.sqrt (4 * Real.pi * D * t))) t :=
    hlin.sqrt hpiDt.ne'
  have hdiv := hexp.fun_div hsqrt (Real.sqrt_ne_zero'.mpr hpiDt)
  refine hdiv.congr_deriv ?_
  unfold heatKernel1D
  have hsq : Real.sqrt (4 * Real.pi * D * t) ^ 2 = 4 * Real.pi * D * t :=
    Real.sq_sqrt hpiDt.le
  have hsq' : Real.sqrt (4 * D * t * Real.pi) ^ 2 = 4 * D * t * Real.pi :=
    Real.sq_sqrt (by positivity)
  field_simp [h4Dt, Real.sqrt_ne_zero'.mpr hpiDt]
  nlinarith [hsq, hsq', Real.pi_pos]

/-- Fick's second law (Eq. 1): `absorbingSphereConc` satisfies
`∂p/∂t = D ∇²p(r, t)` for `r > 0` and `t > 0`. -/
theorem absorbingSphereConc_satisfies_fick {N_T d R D r t : ℝ}
    (hD : 0 < D) (hr : 0 < r) (ht : 0 < t) :
    deriv (fun u ↦ absorbingSphereConc N_T d R D r u) t =
      D * radialLaplacian (fun ρ ↦ absorbingSphereConc N_T d R D ρ t) r := by
  let c := N_T / (4 * Real.pi * d)
  let φ : ℝ → ℝ → ℝ := fun ρ u ↦ heatKernel1D D (ρ - d) u - heatKernel1D D (ρ + d - 2 * R) u
  have hφ_eq : ∀ ρ u, 0 < u → absorbingSphereConc N_T d R D ρ u = c * (ρ⁻¹ * φ ρ u) := by
    intro ρ u hu
    rw [absorbingSphereConc_of_pos hu]
    dsimp [c, φ, heatKernel1D]
    ring
  have htime_ev : (fun u ↦ absorbingSphereConc N_T d R D r u) =ᶠ[𝓝 t]
      fun u ↦ c * (r⁻¹ * φ r u) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact hφ_eq r u hu
  have hφ_t : HasDerivAt (fun u ↦ φ r u)
      (D * ((((r - d) ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) * heatKernel1D D (r - d) t -
        (((r + d - 2 * R) ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) *
          heatKernel1D D (r + d - 2 * R) t)) t := by
    refine ((hasDerivAt_heatKernel1D_time hD ht).fun_sub
      (hasDerivAt_heatKernel1D_time hD ht)).congr_deriv ?_
    ring
  have h_lhs : deriv (fun u ↦ absorbingSphereConc N_T d R D r u) t =
      c * (r⁻¹ * (D * ((((r - d) ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) *
        heatKernel1D D (r - d) t -
        (((r + d - 2 * R) ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) *
          heatKernel1D D (r + d - 2 * R) t))) := by
    rw [htime_ev.deriv_eq]
    exact ((hφ_t.const_mul r⁻¹).const_mul c).deriv
  have hshift1 : ∀ ρ, deriv (fun z ↦ heatKernel1D D z t) (ρ - d) =
      -((ρ - d) / (2 * D * t)) * heatKernel1D D (ρ - d) t :=
    fun ρ ↦ (hasDerivAt_heatKernel1D_space hD ht).deriv
  have hshift2 : ∀ ρ, deriv (fun z ↦ heatKernel1D D z t) (ρ + d - 2 * R) =
      -((ρ + d - 2 * R) / (2 * D * t)) * heatKernel1D D (ρ + d - 2 * R) t :=
    fun ρ ↦ (hasDerivAt_heatKernel1D_space hD ht).deriv
  have hφ_r1 : ∀ ρ, HasDerivAt (fun z ↦ φ z t)
      (-((ρ - d) / (2 * D * t)) * heatKernel1D D (ρ - d) t -
        (-((ρ + d - 2 * R) / (2 * D * t)) * heatKernel1D D (ρ + d - 2 * R) t)) ρ := by
    intro ρ
    have hd1 := (hasDerivAt_heatKernel1D_space (x := ρ - d) hD ht).comp ρ
      ((hasDerivAt_id ρ).sub_const d)
    have hd2 := (hasDerivAt_heatKernel1D_space (x := ρ + d - 2 * R) hD ht).comp ρ
      (((hasDerivAt_id ρ).add_const d).sub_const (2 * R))
    simpa [φ, Function.comp_def] using hd1.fun_sub hd2
  have hφ_r2 : HasDerivAt (fun ρ ↦ deriv (fun z ↦ φ z t) ρ)
      ((((r - d) ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) * heatKernel1D D (r - d) t -
        (((r + d - 2 * R) ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) *
          heatKernel1D D (r + d - 2 * R) t) r := by
    have heq_d : (fun ρ ↦ deriv (fun z ↦ φ z t) ρ) = fun ρ ↦
        deriv (fun z ↦ heatKernel1D D z t) (ρ - d) -
          deriv (fun z ↦ heatKernel1D D z t) (ρ + d - 2 * R) := by
      ext ρ
      rw [(hφ_r1 ρ).deriv, hshift1 ρ, hshift2 ρ]
    rw [heq_d]
    have hd1 := (hasDerivAt_heatKernel1D_space2 (x := r - d) hD ht).comp r
      ((hasDerivAt_id r).sub_const d)
    have hd2 := (hasDerivAt_heatKernel1D_space2 (x := r + d - 2 * R) hD ht).comp r
      (((hasDerivAt_id r).add_const d).sub_const (2 * R))
    simpa [Function.comp_def] using hd1.fun_sub hd2
  have hp_r_eq : (fun ρ ↦ absorbingSphereConc N_T d R D ρ t) =
      fun ρ ↦ c * (ρ⁻¹ * φ ρ t) := by
    ext ρ
    exact hφ_eq ρ t ht
  have hp_r1 : ∀ ρ, 0 < ρ → HasDerivAt (fun z ↦ absorbingSphereConc N_T d R D z t)
      (c * (-(ρ ^ 2)⁻¹ * φ ρ t + ρ⁻¹ * deriv (fun z ↦ φ z t) ρ)) ρ := by
    intro ρ hρ
    rw [hp_r_eq]
    have hprod := (hasDerivAt_inv hρ.ne').fun_mul (hφ_r1 ρ)
    rw [(hφ_r1 ρ).deriv]
    exact hprod.const_mul c
  have hp_r1_ev : (fun ρ ↦ deriv (fun z ↦ absorbingSphereConc N_T d R D z t) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ c * (-(ρ ^ 2)⁻¹ * φ ρ t + ρ⁻¹ * deriv (fun z ↦ φ z t) ρ) := by
    filter_upwards [eventually_gt_nhds hr] with ρ hρ
    exact (hp_r1 ρ hρ).deriv
  have h_inv_sq : HasDerivAt (fun ρ : ℝ ↦ -(ρ ^ 2)⁻¹) (2 * r⁻¹ ^ 3) r := by
    have h1 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).neg
    refine h1.congr_deriv ?_
    field_simp [hr.ne']
    ring
  have hp_r2 : deriv (deriv (fun ρ ↦ absorbingSphereConc N_T d R D ρ t)) r =
      c * ((2 * r⁻¹ ^ 3 * φ r t + -(r ^ 2)⁻¹ * deriv (fun z ↦ φ z t) r) +
        (-(r ^ 2)⁻¹ * deriv (fun z ↦ φ z t) r +
          r⁻¹ * deriv (fun ρ ↦ deriv (fun z ↦ φ z t) ρ) r)) := by
    rw [hp_r1_ev.deriv_eq]
    have hprod1 := h_inv_sq.fun_mul (hφ_r1 r)
    have hprod2 := (hasDerivAt_inv hr.ne').fun_mul hφ_r2
    have hsum := ((hprod1.fun_add hprod2).const_mul c).deriv
    rw [(hφ_r1 r).deriv] at hsum
    rw [(hφ_r1 r).deriv, hφ_r2.deriv]
    exact hsum
  rw [h_lhs, radialLaplacian_def, hp_r2, (hp_r1 r hr).deriv, hφ_r2.deriv]
  have h4Dt : 4 * D * t ≠ 0 := by positivity
  field_simp [hr.ne', h4Dt]
  ring

/-! ### SISO hitting rate, absorption rate, and cumulative absorption (Eqs. 2–5) -/

/-- Channel impulse response (hitting rate) `f(d, t)` of a diffusive MC channel with a single
spherical fully absorbing (FA) receiver of radius `R` centered at distance `d` from the point
transmitter (Eq. 2 of `arXiv:2304.13640v1`), extended by `0` for `t ≤ 0`. -/
def sisoHittingRate (d R D t : ℝ) : ℝ :=
  if 0 < t then
    (R * (d - R) / (d * Real.sqrt (4 * Real.pi * D * t ^ 3))) *
      Real.exp (-((d - R) ^ 2) / (4 * D * t))
  else 0

/-- Unfolding lemma for `sisoHittingRate` at positive time `0 < t`. -/
theorem sisoHittingRate_of_pos {d R D t : ℝ} (ht : 0 < t) :
    sisoHittingRate d R D t =
      (R * (d - R) / (d * Real.sqrt (4 * Real.pi * D * t ^ 3))) *
        Real.exp (-((d - R) ^ 2) / (4 * D * t)) := by
  simp [sisoHittingRate, ht]

/-- Unfolding lemma for `sisoHittingRate` at non-positive time `t ≤ 0`. -/
theorem sisoHittingRate_of_nonpos {d R D t : ℝ} (ht : t ≤ 0) :
    sisoHittingRate d R D t = 0 := by
  simp [sisoHittingRate, not_lt.mpr ht]

/-- Measurability of `sisoHittingRate d R D : ℝ → ℝ`. -/
theorem measurable_sisoHittingRate (d R D : ℝ) :
    Measurable (sisoHittingRate d R D) := by
  unfold sisoHittingRate
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

/-- Continuity of `sisoHittingRate d R D` on `(0, ∞)` when `0 < d` and `0 < D`. -/
theorem continuousOn_sisoHittingRate {d R D : ℝ} (hd : 0 < d) (hD : 0 < D) :
    ContinuousOn (sisoHittingRate d R D) (Set.Ioi 0) := by
  have heq : Set.EqOn (sisoHittingRate d R D)
      (fun u ↦ (R * (d - R) / (d * Real.sqrt (4 * Real.pi * D * u ^ 3))) *
        Real.exp (-((d - R) ^ 2) / (4 * D * u))) (Set.Ioi 0) :=
    fun u hu ↦ sisoHittingRate_of_pos hu
  refine ContinuousOn.congr ?_ heq
  have hc1 : ContinuousOn (fun u : ℝ ↦ R * (d - R) / (d * Real.sqrt (4 * Real.pi * D * u ^ 3)))
      (Set.Ioi 0) :=
    continuousOn_const.div
      (continuousOn_const.mul
        (Real.continuous_sqrt.comp (continuous_const.mul (continuous_pow 3))).continuousOn)
      (fun u hu ↦ by have : 0 < u := hu; positivity)
  have hc2 : ContinuousOn (fun u : ℝ ↦ Real.exp (-((d - R) ^ 2) / (4 * D * u))) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
        (fun u hu ↦ by have : 0 < u := hu; positivity))
  exact hc1.mul hc2

/-- Non-negativity of `sisoHittingRate` when `0 < R` and `R ≤ d`. -/
theorem sisoHittingRate_nonneg {d R D t : ℝ} (hR : 0 < R) (hdR : R ≤ d) :
    0 ≤ sisoHittingRate d R D t := by
  by_cases ht : 0 < t
  · rw [sisoHittingRate_of_pos ht]
    have hd : 0 < d := lt_of_lt_of_le hR hdR
    have hnum : 0 ≤ R * (d - R) := mul_nonneg hR.le (sub_nonneg.mpr hdR)
    have hden : 0 ≤ d * Real.sqrt (4 * Real.pi * D * t ^ 3) :=
      mul_nonneg hd.le (Real.sqrt_nonneg _)
    exact mul_nonneg (div_nonneg hnum hden) (Real.exp_pos _).le
  · rw [sisoHittingRate_of_nonpos (not_lt.mp ht)]

/-- Strict positivity of `sisoHittingRate` when `0 < R < d`, `0 < D`, and `0 < t`. -/
theorem sisoHittingRate_pos {d R D t : ℝ} (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (ht : 0 < t) :
    0 < sisoHittingRate d R D t := by
  rw [sisoHittingRate_of_pos ht]
  have hd : 0 < d := lt_trans hR hdR
  have hsub : 0 < d - R := sub_pos.mpr hdR
  positivity

/-- Absorption rate `n(t) = N_T f(d, t)` of molecules absorbed per unit time by the spherical FA
receiver when `N_T` molecules are released impulsively (Eq. 3 of `arXiv:2304.13640v1`). -/
def sisoAbsorptionRate (N_T d R D t : ℝ) : ℝ :=
  N_T * sisoHittingRate d R D t

/-- Unfolding lemma for `sisoAbsorptionRate`. -/
theorem sisoAbsorptionRate_def (N_T d R D t : ℝ) :
    sisoAbsorptionRate N_T d R D t = N_T * sisoHittingRate d R D t := rfl

/-- Cumulative expected number of absorbed molecules `N(t)` up to time `t` in a SISO channel
(Eqs. 4–5 of `arXiv:2304.13640v1`), expressed via `TauCeti.Real.erfc`. -/
def sisoCumulativeAbsorbed (N_T d R D t : ℝ) : ℝ :=
  if 0 < t then
    (N_T * R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t)))
  else 0

/-- Unfolding lemma for `sisoCumulativeAbsorbed` at positive time `0 < t`. -/
theorem sisoCumulativeAbsorbed_of_pos {N_T d R D t : ℝ} (ht : 0 < t) :
    sisoCumulativeAbsorbed N_T d R D t =
      (N_T * R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t))) := by
  simp [sisoCumulativeAbsorbed, ht]

/-- Unfolding lemma for `sisoCumulativeAbsorbed` at non-positive time `t ≤ 0`. -/
theorem sisoCumulativeAbsorbed_of_nonpos {N_T d R D t : ℝ} (ht : t ≤ 0) :
    sisoCumulativeAbsorbed N_T d R D t = 0 := by
  simp [sisoCumulativeAbsorbed, not_lt.mpr ht]

/-- Pointwise derivative `d/dt N(t) = n(t)` for `0 < t` when `0 < D` and `d ≠ 0`. -/
theorem hasDerivAt_sisoCumulativeAbsorbed {N_T d R D t : ℝ}
    (hd : d ≠ 0) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (sisoCumulativeAbsorbed N_T d R D) (sisoAbsorptionRate N_T d R D t) t := by
  have hev : sisoCumulativeAbsorbed N_T d R D =ᶠ[𝓝 t] fun u ↦
      (N_T * R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * u))) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact sisoCumulativeAbsorbed_of_pos hu
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hDt : 0 < D * t := mul_pos hD ht
  have hlin : HasDerivAt (fun u : ℝ ↦ D * u) D t := by
    simpa using (hasDerivAt_id t).const_mul D
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (D * u)) (D / (2 * Real.sqrt (D * t))) t :=
    hlin.sqrt hDt.ne'
  have hden : HasDerivAt (fun u ↦ 2 * Real.sqrt (D * u)) (D / Real.sqrt (D * t)) t := by
    refine (hsqrt.const_mul 2).congr_deriv ?_
    ring
  have harg : HasDerivAt (fun u ↦ (d - R) / (2 * Real.sqrt (D * u)))
      (-((d - R) * (D / Real.sqrt (D * t))) / (2 * Real.sqrt (D * t)) ^ 2) t := by
    have hinv := hden.inv (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr hDt))
    refine (hinv.const_mul (d - R)).congr_deriv ?_
    ring
  have herfc := (TauCeti.Real.hasDerivAt_erfc _).comp t harg
  refine (herfc.const_mul (N_T * R / d)).congr_deriv ?_
  rw [sisoAbsorptionRate_def, sisoHittingRate_of_pos ht]
  have hsq_Dt : Real.sqrt (D * t) ^ 2 = D * t := Real.sq_sqrt hDt.le
  have hsq_4pi : Real.sqrt (4 * Real.pi * D * t ^ 3) =
      2 * Real.sqrt Real.pi * t * Real.sqrt (D * t) := by
    have h1 : 4 * Real.pi * D * t ^ 3 = (2 * t) ^ 2 * Real.pi * (D * t) := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have harg_sq : -(((d - R) / (2 * Real.sqrt (D * t))) ^ 2) = -((d - R) ^ 2) / (4 * D * t) := by
    calc
      -(((d - R) / (2 * Real.sqrt (D * t))) ^ 2)
          = -((d - R) ^ 2) / (4 * Real.sqrt (D * t) ^ 2) := by ring
      _ = -((d - R) ^ 2) / (4 * (D * t)) := by rw [hsq_Dt]
      _ = -((d - R) ^ 2) / (4 * D * t) := by ring
  rw [harg_sq, hsq_4pi]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hDt_ne : Real.sqrt (D * t) ≠ 0 := Real.sqrt_ne_zero'.mpr hDt
  field_simp [hd, hD.ne', ht.ne', hpi_ne, hDt_ne]
  rw [hsq_Dt]
  ring

/-- Short-time vanishing `lim_{t → 0⁺} N(t) = 0` when `R < d` and `0 < D`. -/
theorem tendsto_sisoCumulativeAbsorbed_nhdsGT_zero {N_T d R D : ℝ}
    (hdR : R < d) (hD : 0 < D) :
    Tendsto (sisoCumulativeAbsorbed N_T d R D) (𝓝[>] 0) (𝓝 0) := by
  have hsub : 0 < d - R := sub_pos.mpr hdR
  have hden_cont : Continuous (fun t : ℝ ↦ 2 * Real.sqrt (D * t)) := by fun_prop
  have hden0 : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (D * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hden_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 2 * Real.sqrt (D * t) :=
    eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hD ht))
  have hden : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (D * t)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0 hden_pos
  have harg : Tendsto (fun t : ℝ ↦ (d - R) / (2 * Real.sqrt (D * t))) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hsub (tendsto_inv_nhdsGT_zero.comp hden)
  have herfc : Tendsto (fun t : ℝ ↦ (N_T * R / d) *
      TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp harg).const_mul (N_T * R / d)
  refine herfc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sisoCumulativeAbsorbed_of_pos ht).symm

/-- Long-time capture limit `lim_{t → ∞} N(t) = N_T * R / d` when `0 < D`. -/
theorem tendsto_sisoCumulativeAbsorbed_atTop {N_T d R D : ℝ} (hD : 0 < D) :
    Tendsto (sisoCumulativeAbsorbed N_T d R D) atTop (𝓝 (N_T * R / d)) := by
  have hDt : Tendsto (fun t : ℝ ↦ D * t) atTop atTop :=
    Tendsto.const_mul_atTop hD tendsto_id
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (D * t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hDt
  have hden : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (D * t)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos hsqrt
  have harg : Tendsto (fun t : ℝ ↦ (d - R) / (2 * Real.sqrt (D * t))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have herfc : Tendsto (fun t : ℝ ↦ (N_T * R / d) *
      TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t)))) atTop (𝓝 (N_T * R / d)) := by
    have h0 : TauCeti.Real.erfc 0 = 1 := by
      rw [TauCeti.Real.erfc_eq_two_mul_gaussianQ, mul_zero, ProbabilityTheory.gaussianQ_zero]
      norm_num
    simpa [h0] using ((TauCeti.Real.continuous_erfc.tendsto 0).comp harg).const_mul (N_T * R / d)
  refine herfc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (sisoCumulativeAbsorbed_of_pos ht).symm

/-- Helper for improper integrals of non-negative functions on `(0, ∞)` from an antiderivative
with right-hand limit `lbot` at `0⁺` and limit `ltop` at `+∞`. -/
private theorem integral_Ioi_zero_of_hasDerivAt_of_nonneg {f f' : ℝ → ℝ} {lbot ltop : ℝ}
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f' t)
    (hbot : Tendsto f (𝓝[>] 0) (𝓝 lbot))
    (htop : Tendsto f atTop (𝓝 ltop)) :
    ∫ t in Set.Ioi (0 : ℝ), f' t = ltop - lbot := by
  let g := Function.update f 0 lbot
  rw [← Set.Ici_sdiff_left] at hbot
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 :=
    continuousWithinAt_update_same.mpr hbot
  have hderiv' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f' t) t := by
    intro t (ht : 0 < t)
    refine (hderiv t ht).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ht.ne.symm] with y hy
    exact Function.update_of_ne hy lbot f
  have htop' : Tendsto g atTop (𝓝 ltop) := by
    refine htop.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    exact (Function.update_of_ne hx lbot f).symm
  have hint : IntegrableOn f' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv' hnonneg htop'
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv' hint htop'
  simpa [g] using hres

/-- Cumulative absorbed molecule identity (Eq. 4 of `arXiv:2304.13640v1`):
`∫ u in Set.Ioc 0 t, n(u) = N(t)` for `0 < R < d`, `0 < D`, `0 < t`. -/
theorem sisoCumulativeAbsorbed_eq_integral {N_T d R D t : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (ht : 0 < t) :
    ∫ u in Set.Ioc 0 t, sisoAbsorptionRate N_T d R D u =
      sisoCumulativeAbsorbed N_T d R D t := by
  have hd : 0 < d := lt_trans hR hdR
  have hcont_f : ContinuousOn (sisoHittingRate d R D) (Set.Ioi 0) :=
    continuousOn_sisoHittingRate hd hD
  have hftc_eps : ∀ ε : ℝ, 0 < ε → ε < t →
      ∫ u in ε..t, sisoHittingRate d R D u =
        sisoCumulativeAbsorbed 1 d R D t - sisoCumulativeAbsorbed 1 d R D ε := by
    intro ε hε hεt
    have hderiv : ∀ u ∈ Set.uIcc ε t,
        HasDerivAt (sisoCumulativeAbsorbed 1 d R D) (sisoHittingRate d R D u) u := by
      intro u hu
      rw [Set.uIcc_of_le hεt.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hε hu.1
      simpa [sisoAbsorptionRate] using
        hasDerivAt_sisoCumulativeAbsorbed (N_T := 1) hd.ne' hD hu_pos
    have hsub : Set.uIcc ε t ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hεt.le]
      exact fun u hu ↦ lt_of_lt_of_le hε hu.1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont_f.mono hsub).intervalIntegrable)
  have hlim_sub : Tendsto
      (fun ε : ℝ ↦ sisoCumulativeAbsorbed 1 d R D t - sisoCumulativeAbsorbed 1 d R D ε)
      (𝓝[>] 0) (𝓝 (sisoCumulativeAbsorbed 1 d R D t)) := by
    simpa using tendsto_const_nhds.sub (tendsto_sisoCumulativeAbsorbed_nhdsGT_zero hdR hD)
  have hint_Ioc : IntegrableOn (sisoHittingRate d R D) (Set.Ioc 0 t) := by
    let a : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
    have ha_lt : ∀ n : ℕ, a n < t := fun n ↦ by
      dsimp [a]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have ha_tendsto : Tendsto a atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hden
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := sisoCumulativeAbsorbed 1 d R D t) (a := a) (b := t) (l := atTop)
      (fun n ↦ ?_) ha_tendsto (Filter.Eventually.of_forall fun n ↦ ?_)
    · have hsub : Set.Icc (a n) t ⊆ Set.Ioi 0 := fun u hu ↦ lt_of_lt_of_le (ha_pos n) hu.1
      exact ((hcont_f.mono hsub).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · have h_norm_eq : ∫ u in a n..t, ‖sisoHittingRate d R D u‖ =
          ∫ u in a n..t, sisoHittingRate d R D u := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [Real.norm_of_nonneg (sisoHittingRate_nonneg hR hdR.le)]
      rw [← intervalIntegral.integral_of_le (ha_lt n).le, h_norm_eq,
        hftc_eps (a n) (ha_pos n) (ha_lt n)]
      have h_nonneg_an : 0 ≤ sisoCumulativeAbsorbed 1 d R D (a n) := by
        rw [sisoCumulativeAbsorbed_of_pos (ha_pos n), TauCeti.Real.erfc_eq_two_mul_gaussianQ]
        have := ProbabilityTheory.gaussianQ_nonneg
          (Real.sqrt 2 * ((d - R) / (2 * Real.sqrt (D * a n))))
        positivity
      linarith
  have hcov : MeasureTheory.AECover (volume.restrict (Set.Ioc 0 t)) (𝓝[>] 0)
      (fun ε : ℝ ↦ Set.Ioi ε) :=
    (MeasureTheory.aecover_Ioi_of_Ioi (A := 0) (l := 𝓝[>] 0) (a := fun ε : ℝ ↦ ε)
      nhdsWithin_le_nhds).mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ u in ε..t, sisoHittingRate d R D u)
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioc 0 t, sisoHittingRate d R D u)) := by
    refine (hcov.integral_tendsto_of_countably_generated hint_Ioc).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    have hinter : Set.Ioi ε ∩ Set.Ioc 0 t = Set.Ioc ε t := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_trans hε.1 h1, h2⟩⟩
    rw [intervalIntegral.integral_of_le hε.2.le,
      Measure.restrict_restrict measurableSet_Ioi, hinter]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ ∫ u in ε..t, sisoHittingRate d R D u)
      (𝓝[>] 0) (𝓝 (sisoCumulativeAbsorbed 1 d R D t)) := by
    refine hlim_sub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact (hftc_eps ε hε.1 hε.2).symm
  have heq1 : ∫ u in Set.Ioc 0 t, sisoHittingRate d R D u = sisoCumulativeAbsorbed 1 d R D t :=
    tendsto_nhds_unique hlim_int hlim_rhs
  have heq_scale : (fun u ↦ sisoAbsorptionRate N_T d R D u) =
      fun u ↦ N_T * sisoHittingRate d R D u := rfl
  rw [heq_scale, integral_const_mul, heq1, sisoCumulativeAbsorbed_of_pos ht,
    sisoCumulativeAbsorbed_of_pos ht]
  ring

/-! ### Laplace-domain transfer function of the SISO channel -/

/-- Laplace transform `f̂(d, R, D, s) = (R / d) exp(-(d - R) √(s / D))` of the SISO hitting rate
`f(d, R, D, t)` for `s > 0` (used in Eqs. 7–12 of `arXiv:2304.13640v1`). -/
def laplaceHittingRate (d R D s : ℝ) : ℝ :=
  (R / d) * Real.exp (-((d - R) * Real.sqrt (s / D)))

/-- Unfolding lemma for `laplaceHittingRate`. -/
theorem laplaceHittingRate_def (d R D s : ℝ) :
    laplaceHittingRate d R D s = (R / d) * Real.exp (-((d - R) * Real.sqrt (s / D))) := rfl

/-- Strict positivity of `laplaceHittingRate` when `0 < R` and `0 < d`. -/
theorem laplaceHittingRate_pos {d R D s : ℝ} (hR : 0 < R) (hd : 0 < d) :
    0 < laplaceHittingRate d R D s := by
  rw [laplaceHittingRate_def]
  positivity

/-- Strict upper bound `laplaceHittingRate d R D s < 1` when `0 < R < d`, `0 < D`, `0 < s`. -/
theorem laplaceHittingRate_lt_one {d R D s : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (hs : 0 < s) :
    laplaceHittingRate d R D s < 1 := by
  rw [laplaceHittingRate_def]
  have hd : 0 < d := lt_trans hR hdR
  have hRd : R / d < 1 := (div_lt_one hd).mpr hdR
  have hexp_le : Real.exp (-((d - R) * Real.sqrt (s / D))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (d - R) * Real.sqrt (s / D) :=
      mul_nonneg (sub_nonneg.mpr hdR.le) (Real.sqrt_nonneg (s / D))
    have _ := hD
    have _ := hs
    linarith
  calc
    (R / d) * Real.exp (-((d - R) * Real.sqrt (s / D))) ≤ (R / d) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (div_nonneg hR.le hd.le)
    _ = R / d := mul_one _
    _ < 1 := hRd

/-- Closed-form antiderivative of `t ↦ exp(-s t) * (a / √(4 π t³)) exp(-a² / (4 t))` on `(0, ∞)`. -/
private def levyLaplaceAntideriv (a s t : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-(a * Real.sqrt s)) *
      TauCeti.Real.erfc (a / (2 * Real.sqrt t) - Real.sqrt (s * t)) +
    (1 / 2) * Real.exp (a * Real.sqrt s) *
      TauCeti.Real.erfc (a / (2 * Real.sqrt t) + Real.sqrt (s * t))

private theorem hasDerivAt_levyLaplaceAntideriv {a s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (levyLaplaceAntideriv a s)
      ((a / Real.sqrt (4 * Real.pi * t ^ 3)) * Real.exp (-(a ^ 2) / (4 * t) - s * t)) t := by
  have hst : 0 < s * t := mul_pos hs ht
  have hsqrt_t : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht.ne'
  have hinv_sqrt_t : HasDerivAt (fun u ↦ a / (2 * Real.sqrt u))
      (-(a / (4 * t * Real.sqrt t))) t := by
    have h2 : HasDerivAt (fun u ↦ 2 * Real.sqrt u) (1 / Real.sqrt t) t := by
      refine (hsqrt_t.const_mul 2).congr_deriv ?_
      ring
    have hinv := h2.inv (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr ht))
    refine (hinv.const_mul a).congr_deriv ?_
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [ht.ne', Real.sqrt_ne_zero'.mpr ht]
    rw [hsq]
    ring
  have hsqrt_st : HasDerivAt (fun u ↦ Real.sqrt (s * u)) (s / (2 * Real.sqrt (s * t))) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ s * u) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    exact hlin.sqrt hst.ne'
  have hu1 : HasDerivAt (fun u ↦ a / (2 * Real.sqrt u) - Real.sqrt (s * u))
      (-(a / (4 * t * Real.sqrt t)) - s / (2 * Real.sqrt (s * t))) t :=
    hinv_sqrt_t.sub hsqrt_st
  have hu2 : HasDerivAt (fun u ↦ a / (2 * Real.sqrt u) + Real.sqrt (s * u))
      (-(a / (4 * t * Real.sqrt t)) + s / (2 * Real.sqrt (s * t))) t :=
    hinv_sqrt_t.add hsqrt_st
  have hd1 := ((TauCeti.Real.hasDerivAt_erfc _).comp t hu1).const_mul
    ((1 / 2) * Real.exp (-(a * Real.sqrt s)))
  have hd2 := ((TauCeti.Real.hasDerivAt_erfc _).comp t hu2).const_mul
    ((1 / 2) * Real.exp (a * Real.sqrt s))
  refine (hd1.fun_add hd2).congr_deriv ?_
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsqrt_mul : Real.sqrt (s * t) = Real.sqrt s * Real.sqrt t := Real.sqrt_mul hs.le t
  have hexp1 : Real.exp (-(a * Real.sqrt s)) *
      Real.exp (-((a / (2 * Real.sqrt t) - Real.sqrt (s * t)) ^ 2)) =
      Real.exp (-(a ^ 2) / (4 * t) - s * t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hsqrt_mul]
    have ht_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
    field_simp [ht.ne', ht_ne]
    rw [hsq_t]
    ring_nf
    rw [hsq_s]
    ring
  have hexp2 : Real.exp (a * Real.sqrt s) *
      Real.exp (-((a / (2 * Real.sqrt t) + Real.sqrt (s * t)) ^ 2)) =
      Real.exp (-(a ^ 2) / (4 * t) - s * t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hsqrt_mul]
    have ht_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
    field_simp [ht.ne', ht_ne]
    rw [hsq_t]
    ring_nf
    rw [hsq_s]
    ring
  have hsq_4pi : Real.sqrt (4 * Real.pi * t ^ 3) =
      2 * Real.sqrt Real.pi * t * Real.sqrt t := by
    have h1 : 4 * Real.pi * t ^ 3 = (2 * t) ^ 2 * Real.pi * t := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  rw [hsq_4pi]
  calc
    (1 / 2) * Real.exp (-(a * Real.sqrt s)) *
        (-(2 / Real.sqrt Real.pi *
          Real.exp (-((a / (2 * Real.sqrt t) - Real.sqrt (s * t)) ^ 2))) *
        (-(a / (4 * t * Real.sqrt t)) - s / (2 * Real.sqrt (s * t)))) +
      (1 / 2) * Real.exp (a * Real.sqrt s) *
        (-(2 / Real.sqrt Real.pi *
          Real.exp (-((a / (2 * Real.sqrt t) + Real.sqrt (s * t)) ^ 2))) *
        (-(a / (4 * t * Real.sqrt t)) + s / (2 * Real.sqrt (s * t))))
      = -(1 / Real.sqrt Real.pi) *
          (Real.exp (-(a * Real.sqrt s)) *
            Real.exp (-((a / (2 * Real.sqrt t) - Real.sqrt (s * t)) ^ 2))) *
          (-(a / (4 * t * Real.sqrt t)) - s / (2 * Real.sqrt (s * t))) +
        -(1 / Real.sqrt Real.pi) *
          (Real.exp (a * Real.sqrt s) *
            Real.exp (-((a / (2 * Real.sqrt t) + Real.sqrt (s * t)) ^ 2))) *
          (-(a / (4 * t * Real.sqrt t)) + s / (2 * Real.sqrt (s * t))) := by ring
    _ = -(1 / Real.sqrt Real.pi) * Real.exp (-(a ^ 2) / (4 * t) - s * t) *
          ((-(a / (4 * t * Real.sqrt t)) - s / (2 * Real.sqrt (s * t))) +
            (-(a / (4 * t * Real.sqrt t)) + s / (2 * Real.sqrt (s * t)))) := by
          rw [hexp1, hexp2]; ring
    _ = (a / (2 * Real.sqrt Real.pi * t * Real.sqrt t)) *
          Real.exp (-(a ^ 2) / (4 * t) - s * t) := by
          have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
          have ht_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
          field_simp [ht.ne', hpi_ne, ht_ne]
          ring

private theorem tendsto_levyLaplaceAntideriv_nhdsGT_zero {a s : ℝ} (ha : 0 < a) :
    Tendsto (levyLaplaceAntideriv a s) (𝓝[>] 0) (𝓝 0) := by
  have hden_cont : Continuous (fun t : ℝ ↦ 2 * Real.sqrt t) := by fun_prop
  have hden0 : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hden_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 2 * Real.sqrt t :=
    eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos two_pos (Real.sqrt_pos.mpr ht)
  have h2sqrt : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0 hden_pos
  have hfirst : Tendsto (fun t : ℝ ↦ a / (2 * Real.sqrt t)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp h2sqrt)
  have hsec_cont : Continuous (fun t : ℝ ↦ Real.sqrt (s * t)) := by fun_prop
  have hsecond : Tendsto (fun t : ℝ ↦ Real.sqrt (s * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hsec_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu1 : Tendsto (fun t : ℝ ↦ a / (2 * Real.sqrt t) - Real.sqrt (s * t)) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using Filter.Tendsto.atTop_add hfirst hsecond.neg
  have hu2 : Tendsto (fun t : ℝ ↦ a / (2 * Real.sqrt t) + Real.sqrt (s * t)) (𝓝[>] 0) atTop := by
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        a / (2 * Real.sqrt t) ≤ a / (2 * Real.sqrt t) + Real.sqrt (s * t) :=
      eventually_nhdsWithin_of_forall fun t _ ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact tendsto_atTop_mono' _ hle hfirst
  have hterm1 : Tendsto (fun t : ℝ ↦ (1 / 2) * Real.exp (-(a * Real.sqrt s)) *
      TauCeti.Real.erfc (a / (2 * Real.sqrt t) - Real.sqrt (s * t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp hu1).const_mul _
  have hterm2 : Tendsto (fun t : ℝ ↦ (1 / 2) * Real.exp (a * Real.sqrt s) *
      TauCeti.Real.erfc (a / (2 * Real.sqrt t) + Real.sqrt (s * t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp hu2).const_mul _
  unfold levyLaplaceAntideriv
  simpa using hterm1.add hterm2

private theorem tendsto_levyLaplaceAntideriv_atTop {a s : ℝ} (hs : 0 < s) :
    Tendsto (levyLaplaceAntideriv a s) atTop (𝓝 (Real.exp (-(a * Real.sqrt s)))) := by
  have hsqrt_t : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have h2sqrt : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) atTop atTop :=
    Tendsto.const_mul_atTop two_pos hsqrt_t
  have hfirst : Tendsto (fun t : ℝ ↦ a / (2 * Real.sqrt t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2sqrt
  have hst : Tendsto (fun t : ℝ ↦ s * t) atTop atTop :=
    Tendsto.const_mul_atTop hs tendsto_id
  have hsecond : Tendsto (fun t : ℝ ↦ Real.sqrt (s * t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hst
  have hu1 : Tendsto (fun t : ℝ ↦ a / (2 * Real.sqrt t) - Real.sqrt (s * t)) atTop atBot := by
    have hneg : Tendsto (fun t : ℝ ↦ -Real.sqrt (s * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsecond
    simpa [sub_eq_add_neg, add_comm] using Filter.Tendsto.atBot_add hneg hfirst
  have hu2 : Tendsto (fun t : ℝ ↦ a / (2 * Real.sqrt t) + Real.sqrt (s * t)) atTop atTop := by
    simpa [add_comm] using Filter.Tendsto.atTop_add hsecond hfirst
  have hterm1 : Tendsto (fun t : ℝ ↦ (1 / 2) * Real.exp (-(a * Real.sqrt s)) *
      TauCeti.Real.erfc (a / (2 * Real.sqrt t) - Real.sqrt (s * t)))
      atTop (𝓝 (Real.exp (-(a * Real.sqrt s)))) := by
    have hmul := (TauCeti.Real.tendsto_erfc_atBot.comp hu1).const_mul
      ((1 / 2) * Real.exp (-(a * Real.sqrt s)))
    have heq_lim : (1 / 2) * Real.exp (-(a * Real.sqrt s)) * 2 =
        Real.exp (-(a * Real.sqrt s)) := by ring
    rwa [heq_lim] at hmul
  have hterm2 : Tendsto (fun t : ℝ ↦ (1 / 2) * Real.exp (a * Real.sqrt s) *
      TauCeti.Real.erfc (a / (2 * Real.sqrt t) + Real.sqrt (s * t))) atTop (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp hu2).const_mul _
  unfold levyLaplaceAntideriv
  simpa using hterm1.add hterm2

private theorem exp_neg_mul_sisoHittingRate_eq_levy {d R D s t : ℝ}
    (hd : 0 < d) (hD : 0 < D) (ht : 0 < t) :
    Real.exp (-s * t) * sisoHittingRate d R D t =
      (R / d) * ((((d - R) / Real.sqrt D) / Real.sqrt (4 * Real.pi * t ^ 3)) *
        Real.exp (-(((d - R) / Real.sqrt D) ^ 2) / (4 * t) - s * t)) := by
  rw [sisoHittingRate_of_pos ht]
  have hsq_D : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hsqrt_D : Real.sqrt (4 * Real.pi * D * t ^ 3) =
      Real.sqrt D * Real.sqrt (4 * Real.pi * t ^ 3) := by
    have h1 : 4 * Real.pi * D * t ^ 3 = D * (4 * Real.pi * t ^ 3) := by ring
    rw [h1, Real.sqrt_mul hD.le]
  rw [hsqrt_D]
  have hexp_mul : Real.exp (-s * t) * Real.exp (-((d - R) ^ 2) / (4 * D * t)) =
      Real.exp (-(((d - R) / Real.sqrt D) ^ 2) / (4 * t) - s * t) := by
    rw [← Real.exp_add]
    congr 1
    have hD_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD
    field_simp [ht.ne', hD_ne]
    rw [hsq_D]
    ring
  have hD_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD
  have hpi_ne : Real.sqrt (4 * Real.pi * t ^ 3) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  calc
    Real.exp (-s * t) * ((R * (d - R) / (d * (Real.sqrt D * Real.sqrt (4 * Real.pi * t ^ 3)))) *
        Real.exp (-((d - R) ^ 2) / (4 * D * t)))
      = (R * (d - R) / (d * (Real.sqrt D * Real.sqrt (4 * Real.pi * t ^ 3)))) *
          (Real.exp (-s * t) * Real.exp (-((d - R) ^ 2) / (4 * D * t))) := by ring
    _ = (R * (d - R) / (d * (Real.sqrt D * Real.sqrt (4 * Real.pi * t ^ 3)))) *
          Real.exp (-(((d - R) / Real.sqrt D) ^ 2) / (4 * t) - s * t) := by rw [hexp_mul]
    _ = R / d * ((d - R) / Real.sqrt D / Real.sqrt (4 * Real.pi * t ^ 3) *
          Real.exp (-((d - R) / Real.sqrt D) ^ 2 / (4 * t) - s * t)) := by
          field_simp [hd.ne', hD_ne, hpi_ne]

/-- Integrability of `t ↦ exp(-s * t) * f(d, R, D, t)` on `(0, ∞)` for `0 < R < d`, `0 < D`,
and `0 < s`. -/
theorem integrableOn_exp_mul_sisoHittingRate {d R D s : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * sisoHittingRate d R D t) (Set.Ioi 0) := by
  have hd : 0 < d := lt_trans hR hdR
  let a := (d - R) / Real.sqrt D
  have ha : 0 < a := div_pos (sub_pos.mpr hdR) (Real.sqrt_pos.mpr hD)
  let c := R / d
  let f : ℝ → ℝ := fun u ↦ c * levyLaplaceAntideriv a s u
  let g := Function.update f 0 0
  have hbot : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (tendsto_levyLaplaceAntideriv_nhdsGT_zero ha).const_mul c
  rw [← Set.Ici_sdiff_left] at hbot
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 :=
    continuousWithinAt_update_same.mpr hbot
  have hderiv' : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (Real.exp (-s * t) * sisoHittingRate d R D t) t := by
    intro t (ht : 0 < t)
    have hd1 : HasDerivAt f (Real.exp (-s * t) * sisoHittingRate d R D t) t := by
      rw [exp_neg_mul_sisoHittingRate_eq_levy hd hD ht]
      exact (hasDerivAt_levyLaplaceAntideriv hs ht).const_mul c
    refine hd1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ht.ne.symm] with y hy
    exact Function.update_of_ne hy 0 f
  have hnonneg : ∀ t ∈ Set.Ioi 0, 0 ≤ Real.exp (-s * t) * sisoHittingRate d R D t :=
    fun t _ ↦ mul_nonneg (Real.exp_pos _).le (sisoHittingRate_nonneg hR hdR.le)
  have htop : Tendsto f atTop (𝓝 (c * Real.exp (-(a * Real.sqrt s)))) :=
    (tendsto_levyLaplaceAntideriv_atTop hs).const_mul c
  have htop' : Tendsto g atTop (𝓝 (c * Real.exp (-(a * Real.sqrt s)))) := by
    refine htop.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    exact (Function.update_of_ne hx 0 f).symm
  exact integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv' hnonneg htop'

/-- Exact Laplace transform of the SISO hitting rate `f(d, R, D, t)`:
`∫ t in Set.Ioi 0, exp(-s * t) * f(d, R, D, t) = (R / d) * exp(-(d - R) * √(s / D))`. -/
theorem sisoHittingRate_laplace {d R D s : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (hs : 0 < s) :
    ∫ t in Set.Ioi 0, Real.exp (-s * t) * sisoHittingRate d R D t =
      laplaceHittingRate d R D s := by
  have hd : 0 < d := lt_trans hR hdR
  let a := (d - R) / Real.sqrt D
  have ha : 0 < a := div_pos (sub_pos.mpr hdR) (Real.sqrt_pos.mpr hD)
  let c := R / d
  have hderiv : ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun u ↦ c * levyLaplaceAntideriv a s u)
        (Real.exp (-s * t) * sisoHittingRate d R D t) t := by
    intro t ht
    rw [exp_neg_mul_sisoHittingRate_eq_levy hd hD ht]
    exact (hasDerivAt_levyLaplaceAntideriv hs ht).const_mul c
  have hnonneg : ∀ t ∈ Set.Ioi 0, 0 ≤ Real.exp (-s * t) * sisoHittingRate d R D t :=
    fun t _ ↦ mul_nonneg (Real.exp_pos _).le (sisoHittingRate_nonneg hR hdR.le)
  have hbot : Tendsto (fun u ↦ c * levyLaplaceAntideriv a s u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_levyLaplaceAntideriv_nhdsGT_zero ha).const_mul c
  have htop : Tendsto (fun u ↦ c * levyLaplaceAntideriv a s u)
      atTop (𝓝 (c * Real.exp (-(a * Real.sqrt s)))) :=
    (tendsto_levyLaplaceAntideriv_atTop hs).const_mul c
  rw [integral_Ioi_zero_of_hasDerivAt_of_nonneg hderiv hnonneg hbot htop, sub_zero,
    laplaceHittingRate_def]
  have hdiv_sqrt : Real.sqrt s / Real.sqrt D = Real.sqrt (s / D) := (Real.sqrt_div hs.le D).symm
  dsimp [c, a]
  calc
    R / d * Real.exp (-((d - R) / Real.sqrt D * Real.sqrt s))
        = R / d * Real.exp (-((d - R) * (Real.sqrt s / Real.sqrt D))) := by congr 2; ring
    _ = R / d * Real.exp (-((d - R) * Real.sqrt (s / D))) := by rw [hdiv_sqrt]

/-- Laplace transform of the SISO cumulative absorbed molecule count `N(t)`:
`∫ t in Set.Ioi 0, exp(-s * t) * N(t) = (N_T / s) * f̂(d, R, D, s)`. -/
theorem sisoCumulativeAbsorbed_laplace {N_T d R D s : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (hs : 0 < s) :
    ∫ t in Set.Ioi 0, Real.exp (-s * t) * sisoCumulativeAbsorbed N_T d R D t =
      (N_T / s) * laplaceHittingRate d R D s := by
  have hd : 0 < d := lt_trans hR hdR
  let a := (d - R) / Real.sqrt D
  have ha : 0 < a := div_pos (sub_pos.mpr hdR) (Real.sqrt_pos.mpr hD)
  let c := R / d
  have hderiv_anti : ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun u ↦ c * levyLaplaceAntideriv a s u)
        (Real.exp (-s * t) * sisoHittingRate d R D t) t := by
    intro t ht
    rw [exp_neg_mul_sisoHittingRate_eq_levy hd hD ht]
    exact (hasDerivAt_levyLaplaceAntideriv hs ht).const_mul c
  have hbot_exp : Tendsto (fun t : ℝ ↦ -(Real.exp (-s * t) / s)) (𝓝[>] 0) (𝓝 (-(1 / s))) := by
    have hcont : Continuous (fun t : ℝ ↦ -(Real.exp (-s * t) / s)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htop_exp : Tendsto (fun t : ℝ ↦ -(Real.exp (-s * t) / s)) atTop (𝓝 0) := by
    have h1 := tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hs tendsto_id)
    have hlin : Tendsto (fun t : ℝ ↦ -s * t) atTop atBot := by
      refine h1.congr fun t ↦ ?_
      dsimp only [Function.comp_def, id_eq]
      ring
    simpa using ((Real.tendsto_exp_atBot.comp hlin).div_const s).neg
  have herfc_nonneg : ∀ x : ℝ, 0 ≤ TauCeti.Real.erfc x := by
    intro x
    rw [TauCeti.Real.erfc_eq_two_mul_gaussianQ]
    exact mul_nonneg zero_le_two (ProbabilityTheory.gaussianQ_nonneg _)
  let F1 : ℝ → ℝ := fun τ ↦
    -(Real.exp (-s * τ) / s) * sisoCumulativeAbsorbed 1 d R D τ +
      (1 / s) * (c * levyLaplaceAntideriv a s τ)
  have hderiv_F1 : ∀ t ∈ Set.Ioi 0,
      HasDerivAt F1 (Real.exp (-s * t) *
        ((R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t))))) t := by
    intro t ht
    have hd1 : HasDerivAt (fun u ↦ -(Real.exp (-s * u) / s)) (Real.exp (-s * t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -s * u) (-s) t := by
        simpa using (hasDerivAt_id t).const_mul (-s)
      refine (((Real.hasDerivAt_exp _).comp t hlin).div_const s).neg.congr_deriv ?_
      field_simp [hs.ne']
    have hd2 : HasDerivAt (sisoCumulativeAbsorbed 1 d R D) (sisoAbsorptionRate 1 d R D t) t :=
      hasDerivAt_sisoCumulativeAbsorbed hd.ne' hD ht
    have hprod := hd1.fun_mul hd2
    refine (hprod.fun_add ((hderiv_anti t ht).const_mul (1 / s))).congr_deriv ?_
    rw [sisoAbsorptionRate_def, sisoCumulativeAbsorbed_of_pos ht]
    field_simp [hs.ne']
    ring
  have hbot1 : Tendsto F1 (𝓝[>] 0) (𝓝 0) := by
    have hbot_anti : Tendsto (fun τ ↦ c * levyLaplaceAntideriv a s τ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_levyLaplaceAntideriv_nhdsGT_zero ha).const_mul c
    simpa [F1] using (hbot_exp.mul (tendsto_sisoCumulativeAbsorbed_nhdsGT_zero hdR hD)).add
      (hbot_anti.const_mul (1 / s))
  have htop1 : Tendsto F1 atTop (𝓝 ((1 / s) * laplaceHittingRate d R D s)) := by
    have htop_anti : Tendsto (fun τ ↦ c * levyLaplaceAntideriv a s τ)
        atTop (𝓝 (laplaceHittingRate d R D s)) := by
      have h1 := (tendsto_levyLaplaceAntideriv_atTop (a := a) hs).const_mul c
      have heq_lim : c * Real.exp (-(a * Real.sqrt s)) = laplaceHittingRate d R D s := by
        have hdiv_sqrt : Real.sqrt s / Real.sqrt D = Real.sqrt (s / D) :=
          (Real.sqrt_div hs.le D).symm
        rw [laplaceHittingRate_def]
        dsimp [c, a]
        calc
          R / d * Real.exp (-((d - R) / Real.sqrt D * Real.sqrt s))
              = R / d * Real.exp (-((d - R) * (Real.sqrt s / Real.sqrt D))) := by congr 2; ring
          _ = R / d * Real.exp (-((d - R) * Real.sqrt (s / D))) := by rw [hdiv_sqrt]
      rwa [heq_lim] at h1
    simpa [F1] using (htop_exp.mul (tendsto_sisoCumulativeAbsorbed_atTop hD)).add
      (htop_anti.const_mul (1 / s))
  have hnonneg_N1 : ∀ t ∈ Set.Ioi 0,
      0 ≤ Real.exp (-s * t) * ((R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t)))) :=
    fun t _ ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (div_nonneg hR.le hd.le) (herfc_nonneg _))
  have hint_N1 := integral_Ioi_zero_of_hasDerivAt_of_nonneg hderiv_F1 hnonneg_N1 hbot1 htop1
  have heq_scale : EqOn (fun t ↦ Real.exp (-s * t) * sisoCumulativeAbsorbed N_T d R D t)
      (fun t ↦ N_T * (Real.exp (-s * t) *
        ((R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t)))))) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [sisoCumulativeAbsorbed_of_pos ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq_scale, integral_const_mul, hint_N1, sub_zero]
  ring

end Papers.arxiv_2304_13640
