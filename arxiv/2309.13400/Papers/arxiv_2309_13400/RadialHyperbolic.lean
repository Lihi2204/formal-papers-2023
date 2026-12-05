module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Garra, Francesco Maltese, "A note
   on nonlinear diffusive equations on Poincar\'e half plane", arXiv:2309.13400,
   https://arxiv.org/abs/2309.13400. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.MaassForm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Radial Hyperbolic Laplacian on the Poincaré Half-Plane

Develops the radial hyperbolic Laplacian
$$\Delta_H g(\eta) = \frac{1}{\sinh \eta} \frac{\mathrm{d}}{\mathrm{d}\eta}
  \left(\sinh \eta \frac{\mathrm{d}g}{\mathrm{d}\eta}\right)$$
for $\eta > 0$ (geodesic radial distance on the Poincaré half-plane), its basic algebraic API,
its exact action on the radial kernel and logarithmic eigenbasis
$\{1, \ln(\tanh(\eta / 2)), \ln(\sinh \eta)\}$, the three-dimensional invariant subspace $W^3$
under $u \mapsto u\,\Delta_H u$, and the geometric bridge equating $\Delta_H$ with
$-\Delta_{\mathbb{H}}$ (`ModularForm.hyperbolicLaplacian`) on radial functions $z \mapsto
g(\mathrm{dist}(z, z_0))$ over `UpperHalfPlane` (`ℍ`).

## Main declarations

- `Papers.«arxiv-2309.13400».radialHyperbolicLaplacian`: radial hyperbolic Laplacian on `(0, ∞)`.
- `Papers.«arxiv-2309.13400».radialHyperbolicLaplacian_log_tanh_half`,
  `Papers.«arxiv-2309.13400».radialHyperbolicLaplacian_log_sinh`: action on the basis functions.
- `Papers.«arxiv-2309.13400».hyperbolicInvariantSubspace`,
  `Papers.«arxiv-2309.13400».finrank_hyperbolicInvariantSubspace`,
  `Papers.«arxiv-2309.13400».mul_radialHyperbolicLaplacian_mem_hyperbolicInvariantSubspace`:
  three-dimensional invariant subspace $W^3 = \langle 1, \ln(\sinh \eta),
  \ln(\tanh(\eta / 2)) \rangle$ for the quadratic operator $u \mapsto u\,\Delta_H u$.
- `Papers.«arxiv-2309.13400».hyperbolicLaplacian_comp_dist_eq_neg_radialHyperbolicLaplacian`:
  bridge between `ModularForm.hyperbolicLaplacian` on `UpperHalfPlane` and
  `radialHyperbolicLaplacian`.

## Source correspondence

- `main.tex` (arXiv:2309.13400):
  - Eq. `\label{1}` / `\label{2in}` / `\label{3.5}` (`main.tex:107-116,133-135`):
    `radialHyperbolicLaplacian`.
  - Proof computations `main.tex:152-158, 247-253`:
    `radialHyperbolicLaplacian_log_tanh_half`, `radialHyperbolicLaplacian_log_sinh`.
  - Remark (`main.tex:266-268`): `hyperbolicInvariantSubspace`,
    `finrank_hyperbolicInvariantSubspace`,
    `mul_radialHyperbolicLaplacian_mem_hyperbolicInvariantSubspace`.
-/

public section

open Filter Set
open scoped ContDiff Real Topology UpperHalfPlane

namespace Papers.arxiv_2309_13400

/-! ### Radial Hyperbolic Laplacian Operator and Basic API -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial part of the hyperbolic Laplace–Beltrami operator on the Poincaré half-plane:
$$\Delta_H g(\eta) = \frac{1}{\sinh \eta} \frac{\mathrm{d}}{\mathrm{d}\eta}
  \left(\sinh \eta \frac{\mathrm{d}g}{\mathrm{d}\eta}\right).$$ -/
noncomputable def radialHyperbolicLaplacian (g : ℝ → E) (η : ℝ) : E :=
  (Real.sinh η)⁻¹ • deriv (fun ξ ↦ Real.sinh ξ • deriv g ξ) η

/-- Definitional unfolding of `radialHyperbolicLaplacian`. -/
lemma radialHyperbolicLaplacian_def (g : ℝ → E) (η : ℝ) :
    radialHyperbolicLaplacian g η =
      (Real.sinh η)⁻¹ • deriv (fun ξ ↦ Real.sinh ξ • deriv g ξ) η := by rfl

/-- Real-valued scalar form of `radialHyperbolicLaplacian`. -/
@[simp]
theorem radialHyperbolicLaplacian_real_eq (g : ℝ → ℝ) (η : ℝ) :
    radialHyperbolicLaplacian g η =
      (Real.sinh η)⁻¹ * deriv (fun ξ ↦ Real.sinh ξ * deriv g ξ) η := by rfl

/-- Complex-valued scalar form of `radialHyperbolicLaplacian`. -/
@[simp]
theorem radialHyperbolicLaplacian_complex_eq (g : ℝ → ℂ) (η : ℝ) :
    radialHyperbolicLaplacian g η =
      ((Real.sinh η : ℂ)⁻¹) * deriv (fun ξ ↦ (Real.sinh ξ : ℂ) * deriv g ξ) η := by
  rw [radialHyperbolicLaplacian_def, Complex.real_smul, Complex.ofReal_inv]
  simp only [Complex.real_smul]

/-- `radialHyperbolicLaplacian` vanishes on constant functions. -/
@[simp]
theorem radialHyperbolicLaplacian_const (c : E) (η : ℝ) :
    radialHyperbolicLaplacian (fun _ ↦ c) η = 0 := by
  rw [radialHyperbolicLaplacian_def]
  simp

/-- `radialHyperbolicLaplacian` maps the zero function to zero. -/
@[simp]
theorem radialHyperbolicLaplacian_zero (η : ℝ) :
    radialHyperbolicLaplacian (0 : ℝ → E) η = 0 :=
  radialHyperbolicLaplacian_const 0 η

/-- Local congruence for `radialHyperbolicLaplacian` on a neighborhood of $\eta$. -/
theorem radialHyperbolicLaplacian_congr {g h : ℝ → E} {η : ℝ} (hgh : g =ᶠ[𝓝 η] h) :
    radialHyperbolicLaplacian g η = radialHyperbolicLaplacian h η := by
  rw [radialHyperbolicLaplacian_def, radialHyperbolicLaplacian_def]
  have hderiv : (fun ξ ↦ Real.sinh ξ • deriv g ξ) =ᶠ[𝓝 η]
      fun ξ ↦ Real.sinh ξ • deriv h ξ := by
    filter_upwards [hgh.deriv] with ξ hξ
    rw [hξ]
  rw [hderiv.deriv_eq]

/-- `radialHyperbolicLaplacian` commutes with real scalar multiplication unconditionally. -/
@[simp]
theorem radialHyperbolicLaplacian_smul (c : ℝ) (g : ℝ → E) (η : ℝ) :
    radialHyperbolicLaplacian (fun ξ ↦ c • g ξ) η = c • radialHyperbolicLaplacian g η := by
  rw [radialHyperbolicLaplacian_def, radialHyperbolicLaplacian_def]
  have hfun : (fun ξ ↦ Real.sinh ξ • deriv (fun r ↦ c • g r) ξ) =
      fun ξ ↦ c • (Real.sinh ξ • deriv g ξ) := by
    ext ξ
    change Real.sinh ξ • deriv (c • g) ξ = c • (Real.sinh ξ • deriv g ξ)
    rw [deriv_const_smul_field c, smul_comm]
  change (Real.sinh η)⁻¹ • deriv (fun ξ ↦ Real.sinh ξ • deriv (fun r ↦ c • g r) ξ) η =
    c • (Real.sinh η)⁻¹ • deriv (fun ξ ↦ Real.sinh ξ • deriv g ξ) η
  rw [hfun]
  change (Real.sinh η)⁻¹ • deriv (c • fun ξ ↦ Real.sinh ξ • deriv g ξ) η = _
  rw [deriv_const_smul_field c, smul_comm]

/-- Scalar multiplication form for real-valued `radialHyperbolicLaplacian`. -/
theorem radialHyperbolicLaplacian_const_mul (c : ℝ) (g : ℝ → ℝ) (η : ℝ) :
    radialHyperbolicLaplacian (fun ξ ↦ c * g ξ) η = c * radialHyperbolicLaplacian g η :=
  radialHyperbolicLaplacian_smul c g η

/-- Additivity of `radialHyperbolicLaplacian` at points where both functions are $C^2$. -/
theorem radialHyperbolicLaplacian_add {g h : ℝ → E} {η : ℝ}
    (hg : ContDiffAt ℝ 2 g η) (hh : ContDiffAt ℝ 2 h η) :
    radialHyperbolicLaplacian (fun ξ ↦ g ξ + h ξ) η =
      radialHyperbolicLaplacian g η + radialHyperbolicLaplacian h η := by
  rw [radialHyperbolicLaplacian_def, radialHyperbolicLaplacian_def,
    radialHyperbolicLaplacian_def]
  have hsum : (fun ξ ↦ Real.sinh ξ • deriv (fun r ↦ g r + h r) ξ) =ᶠ[𝓝 η]
      fun ξ ↦ Real.sinh ξ • deriv g ξ + Real.sinh ξ • deriv h ξ := by
    have hg1 : ∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ g ξ :=
      (hg.eventually (by simp)).mono fun _ hξ ↦ hξ.differentiableAt (by norm_num)
    have hh1 : ∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ h ξ :=
      (hh.eventually (by simp)).mono fun _ hξ ↦ hξ.differentiableAt (by norm_num)
    filter_upwards [hg1, hh1] with ξ h1 h2
    rw [deriv_fun_add h1 h2, smul_add]
  have hd_g : DifferentiableAt ℝ (fun ξ ↦ Real.sinh ξ • deriv g ξ) η :=
    ((Real.contDiff_sinh.contDiffAt (n := 1)).smul
      (hg.derivWithin (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hd_h : DifferentiableAt ℝ (fun ξ ↦ Real.sinh ξ • deriv h ξ) η :=
    ((Real.contDiff_sinh.contDiffAt (n := 1)).smul
      (hh.derivWithin (m := 1) (by norm_num))).differentiableAt one_ne_zero
  rw [hsum.deriv_eq, deriv_fun_add hd_g hd_h, smul_add]

/-- Expanded second-derivative formula for `radialHyperbolicLaplacian` at $C^2$ points with
$\eta \neq 0$:
$$\Delta_H g(\eta) = g''(\eta) + \frac{\cosh \eta}{\sinh \eta} g'(\eta).$$ -/
theorem radialHyperbolicLaplacian_eq_add_deriv2 {g : ℝ → E} {η : ℝ}
    (hη : η ≠ 0) (hg : ContDiffAt ℝ 2 g η) :
    radialHyperbolicLaplacian g η =
      deriv (deriv g) η + (Real.cosh η / Real.sinh η) • deriv g η := by
  have hs_ne : Real.sinh η ≠ 0 := Real.sinh_ne_zero.mpr hη
  have hd_g : DifferentiableAt ℝ (deriv g) η :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hprod : HasDerivAt (fun ξ ↦ Real.sinh ξ • deriv g ξ)
      (Real.cosh η • deriv g η + Real.sinh η • deriv (deriv g) η) η := by
    simpa [add_comm] using (Real.hasDerivAt_sinh η).fun_smul hd_g.hasDerivAt
  rw [radialHyperbolicLaplacian_def, hprod.deriv, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hs_ne, one_smul, add_comm, div_eq_inv_mul]

end Operator

/-! ### Action on the Radial Hyperbolic Basis Functions -/

section BasisAction

private lemma tanh_half_pos {η : ℝ} (hη : 0 < η) : 0 < Real.tanh (η / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (half_pos hη)) (Real.cosh_pos _)

/-- Derivative of $\eta \mapsto \ln(\tanh(\eta / 2))$ on $(0, \infty)$ is $(\sinh \eta)^{-1}$. -/
theorem hasDerivAt_log_tanh_half {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun ξ ↦ Real.log (Real.tanh (ξ / 2))) (Real.sinh η)⁻¹ η := by
  have ht_pos : 0 < Real.tanh (η / 2) := tanh_half_pos hη
  have h_half : HasDerivAt (fun ξ : ℝ ↦ ξ / 2) (1 / 2) η :=
    (hasDerivAt_id η).div_const 2
  have h_tanh : HasDerivAt (fun ξ : ℝ ↦ Real.tanh (ξ / 2))
      ((Real.cosh (η / 2) ^ 2)⁻¹ * (1 / 2)) η := by
    have h1 := (Real.hasDerivAt_tanh (η / 2)).comp η h_half
    simpa [Function.comp_def, one_div] using h1
  have h_log : HasDerivAt (fun ξ ↦ Real.log (Real.tanh (ξ / 2)))
      (((Real.cosh (η / 2) ^ 2)⁻¹ * (1 / 2)) / Real.tanh (η / 2)) η :=
    h_tanh.log ht_pos.ne'
  refine h_log.congr_deriv ?_
  have hsinh2 : Real.sinh η = 2 * Real.sinh (η / 2) * Real.cosh (η / 2) := by
    simpa [two_mul] using Real.sinh_two_mul (η / 2)
  have hs0 : Real.sinh (η / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hη)).ne'
  have hc0 : Real.cosh (η / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh, hsinh2]
  field_simp [hs0, hc0]

/-- On $(0, \infty)$, $\ln(\tanh(\eta / 2))$ lies in the kernel of $\Delta_H$. -/
theorem radialHyperbolicLaplacian_log_tanh_half {η : ℝ} (hη : 0 < η) :
    radialHyperbolicLaplacian (fun ξ ↦ Real.log (Real.tanh (ξ / 2))) η = 0 := by
  rw [radialHyperbolicLaplacian_real_eq]
  have hev : (fun ξ ↦ Real.sinh ξ * deriv (fun r ↦ Real.log (Real.tanh (r / 2))) ξ) =ᶠ[𝓝 η]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with ξ hξ
    rw [(hasDerivAt_log_tanh_half hξ).deriv, mul_inv_cancel₀ (Real.sinh_pos_iff.mpr hξ).ne']
  rw [hev.deriv_eq, deriv_const, mul_zero]

/-- Kernel of $\Delta_H$ on $(0, \infty)$: $\Delta_H(c_1 \ln(\tanh(\eta / 2)) + c_2) = 0$. -/
theorem radialHyperbolicLaplacian_kernel_comb (c₁ c₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    radialHyperbolicLaplacian (fun ξ ↦ c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) η = 0 := by
  rw [radialHyperbolicLaplacian_real_eq]
  have hev : (fun ξ ↦ Real.sinh ξ *
        deriv (fun r ↦ c₁ * Real.log (Real.tanh (r / 2)) + c₂) ξ) =ᶠ[𝓝 η]
      fun _ ↦ c₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with ξ hξ
    have hd : HasDerivAt (fun r ↦ c₁ * Real.log (Real.tanh (r / 2)) + c₂)
        (c₁ * (Real.sinh ξ)⁻¹) ξ :=
      ((hasDerivAt_log_tanh_half hξ).const_mul c₁).add_const c₂
    rw [hd.deriv]
    have hs0 : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
    field_simp [hs0]
  rw [hev.deriv_eq, deriv_const, mul_zero]

/-- Derivative of $\eta \mapsto \ln(\sinh \eta)$ on $(0, \infty)$ is $\cosh \eta / \sinh \eta$. -/
theorem hasDerivAt_log_sinh {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun ξ ↦ Real.log (Real.sinh ξ)) (Real.cosh η / Real.sinh η) η := by
  have hs0 : Real.sinh η ≠ 0 := (Real.sinh_pos_iff.mpr hη).ne'
  exact ((Real.hasDerivAt_sinh η).log hs0).congr_deriv (by rw [div_eq_mul_inv, mul_comm])

/-- On $(0, \infty)$, $\ln(\sinh \eta)$ satisfies $\Delta_H(\ln(\sinh \eta)) = 1$. -/
theorem radialHyperbolicLaplacian_log_sinh {η : ℝ} (hη : 0 < η) :
    radialHyperbolicLaplacian (fun ξ ↦ Real.log (Real.sinh ξ)) η = 1 := by
  rw [radialHyperbolicLaplacian_real_eq]
  have hev : (fun ξ ↦ Real.sinh ξ * deriv (fun r ↦ Real.log (Real.sinh r)) ξ) =ᶠ[𝓝 η]
      Real.cosh := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with ξ hξ
    rw [(hasDerivAt_log_sinh hξ).deriv, mul_div_cancel₀ _ (Real.sinh_pos_iff.mpr hξ).ne']
  rw [hev.deriv_eq, (Real.hasDerivAt_cosh η).deriv,
    inv_mul_cancel₀ (Real.sinh_pos_iff.mpr hη).ne']

/-- Combined spatial Laplacian on $f_1 \ln(\sinh \eta) + f_2 \ln(\tanh(\eta/2)) + f_3$ for
$\eta > 0$. -/
theorem radialHyperbolicLaplacian_second_case_comb (a₁ a₂ a₃ : ℝ) {η : ℝ} (hη : 0 < η) :
    radialHyperbolicLaplacian
      (fun ξ ↦ a₁ * Real.log (Real.sinh ξ) + a₂ * Real.log (Real.tanh (ξ / 2)) + a₃) η = a₁ := by
  rw [radialHyperbolicLaplacian_real_eq]
  have hev : (fun ξ ↦ Real.sinh ξ * deriv
        (fun r ↦ a₁ * Real.log (Real.sinh r) + a₂ * Real.log (Real.tanh (r / 2)) + a₃) ξ) =ᶠ[𝓝 η]
      fun ξ ↦ a₁ * Real.cosh ξ + a₂ := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with ξ hξ
    have hd := (((hasDerivAt_log_sinh hξ).const_mul a₁).fun_add
      ((hasDerivAt_log_tanh_half hξ).const_mul a₂)).add_const a₃
    rw [hd.deriv]
    have hs0 : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
    field_simp [hs0]
  have hd_cos : HasDerivAt (fun ξ ↦ a₁ * Real.cosh ξ + a₂) (a₁ * Real.sinh η) η :=
    ((Real.hasDerivAt_cosh η).const_mul a₁).add_const a₂
  rw [hev.deriv_eq, hd_cos.deriv]
  have hs0 : Real.sinh η ≠ 0 := (Real.sinh_pos_iff.mpr hη).ne'
  field_simp [hs0]

end BasisAction

/-! ### Three-Dimensional Invariant Subspace $W^3$ -/

section InvariantSubspace

/-- Basis functions $\{1, \ln(\sinh \eta), \ln(\tanh(\eta/2))\}$ restricted to $(0, \infty)$. -/
noncomputable def hyperbolicSubspaceGenerator : Fin 3 → (Set.Ioi (0 : ℝ) → ℝ)
  | 0 => fun _ ↦ 1
  | 1 => fun η ↦ Real.log (Real.sinh η.1)
  | 2 => fun η ↦ Real.log (Real.tanh (η.1 / 2))

/-- Definitional values of `hyperbolicSubspaceGenerator`. -/
@[simp]
lemma hyperbolicSubspaceGenerator_zero (η : Set.Ioi (0 : ℝ)) :
    hyperbolicSubspaceGenerator 0 η = 1 := by rfl

/-- Definitional values of `hyperbolicSubspaceGenerator` at index `1`. -/
@[simp]
lemma hyperbolicSubspaceGenerator_one (η : Set.Ioi (0 : ℝ)) :
    hyperbolicSubspaceGenerator 1 η = Real.log (Real.sinh η.1) := by rfl

/-- Definitional values of `hyperbolicSubspaceGenerator` at index `2`. -/
@[simp]
lemma hyperbolicSubspaceGenerator_two (η : Set.Ioi (0 : ℝ)) :
    hyperbolicSubspaceGenerator 2 η = Real.log (Real.tanh (η.1 / 2)) := by rfl

/-- The three-dimensional subspace $W^3 = \langle 1, \ln(\sinh \eta), \ln(\tanh(\eta / 2)) \rangle$
of functions on $(0, \infty)$. -/
noncomputable def hyperbolicInvariantSubspace : Submodule ℝ (Set.Ioi (0 : ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range hyperbolicSubspaceGenerator)

/-- Extension of a function on `Set.Ioi (0 : ℝ)` to `ℝ` by zero outside `(0, ∞)`. -/
noncomputable def extendByZeroIoi (v : Set.Ioi (0 : ℝ) → ℝ) (η : ℝ) : ℝ :=
  if h : 0 < η then v ⟨η, h⟩ else 0

private lemma extendByZeroIoi_of_pos (v : Set.Ioi (0 : ℝ) → ℝ) {η : ℝ} (hη : 0 < η) :
    extendByZeroIoi v η = v ⟨η, hη⟩ := by
  simp [extendByZeroIoi, hη]

private lemma radialHyperbolicLaplacian_extendByZeroIoi_comb (a₀ a₁ a₂ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    radialHyperbolicLaplacian
        (extendByZeroIoi (a₀ • hyperbolicSubspaceGenerator 0 +
          a₁ • hyperbolicSubspaceGenerator 1 + a₂ • hyperbolicSubspaceGenerator 2)) η = a₁ := by
  have hev : extendByZeroIoi (a₀ • hyperbolicSubspaceGenerator 0 +
        a₁ • hyperbolicSubspaceGenerator 1 + a₂ • hyperbolicSubspaceGenerator 2) =ᶠ[𝓝 η]
      fun ξ ↦ a₁ * Real.log (Real.sinh ξ) + a₂ * Real.log (Real.tanh (ξ / 2)) + a₀ := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with ξ hξ
    simp only [extendByZeroIoi_of_pos _ hξ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hyperbolicSubspaceGenerator_zero, hyperbolicSubspaceGenerator_one,
      hyperbolicSubspaceGenerator_two, mul_one]
    ring
  rw [radialHyperbolicLaplacian_congr hev, radialHyperbolicLaplacian_second_case_comb a₁ a₂ a₀ hη]

/-- The generators $1$, $\ln(\sinh \eta)$, $\ln(\tanh(\eta / 2))$ are linearly independent on
$(0, \infty)$. -/
theorem linearIndependent_hyperbolicSubspaceGenerator :
    LinearIndependent ℝ hyperbolicSubspaceGenerator := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfun : (fun ξ : Set.Ioi (0 : ℝ) ↦
      c 0 * 1 + c 1 * Real.log (Real.sinh ξ.1) + c 2 * Real.log (Real.tanh (ξ.1 / 2))) = 0 := by
    ext ξ
    have hξ := congrFun hc ξ
    simpa [Fin.sum_univ_three, hyperbolicSubspaceGenerator, smul_eq_mul, add_assoc] using hξ
  have hc1 : c 1 = 0 := by
    have hev : extendByZeroIoi (c 0 • hyperbolicSubspaceGenerator 0 +
          c 1 • hyperbolicSubspaceGenerator 1 + c 2 • hyperbolicSubspaceGenerator 2) =ᶠ[𝓝 (1 : ℝ)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with ξ hξ
      have hval := congrFun hfun ⟨ξ, hξ⟩
      simp only [extendByZeroIoi_of_pos _ hξ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hyperbolicSubspaceGenerator_zero, hyperbolicSubspaceGenerator_one,
        hyperbolicSubspaceGenerator_two]
      simpa using hval
    have hlap := radialHyperbolicLaplacian_congr hev
    rw [radialHyperbolicLaplacian_extendByZeroIoi_comb (c 0) (c 1) (c 2) zero_lt_one,
      radialHyperbolicLaplacian_const 0 1] at hlap
    exact hlap
  have hfun2 : ∀ ξ : ℝ, 0 < ξ → c 0 + c 2 * Real.log (Real.tanh (ξ / 2)) = 0 := by
    intro ξ hξ
    have h := congrFun hfun ⟨ξ, hξ⟩
    simp only [Pi.zero_apply, hc1, zero_mul, add_zero, mul_one] at h
    exact h
  have hc2 : c 2 = 0 := by
    have hev : (fun ξ : ℝ ↦ c 0 + c 2 * Real.log (Real.tanh (ξ / 2))) =ᶠ[𝓝 (1 : ℝ)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with ξ hξ
      exact hfun2 ξ hξ
    have hd : HasDerivAt (fun ξ : ℝ ↦ c 0 + c 2 * Real.log (Real.tanh (ξ / 2)))
        (c 2 * (Real.sinh 1)⁻¹) 1 := by
      simpa using ((hasDerivAt_log_tanh_half zero_lt_one).const_mul (c 2)).const_add (c 0)
    have h0 : deriv (fun ξ : ℝ ↦ c 0 + c 2 * Real.log (Real.tanh (ξ / 2))) 1 = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hd.deriv] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (Real.sinh_pos_iff.mpr zero_lt_one).ne')
  have hc0 : c 0 = 0 := by
    have h := hfun2 1 zero_lt_one
    simpa [hc2] using h
  intro i
  fin_cases i <;> assumption

/-- `hyperbolicInvariantSubspace` has dimension $3$. -/
theorem finrank_hyperbolicInvariantSubspace :
    Module.finrank ℝ hyperbolicInvariantSubspace = 3 := by
  have hli := linearIndependent_hyperbolicSubspaceGenerator
  rw [hyperbolicInvariantSubspace, finrank_span_eq_card hli, Fintype.card_fin]

/-- Characterization of membership in `hyperbolicInvariantSubspace`. -/
theorem mem_hyperbolicInvariantSubspace_iff {u : Set.Ioi (0 : ℝ) → ℝ} :
    u ∈ hyperbolicInvariantSubspace ↔ ∃ a₀ a₁ a₂ : ℝ, ∀ η : Set.Ioi (0 : ℝ),
      u η = a₁ * Real.log (Real.sinh η.1) + a₂ * Real.log (Real.tanh (η.1 / 2)) + a₀ := by
  rw [hyperbolicInvariantSubspace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, c 2, fun η ↦ ?_⟩
    simp [Fin.sum_univ_three, hyperbolicSubspaceGenerator, smul_eq_mul]
    ring
  · rintro ⟨a₀, a₁, a₂, hu⟩
    refine ⟨![a₀, a₁, a₂], ?_⟩
    ext η
    simp [Fin.sum_univ_three, hyperbolicSubspaceGenerator, smul_eq_mul, hu η]
    ring

/-- **Invariant subspace property**: $W^3$ is invariant under the nonlinear operator
$u \mapsto u\,\Delta_H u$ on $(0, \infty)$. -/
theorem mul_radialHyperbolicLaplacian_mem_hyperbolicInvariantSubspace
    {u : Set.Ioi (0 : ℝ) → ℝ} (hu : u ∈ hyperbolicInvariantSubspace) :
    (fun η : Set.Ioi (0 : ℝ) ↦ u η * radialHyperbolicLaplacian (extendByZeroIoi u) η.1) ∈
      hyperbolicInvariantSubspace := by
  rw [mem_hyperbolicInvariantSubspace_iff] at hu ⊢
  rcases hu with ⟨a₀, a₁, a₂, hu_eq⟩
  refine ⟨a₁ * a₀, a₁ * a₁, a₁ * a₂, fun η ↦ ?_⟩
  have hev : extendByZeroIoi u =ᶠ[𝓝 η.1]
      fun ξ ↦ a₁ * Real.log (Real.sinh ξ) + a₂ * Real.log (Real.tanh (ξ / 2)) + a₀ := by
    filter_upwards [isOpen_Ioi.mem_nhds η.2] with ξ hξ
    simpa only [extendByZeroIoi_of_pos _ hξ] using hu_eq ⟨ξ, hξ⟩
  rw [radialHyperbolicLaplacian_congr hev, radialHyperbolicLaplacian_second_case_comb a₁ a₂ a₀ η.2,
    hu_eq η]
  ring

end InvariantSubspace

/-! ### Geometric Bridge to `UpperHalfPlane` and `ModularForm.hyperbolicLaplacian` -/

section UpperHalfPlaneBridge

private lemma hasDerivAt_arcosh_comp {c : ℝ → ℝ} {t₀ dc : ℝ}
    (hc1 : 1 < c t₀) (hdc : HasDerivAt c dc t₀) :
    HasDerivAt (fun t ↦ Real.arcosh (c t)) (dc / Real.sqrt (c t₀ ^ 2 - 1)) t₀ := by
  simpa [div_eq_mul_inv, mul_comm] using hdc.arcosh hc1

private lemma deriv_deriv_comp_arcosh {g : ℝ → ℂ} {c : ℝ → ℝ} {t₀ dc ddc η : ℝ}
    (hη : 0 < η) (hcosh : c t₀ = Real.cosh η)
    (hg : ContDiffAt ℝ 2 g η)
    (hc_cont : ContinuousAt c t₀)
    (hc_deriv : ∀ᶠ t in 𝓝 t₀, HasDerivAt c (deriv c t) t)
    (hdc_eq : deriv c t₀ = dc)
    (hddc : HasDerivAt (deriv c) ddc t₀) :
    deriv (deriv (fun t ↦ g (Real.arcosh (c t)))) t₀ =
      (dc / Real.sinh η) ^ 2 • deriv (deriv g) η +
        ((ddc - Real.cosh η * (dc / Real.sinh η) ^ 2) / Real.sinh η) • deriv g η := by
  have hc1 : 1 < c t₀ := by
    rw [hcosh]
    exact Real.one_lt_cosh.mpr hη.ne'
  have hsinh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hsqrt_eq : Real.sqrt (c t₀ ^ 2 - 1) = Real.sinh η := by
    rw [hcosh, show Real.cosh η ^ 2 - 1 = Real.sinh η ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq η], Real.sqrt_sq hsinh_pos.le]
  have hsq_pos : 0 < c t₀ ^ 2 - 1 := by nlinarith [hc1]
  let u : ℝ → ℝ := fun t ↦ Real.arcosh (c t)
  have hu_at : u t₀ = η := by simp [u, hcosh, Real.arcosh_cosh hη.le]
  have hu_cont : ContinuousAt u t₀ :=
    (Real.continuousAt_arcosh hc1).comp hc_cont
  have hc_gt : ∀ᶠ t in 𝓝 t₀, 1 < c t := hc_cont.eventually (Ioi_mem_nhds hc1)
  have hg1 : ∀ᶠ r in 𝓝 η, DifferentiableAt ℝ g r :=
    (hg.eventually (by simp)).mono fun _ hr ↦ hr.differentiableAt (by norm_num)
  have hu_gt : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ g (u t) :=
    hu_cont.eventually (by simpa [hu_at] using hg1)
  have hev_d1 : deriv (fun t ↦ g (u t)) =ᶠ[𝓝 t₀]
      fun t ↦ (deriv c t / Real.sqrt (c t ^ 2 - 1)) • deriv g (u t) := by
    filter_upwards [hc_gt, hc_deriv, hu_gt] with t ht1 htd hgd
    have hud := hasDerivAt_arcosh_comp ht1 htd
    change deriv (g ∘ u) t = _
    rw [(hgd.hasDerivAt.scomp t hud).deriv]
  have hud_at : HasDerivAt u (dc / Real.sinh η) t₀ := by
    rw [← hsqrt_eq, ← hdc_eq]
    exact hasDerivAt_arcosh_comp hc1 hc_deriv.self_of_nhds
  have hden_d : HasDerivAt (fun t ↦ Real.sqrt (c t ^ 2 - 1))
      (c t₀ * dc / Real.sinh η) t₀ := by
    have hpoly : HasDerivAt (fun t ↦ c t ^ 2 - 1) (2 * c t₀ * dc) t₀ := by
      have h1 := ((hc_deriv.self_of_nhds.pow 2).sub_const 1)
      simpa [hdc_eq, mul_comm, mul_assoc] using h1
    have hsq := hpoly.sqrt hsq_pos.ne'
    refine hsq.congr_deriv ?_
    rw [hsqrt_eq]
    field_simp [hsinh_pos.ne']
  have hslope_d : HasDerivAt (fun t ↦ deriv c t / Real.sqrt (c t ^ 2 - 1))
      ((ddc - Real.cosh η * (dc / Real.sinh η) ^ 2) / Real.sinh η) t₀ := by
    have hq := hddc.div hden_d (by rw [hsqrt_eq]; exact hsinh_pos.ne')
    refine hq.congr_deriv ?_
    rw [hsqrt_eq, hcosh, hdc_eq]
    field_simp [hsinh_pos.ne']
  have hd_dg : HasDerivAt (fun t ↦ deriv g (u t)) ((dc / Real.sinh η) • deriv (deriv g) η) t₀ := by
    have hdg : DifferentiableAt ℝ (deriv g) η :=
      (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdg' : HasDerivAt (deriv g) (deriv (deriv g) η) (u t₀) := by
      simpa [hu_at] using hdg.hasDerivAt
    exact hdg'.scomp t₀ hud_at
  have hfinal := hslope_d.fun_smul hd_dg
  rw [hev_d1.deriv_eq, hfinal.deriv, hu_at, hsqrt_eq, hdc_eq]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **Geometric bridge to the Poincaré half-plane**: for any basepoint $z_0 \in \mathbb{H}$,
any $z \in \mathbb{H}$ with $z \neq z_0$, and any $g : \mathbb{R} \to \mathbb{C}$ that is $C^2$
at $\eta = \mathrm{dist}(z, z_0)$, the 2D hyperbolic Laplacian `ModularForm.hyperbolicLaplacian`
applied to the radial function $w \mapsto g(\mathrm{dist}(w, z_0))$ equals
$-\Delta_H g(\mathrm{dist}(z, z_0))$. -/
theorem hyperbolicLaplacian_comp_dist_eq_neg_radialHyperbolicLaplacian
    (z₀ z : ℍ) (hne : z ≠ z₀) {g : ℝ → ℂ} (hg : ContDiffAt ℝ 2 g (dist z z₀)) :
    ModularForm.hyperbolicLaplacian (fun w : ℍ ↦ g (dist w z₀)) z =
      -radialHyperbolicLaplacian g (dist z z₀) := by
  set η : ℝ := dist z z₀
  have hη : 0 < η := dist_pos.mpr hne
  have hs0 : Real.sinh η ≠ 0 := Real.sinh_ne_zero.mpr hη.ne'
  have hz0_im : 0 < z₀.im := z₀.im_pos
  have hz_im : 0 < z.im := z.im_pos
  let cx : ℝ → ℝ := fun t ↦ ((t - z₀.re) ^ 2 + z.im ^ 2 + z₀.im ^ 2) / (2 * z.im * z₀.im)
  let cy : ℝ → ℝ := fun t ↦ ((z.re - z₀.re) ^ 2 + t ^ 2 + z₀.im ^ 2) / (2 * t * z₀.im)
  have hcx_cosh : cx z.re = Real.cosh η := (UpperHalfPlane.cosh_dist' z z₀).symm
  have hcy_cosh : cy z.im = Real.cosh η := (UpperHalfPlane.cosh_dist' z z₀).symm
  have hx_ev : (fun t : ℝ ↦ ((fun w : ℍ ↦ g (dist w z₀)) ∘ UpperHalfPlane.ofComplex)
        ((t : ℂ) + (z.im : ℂ) * Complex.I)) =ᶠ[𝓝 z.re]
      fun t : ℝ ↦ g (Real.arcosh (cx t)) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have him : 0 < ((t : ℂ) + (z.im : ℂ) * Complex.I).im := by simp [hz_im]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    set w : ℍ := ⟨(t : ℂ) + (z.im : ℂ) * Complex.I, him⟩
    have hw_re : w.re = t := by simp [w]
    have hw_im : w.im = z.im := by simp [w]
    have hcw : Real.cosh (dist w z₀) = cx t := by
      simpa [hw_re, hw_im, cx] using UpperHalfPlane.cosh_dist' w z₀
    rw [← hcw, Real.arcosh_cosh dist_nonneg]
  have hy_ev : (fun t : ℝ ↦ ((fun w : ℍ ↦ g (dist w z₀)) ∘ UpperHalfPlane.ofComplex)
        ((z.re : ℂ) + (t : ℂ) * Complex.I)) =ᶠ[𝓝 z.im]
      fun t : ℝ ↦ g (Real.arcosh (cy t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hz_im] with t ht
    have him : 0 < ((z.re : ℂ) + (t : ℂ) * Complex.I).im := by simp [show 0 < t from ht]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    set w : ℍ := ⟨(z.re : ℂ) + (t : ℂ) * Complex.I, him⟩
    have hw_re : w.re = z.re := by simp [w]
    have hw_im : w.im = t := by simp [w]
    have hcw : Real.cosh (dist w z₀) = cy t := by
      simpa [hw_re, hw_im, cy] using UpperHalfPlane.cosh_dist' w z₀
    rw [← hcw, Real.arcosh_cosh dist_nonneg]
  have hcx_d : ∀ t : ℝ, HasDerivAt cx ((t - z₀.re) / (z.im * z₀.im)) t := fun t ↦ by
    have h :=
      ((((hasDerivAt_id t).sub_const z₀.re).pow 2).add_const (z.im ^ 2 + z₀.im ^ 2)).div_const
        (2 * z.im * z₀.im)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [cx, id, Pi.pow_apply]; ring)).congr_deriv ?_
    dsimp only [id]
    field_simp [hz_im.ne', hz0_im.ne']
    ring
  have hcx_deriv_eq : deriv cx = fun t ↦ (t - z₀.re) / (z.im * z₀.im) :=
    funext fun t ↦ (hcx_d t).deriv
  have hcx_dd : HasDerivAt (deriv cx) (1 / (z.im * z₀.im)) z.re := by
    rw [hcx_deriv_eq]
    simpa using (((hasDerivAt_id z.re).sub_const z₀.re).div_const (z.im * z₀.im))
  let a : ℝ := (z.re - z₀.re) ^ 2 + z₀.im ^ 2
  have hcy_d : ∀ᶠ t in 𝓝 z.im, HasDerivAt cy ((t ^ 2 - a) / (2 * z₀.im * t ^ 2)) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hz_im] with t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ a + s ^ 2) (2 * t) t := by
      simpa [a] using ((hasDerivAt_pow 2 t).const_add a)
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * s * z₀.im) (2 * z₀.im) t := by
      have := (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const z₀.im)
      simpa [mul_assoc] using this
    have hdiv := hnum.fun_div hden (by positivity)
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      change cy s = (a + s ^ 2) / (2 * s * z₀.im)
      dsimp only [cy, a]
      ring)).congr_deriv ?_
    field_simp [ht0, hz0_im.ne']
    ring
  have hcy_deriv_ev : deriv cy =ᶠ[𝓝 z.im] fun t ↦ (t ^ 2 - a) / (2 * z₀.im * t ^ 2) :=
    hcy_d.mono fun _ ht ↦ ht.deriv
  have hcy_dd : HasDerivAt (deriv cy) (a / (z₀.im * z.im ^ 3)) z.im := by
    have hquot : HasDerivAt (fun t ↦ (t ^ 2 - a) / (2 * z₀.im * t ^ 2))
        (a / (z₀.im * z.im ^ 3)) z.im := by
      have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 - a) (2 * z.im) z.im := by
        simpa using (hasDerivAt_pow 2 z.im).sub_const a
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * z₀.im * t ^ 2) (2 * z₀.im * (2 * z.im)) z.im := by
        simpa using (hasDerivAt_pow 2 z.im).const_mul (2 * z₀.im)
      have hdiv := hnum.fun_div hden (by positivity)
      refine hdiv.congr_deriv ?_
      field_simp [hz_im.ne', hz0_im.ne']
      ring
    exact hquot.congr_of_eventuallyEq hcy_deriv_ev
  have hx_lap := deriv_deriv_comp_arcosh hη hcx_cosh hg
    (by fun_prop) (Eventually.of_forall fun t ↦ by rw [hcx_deriv_eq]; exact hcx_d t)
    rfl hcx_dd
  have hy_lap := deriv_deriv_comp_arcosh hη hcy_cosh hg
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
    (hcy_d.mono fun t ht ↦ by rw [ht.deriv]; exact ht)
    (hcy_deriv_ev.self_of_nhds) hcy_dd
  have hx_eq' : deriv (deriv (fun x : ℝ ↦ ((fun w : ℍ ↦ g (dist w z₀)) ∘
        UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * Complex.I))) z.re =
      deriv (deriv (fun t ↦ g (Real.arcosh (cx t)))) z.re :=
    hx_ev.deriv.deriv_eq
  have hy_eq' : deriv (deriv (fun y : ℝ ↦ ((fun w : ℍ ↦ g (dist w z₀)) ∘
        UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * Complex.I))) z.im =
      deriv (deriv (fun t ↦ g (Real.arcosh (cy t)))) z.im :=
    hy_ev.deriv.deriv_eq
  rw [ModularForm.hyperbolicLaplacian_def, hx_eq', hy_eq', hx_lap, hy_lap,
    radialHyperbolicLaplacian_eq_add_deriv2 hη.ne' hg]
  set dcx : ℝ := (z.re - z₀.re) / (z.im * z₀.im)
  set dcy : ℝ := (z.im ^ 2 - a) / (2 * z₀.im * z.im ^ 2)
  have hsum_sq : z.im ^ 2 * (dcx ^ 2 + dcy ^ 2) = Real.sinh η ^ 2 := by
    have hc_eq : Real.cosh η = (a + z.im ^ 2) / (2 * z.im * z₀.im) := by
      rw [← hcy_cosh]
      dsimp only [cy, a]
      ring
    have hsq : Real.sinh η ^ 2 = Real.cosh η ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq η]
    rw [hsq, hc_eq]
    dsimp only [dcx, dcy, a]
    field_simp [hz_im.ne', hz0_im.ne']
    ring
  have hsum_dd : z.im ^ 2 * (1 / (z.im * z₀.im) + a / (z₀.im * z.im ^ 3)) =
      2 * Real.cosh η := by
    have hc_eq : Real.cosh η = (a + z.im ^ 2) / (2 * z.im * z₀.im) := by
      rw [← hcy_cosh]
      dsimp only [cy, a]
      ring
    rw [hc_eq]
    dsimp only [a]
    field_simp [hz_im.ne', hz0_im.ne']
    ring
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    Complex.real_smul]
  have hid1 : ((z.im : ℂ) ^ 2) *
      ((((dcx / Real.sinh η) ^ 2 : ℝ) : ℂ) + (((dcy / Real.sinh η) ^ 2 : ℝ) : ℂ)) = 1 := by
    norm_cast
    rw [show (dcx / Real.sinh η) ^ 2 + (dcy / Real.sinh η) ^ 2 =
        (dcx ^ 2 + dcy ^ 2) / Real.sinh η ^ 2 by ring]
    rw [← mul_div_assoc, hsum_sq, div_self (pow_ne_zero 2 hs0)]
  have hid2 : ((z.im : ℂ) ^ 2) *
      ((((1 / (z.im * z₀.im) - Real.cosh η * (dcx / Real.sinh η) ^ 2) / Real.sinh η : ℝ) : ℂ) +
        (((a / (z₀.im * z.im ^ 3) - Real.cosh η * (dcy / Real.sinh η) ^ 2) / Real.sinh η : ℝ) :
          ℂ)) = ((Real.cosh η / Real.sinh η : ℝ) : ℂ) := by
    norm_cast
    have hcomb : z.im ^ 2 *
        ((1 / (z.im * z₀.im) - Real.cosh η * (dcx / Real.sinh η) ^ 2) / Real.sinh η +
          (a / (z₀.im * z.im ^ 3) - Real.cosh η * (dcy / Real.sinh η) ^ 2) / Real.sinh η) =
        (z.im ^ 2 * (1 / (z.im * z₀.im) + a / (z₀.im * z.im ^ 3)) -
          Real.cosh η * (z.im ^ 2 * (dcx ^ 2 + dcy ^ 2)) / Real.sinh η ^ 2) / Real.sinh η := by
      ring
    rw [hcomb, hsum_dd, hsum_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs0)]
    ring
  have hdcx_eq : deriv cx z.re = dcx := (hcx_d z.re).deriv
  rw [hdcx_eq]
  change -((z.im : ℂ) ^ 2) * _ = _
  calc -((z.im : ℂ) ^ 2) *
        ((((dcx / Real.sinh η) ^ 2 : ℝ) : ℂ) * deriv (deriv g) η +
            (((1 / (z.im * z₀.im) - Real.cosh η * (dcx / Real.sinh η) ^ 2) / Real.sinh η : ℝ) :
              ℂ) * deriv g η +
          ((((dcy / Real.sinh η) ^ 2 : ℝ) : ℂ) * deriv (deriv g) η +
            (((a / (z₀.im * z.im ^ 3) - Real.cosh η * (dcy / Real.sinh η) ^ 2) / Real.sinh η :
              ℝ) : ℂ) * deriv g η))
      = -((((z.im : ℂ) ^ 2) * ((((dcx / Real.sinh η) ^ 2 : ℝ) : ℂ) +
            (((dcy / Real.sinh η) ^ 2 : ℝ) : ℂ))) * deriv (deriv g) η +
          (((z.im : ℂ) ^ 2) *
            ((((1 / (z.im * z₀.im) - Real.cosh η * (dcx / Real.sinh η) ^ 2) / Real.sinh η :
              ℝ) : ℂ) +
              (((a / (z₀.im * z.im ^ 3) - Real.cosh η * (dcy / Real.sinh η) ^ 2) / Real.sinh η :
                ℝ) : ℂ))) * deriv g η) := by ring
    _ = -(1 * deriv (deriv g) η + ((Real.cosh η / Real.sinh η : ℝ) : ℂ) * deriv g η) := by
        rw [hid1, hid2]
    _ = -(deriv (deriv g) η + ((Real.cosh η / Real.sinh η : ℝ) : ℂ) * deriv g η) := by ring

end UpperHalfPlaneBridge

end Papers.arxiv_2309_13400
