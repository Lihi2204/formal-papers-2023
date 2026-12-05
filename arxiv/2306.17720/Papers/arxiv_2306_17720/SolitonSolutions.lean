module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Reinhardt, Dean Lee, Wolfgang P.
   Schleich, Matthias Meister, "Conformal duality of the nonlinear Schr\"odinger equation:
   Theory and applications to parameter estimation", arXiv:2306.17720 (v1),
   https://arxiv.org/abs/2306.17720. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17720.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Trigonometric and Solitonic Solutions, Conformal Reduction, and Imaginary Duality

Formalization under standard Lean axioms of the explicit trigonometric and hyperbolic/solitonic
stationary density profiles, their differential equations, conformal M\"obius reduction from the
cubic-quintic to the cubic NLSE, and imaginary-coordinate duality $x = i \tilde{x}$ from the
Supplemental Material of:
David B. Reinhardt, Dean Lee, Wolfgang P. Schleich, and Matthias Meister,
*"Conformal duality of the nonlinear Schr\"odinger equation: Theory and applications to
parameter estimation"*, `arXiv:2306.17720v1` (2023), Eqs. (S37)--(S40).

## Main declarations

- `Papers.arxiv_2306_17720.linearTrigDensity`, `linearHypDensity`, `cubicTrigDensity`,
  `cubicBrightSolitonDensity`, `cqTrigDensity`, and `cqFlatTopSolitonDensity`: Explicit
  trigonometric and hyperbolic/solitonic density profiles (Eqs. (S37)--(S38)) with their ODEs.
- `Papers.arxiv_2306_17720.soliton_coefficients_paper_counterexample` and
  `soliton_conformal_reduction_repaired`: Counterexample and $\rho_0^{-1}$-repaired M\"obius
  conformal reduction between cubic-quintic and cubic profiles (Eqs. (S39)--(S40)).
- `Papers.arxiv_2306_17720.imaginary_coord_moebius_params`, `imaginary_coord_cos_eq_cosh`, and
  `imaginary_coord_sin_sq_eq_neg_sinh_sq`: Imaginary coordinate transformation $x = i \tilde{x}$
  mapping trigonometric solutions of $P$ to hyperbolic solutions of $-P$.
-/

public section

namespace Papers.arxiv_2306_17720

/-! ### Trigonometric and hyperbolic/solitonic solutions (Eqs. (S37)--(S38)) -/

/-- Trigonometric oscillating density profile of the linear Schr\"odinger equation (Eq. (S37)):
$\lambda(x_1) = (\lambda_2 - \lambda_1)\sin^2(\kappa_1 x_1) + \lambda_1$. -/
noncomputable def linearTrigDensity (lam₁ lam₂ κ₁ x₁ : ℝ) : ℝ :=
  (lam₂ - lam₁) * Real.sin (κ₁ * x₁) ^ 2 + lam₁

@[simp]
theorem linearTrigDensity_apply (lam₁ lam₂ κ₁ x₁ : ℝ) :
    linearTrigDensity lam₁ lam₂ κ₁ x₁ = (lam₂ - lam₁) * Real.sin (κ₁ * x₁) ^ 2 + lam₁ := by
  unfold linearTrigDensity; rfl

/-- Hyperbolic density profile of the linear Schr\"odinger equation (Eq. (S38)):
$\tilde{\lambda}(\tilde{x}_1) =
(\lambda_2 - \lambda_1)\sinh^2(\kappa_1 \tilde{x}_1) + \lambda_1$. -/
noncomputable def linearHypDensity (lam₁ lam₂ κ₁ x₁ : ℝ) : ℝ :=
  (lam₂ - lam₁) * Real.sinh (κ₁ * x₁) ^ 2 + lam₁

@[simp]
theorem linearHypDensity_apply (lam₁ lam₂ κ₁ x₁ : ℝ) :
    linearHypDensity lam₁ lam₂ κ₁ x₁ = (lam₂ - lam₁) * Real.sinh (κ₁ * x₁) ^ 2 + lam₁ := by
  unfold linearHypDensity; rfl

/-- Trigonometric density profile of the cubic NLSE (Eq. (S37)):
$\rho(x_2) = \frac{\rho_0}{1 + \cos(2\kappa_2 x_2)}$. -/
noncomputable def cubicTrigDensity (ρ₀ κ₂ x₂ : ℝ) : ℝ :=
  ρ₀ / (1 + Real.cos (2 * κ₂ * x₂))

@[simp]
theorem cubicTrigDensity_apply (ρ₀ κ₂ x₂ : ℝ) :
    cubicTrigDensity ρ₀ κ₂ x₂ = ρ₀ / (1 + Real.cos (2 * κ₂ * x₂)) := by
  unfold cubicTrigDensity; rfl

/-- Elementary bright soliton density profile of the cubic NLSE (Eq. (S38)):
$\tilde{\rho}(\tilde{x}_2) = \frac{\rho_0}{1 + \cosh(2\kappa_2 \tilde{x}_2)}$. -/
noncomputable def cubicBrightSolitonDensity (ρ₀ κ₂ x₂ : ℝ) : ℝ :=
  ρ₀ / (1 + Real.cosh (2 * κ₂ * x₂))

@[simp]
theorem cubicBrightSolitonDensity_apply (ρ₀ κ₂ x₂ : ℝ) :
    cubicBrightSolitonDensity ρ₀ κ₂ x₂ = ρ₀ / (1 + Real.cosh (2 * κ₂ * x₂)) := by
  unfold cubicBrightSolitonDensity; rfl

/-- Trigonometric oscillating density profile of the cubic-quintic NLSE (Eq. (S37)):
$\sigma(x_3) = \frac{\sigma_0 \eta}{1 + \sqrt{1 - \eta}\cos(2\kappa_3 x_3)}$. -/
noncomputable def cqTrigDensity (σ₀ η κ₃ x₃ : ℝ) : ℝ :=
  σ₀ * η / (1 + Real.sqrt (1 - η) * Real.cos (2 * κ₃ * x₃))

@[simp]
theorem cqTrigDensity_apply (σ₀ η κ₃ x₃ : ℝ) :
    cqTrigDensity σ₀ η κ₃ x₃ = σ₀ * η / (1 + Real.sqrt (1 - η) * Real.cos (2 * κ₃ * x₃)) := by
  unfold cqTrigDensity; rfl

/-- Flat-top soliton density profile of the cubic-quintic NLSE (Eq. (S38)):
$\tilde{\sigma}(\tilde{x}_3) =
\frac{\sigma_0 \eta}{1 + \sqrt{1 - \eta}\cosh(2\kappa_3 \tilde{x}_3)}$. -/
noncomputable def cqFlatTopSolitonDensity (σ₀ η κ₃ x₃ : ℝ) : ℝ :=
  σ₀ * η / (1 + Real.sqrt (1 - η) * Real.cosh (2 * κ₃ * x₃))

@[simp]
theorem cqFlatTopSolitonDensity_apply (σ₀ η κ₃ x₃ : ℝ) :
    cqFlatTopSolitonDensity σ₀ η κ₃ x₃ =
      σ₀ * η / (1 + Real.sqrt (1 - η) * Real.cosh (2 * κ₃ * x₃)) := by
  unfold cqFlatTopSolitonDensity; rfl

/-- Quadratic ODE satisfied by `linearTrigDensity` (Eq. (S37)):
$(d\lambda/dx_1)^2 = -4\kappa_1^2 (\lambda - \lambda_1)(\lambda - \lambda_2)$. -/
theorem linearTrigDensity_ode (lam₁ lam₂ κ₁ x₁ : ℝ) :
    deriv (linearTrigDensity lam₁ lam₂ κ₁) x₁ ^ 2 =
      -4 * κ₁ ^ 2 * (linearTrigDensity lam₁ lam₂ κ₁ x₁ - lam₁) *
        (linearTrigDensity lam₁ lam₂ κ₁ x₁ - lam₂) := by
  have h1 : HasDerivAt (fun t ↦ κ₁ * t) κ₁ x₁ := by
    simpa using (hasDerivAt_id x₁).const_mul κ₁
  have h2 : HasDerivAt (fun t ↦ Real.sin (κ₁ * t)) (Real.cos (κ₁ * x₁) * κ₁) x₁ :=
    (Real.hasDerivAt_sin (κ₁ * x₁)).comp x₁ h1
  have hsq : HasDerivAt (fun t ↦ Real.sin (κ₁ * t) ^ 2)
      (Real.cos (κ₁ * x₁) * κ₁ * Real.sin (κ₁ * x₁) +
        Real.sin (κ₁ * x₁) * (Real.cos (κ₁ * x₁) * κ₁)) x₁ := by
    simpa only [sq] using h2.fun_mul h2
  have hfn : linearTrigDensity lam₁ lam₂ κ₁ =
      fun t ↦ (lam₂ - lam₁) * Real.sin (κ₁ * t) ^ 2 + lam₁ := by
    ext t; exact linearTrigDensity_apply lam₁ lam₂ κ₁ t
  have hd : HasDerivAt (linearTrigDensity lam₁ lam₂ κ₁)
      ((lam₂ - lam₁) * (Real.cos (κ₁ * x₁) * κ₁ * Real.sin (κ₁ * x₁) +
        Real.sin (κ₁ * x₁) * (Real.cos (κ₁ * x₁) * κ₁))) x₁ := by
    rw [hfn]
    exact (hsq.const_mul (lam₂ - lam₁)).add_const lam₁
  rw [hd.deriv, linearTrigDensity_apply]
  have hcs : Real.cos (κ₁ * x₁) ^ 2 = 1 - Real.sin (κ₁ * x₁) ^ 2 :=
    Real.cos_sq' (κ₁ * x₁)
  calc
    ((lam₂ - lam₁) * (Real.cos (κ₁ * x₁) * κ₁ * Real.sin (κ₁ * x₁) +
        Real.sin (κ₁ * x₁) * (Real.cos (κ₁ * x₁) * κ₁))) ^ 2
      = 4 * κ₁ ^ 2 * (lam₂ - lam₁) ^ 2 * Real.sin (κ₁ * x₁) ^ 2 * Real.cos (κ₁ * x₁) ^ 2 := by ring
    _ = 4 * κ₁ ^ 2 * (lam₂ - lam₁) ^ 2 * Real.sin (κ₁ * x₁) ^ 2 *
          (1 - Real.sin (κ₁ * x₁) ^ 2) := by rw [hcs]
    _ = -4 * κ₁ ^ 2 * (((lam₂ - lam₁) * Real.sin (κ₁ * x₁) ^ 2 + lam₁) - lam₁) *
          (((lam₂ - lam₁) * Real.sin (κ₁ * x₁) ^ 2 + lam₁) - lam₂) := by ring

/-- Quadratic ODE satisfied by `linearHypDensity` (Eq. (S38)), exhibiting the opposite leading
sign $+4\kappa_1^2$ compared to `linearTrigDensity_ode`:
$(d\tilde{\lambda}/dx_1)^2 = 4\kappa_1^2 (\tilde{\lambda} - \lambda_1)
(\tilde{\lambda} + \lambda_2 - 2\lambda_1)$. -/
theorem linearHypDensity_ode (lam₁ lam₂ κ₁ x₁ : ℝ) :
    deriv (linearHypDensity lam₁ lam₂ κ₁) x₁ ^ 2 =
      4 * κ₁ ^ 2 * (linearHypDensity lam₁ lam₂ κ₁ x₁ - lam₁) *
        (linearHypDensity lam₁ lam₂ κ₁ x₁ + lam₂ - 2 * lam₁) := by
  have h1 : HasDerivAt (fun t ↦ κ₁ * t) κ₁ x₁ := by
    simpa using (hasDerivAt_id x₁).const_mul κ₁
  have h2 : HasDerivAt (fun t ↦ Real.sinh (κ₁ * t)) (Real.cosh (κ₁ * x₁) * κ₁) x₁ :=
    (Real.hasDerivAt_sinh (κ₁ * x₁)).comp x₁ h1
  have hsq : HasDerivAt (fun t ↦ Real.sinh (κ₁ * t) ^ 2)
      (Real.cosh (κ₁ * x₁) * κ₁ * Real.sinh (κ₁ * x₁) +
        Real.sinh (κ₁ * x₁) * (Real.cosh (κ₁ * x₁) * κ₁)) x₁ := by
    simpa only [sq] using h2.fun_mul h2
  have hfn : linearHypDensity lam₁ lam₂ κ₁ =
      fun t ↦ (lam₂ - lam₁) * Real.sinh (κ₁ * t) ^ 2 + lam₁ := by
    ext t; exact linearHypDensity_apply lam₁ lam₂ κ₁ t
  have hd : HasDerivAt (linearHypDensity lam₁ lam₂ κ₁)
      ((lam₂ - lam₁) * (Real.cosh (κ₁ * x₁) * κ₁ * Real.sinh (κ₁ * x₁) +
        Real.sinh (κ₁ * x₁) * (Real.cosh (κ₁ * x₁) * κ₁))) x₁ := by
    rw [hfn]
    exact (hsq.const_mul (lam₂ - lam₁)).add_const lam₁
  rw [hd.deriv, linearHypDensity_apply]
  have hch : Real.cosh (κ₁ * x₁) ^ 2 = Real.sinh (κ₁ * x₁) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (κ₁ * x₁)]
  calc
    ((lam₂ - lam₁) * (Real.cosh (κ₁ * x₁) * κ₁ * Real.sinh (κ₁ * x₁) +
        Real.sinh (κ₁ * x₁) * (Real.cosh (κ₁ * x₁) * κ₁))) ^ 2
      = 4 * κ₁ ^ 2 * (lam₂ - lam₁) ^ 2 * Real.sinh (κ₁ * x₁) ^ 2 *
          Real.cosh (κ₁ * x₁) ^ 2 := by ring
    _ = 4 * κ₁ ^ 2 * (lam₂ - lam₁) ^ 2 * Real.sinh (κ₁ * x₁) ^ 2 *
          (Real.sinh (κ₁ * x₁) ^ 2 + 1) := by rw [hch]
    _ = 4 * κ₁ ^ 2 * (((lam₂ - lam₁) * Real.sinh (κ₁ * x₁) ^ 2 + lam₁) - lam₁) *
          (((lam₂ - lam₁) * Real.sinh (κ₁ * x₁) ^ 2 + lam₁) + lam₂ - 2 * lam₁) := by ring

/-- Cubic ODE satisfied by `cubicTrigDensity` (Eq. (S37)):
$(d\rho/dx_2)^2 = \frac{8 \kappa_2^2}{\rho_0} \rho^2 (\rho - \rho_0 / 2)$. -/
theorem cubicTrigDensity_ode {ρ₀ κ₂ x₂ : ℝ}
    (hρ : ρ₀ ≠ 0) (hden : 1 + Real.cos (2 * κ₂ * x₂) ≠ 0) :
    deriv (cubicTrigDensity ρ₀ κ₂) x₂ ^ 2 =
      (8 * κ₂ ^ 2 / ρ₀) * cubicTrigDensity ρ₀ κ₂ x₂ ^ 2 *
        (cubicTrigDensity ρ₀ κ₂ x₂ - ρ₀ / 2) := by
  have h1 : HasDerivAt (fun t ↦ 2 * κ₂ * t) (2 * κ₂) x₂ := by
    simpa using (hasDerivAt_id x₂).const_mul (2 * κ₂)
  have h2 : HasDerivAt (fun t ↦ 1 + Real.cos (2 * κ₂ * t))
      (-Real.sin (2 * κ₂ * x₂) * (2 * κ₂)) x₂ := by
    simpa using ((Real.hasDerivAt_cos (2 * κ₂ * x₂)).comp x₂ h1).const_add 1
  have hfn : cubicTrigDensity ρ₀ κ₂ = fun t ↦ ρ₀ * (1 + Real.cos (2 * κ₂ * t))⁻¹ := by
    ext t; rw [cubicTrigDensity_apply, div_eq_mul_inv]
  have hd : HasDerivAt (cubicTrigDensity ρ₀ κ₂)
      (ρ₀ * (-(-Real.sin (2 * κ₂ * x₂) * (2 * κ₂)) / (1 + Real.cos (2 * κ₂ * x₂)) ^ 2)) x₂ := by
    rw [hfn]
    exact (h2.inv hden).const_mul ρ₀
  rw [hd.deriv, cubicTrigDensity_apply]
  have hsn : Real.sin (2 * κ₂ * x₂) ^ 2 = 1 - Real.cos (2 * κ₂ * x₂) ^ 2 :=
    Real.sin_sq (2 * κ₂ * x₂)
  have h1' :
      (ρ₀ * (-(-Real.sin (2 * κ₂ * x₂) * (2 * κ₂)) / (1 + Real.cos (2 * κ₂ * x₂)) ^ 2)) ^ 2 =
      4 * κ₂ ^ 2 * ρ₀ ^ 2 * (1 - Real.cos (2 * κ₂ * x₂) ^ 2) /
        (1 + Real.cos (2 * κ₂ * x₂)) ^ 4 := by
    have hpow : ((1 + Real.cos (2 * κ₂ * x₂)) ^ 2) ^ 2 =
        (1 + Real.cos (2 * κ₂ * x₂)) ^ 4 := by ring
    rw [mul_pow, div_pow, hpow]
    calc
      ρ₀ ^ 2 * ((-(-Real.sin (2 * κ₂ * x₂) * (2 * κ₂))) ^ 2 / (1 + Real.cos (2 * κ₂ * x₂)) ^ 4)
        = 4 * κ₂ ^ 2 * ρ₀ ^ 2 * Real.sin (2 * κ₂ * x₂) ^ 2 /
            (1 + Real.cos (2 * κ₂ * x₂)) ^ 4 := by ring
      _ = 4 * κ₂ ^ 2 * ρ₀ ^ 2 * (1 - Real.cos (2 * κ₂ * x₂) ^ 2) /
            (1 + Real.cos (2 * κ₂ * x₂)) ^ 4 := by rw [hsn]
  rw [h1']
  set u := 2 * κ₂ * x₂
  simp only [div_pow]
  field_simp [hρ, hden]
  ring

/-- Cubic ODE satisfied by `cubicBrightSolitonDensity` (Eq. (S38)), exhibiting the
opposite sign $-\frac{8 \kappa_2^2}{\rho_0}$ compared to `cubicTrigDensity_ode`:
$(d\tilde{\rho}/dx_2)^2 =
-\frac{8 \kappa_2^2}{\rho_0} \tilde{\rho}^2 (\tilde{\rho} - \rho_0 / 2)$. -/
theorem cubicBrightSolitonDensity_ode {ρ₀ κ₂ : ℝ} (hρ : ρ₀ ≠ 0) (x₂ : ℝ) :
    deriv (cubicBrightSolitonDensity ρ₀ κ₂) x₂ ^ 2 =
      -(8 * κ₂ ^ 2 / ρ₀) * cubicBrightSolitonDensity ρ₀ κ₂ x₂ ^ 2 *
        (cubicBrightSolitonDensity ρ₀ κ₂ x₂ - ρ₀ / 2) := by
  have hden_pos : 0 < 1 + Real.cosh (2 * κ₂ * x₂) := by
    linarith [Real.one_le_cosh (2 * κ₂ * x₂)]
  have hden : 1 + Real.cosh (2 * κ₂ * x₂) ≠ 0 := ne_of_gt hden_pos
  have h1 : HasDerivAt (fun t ↦ 2 * κ₂ * t) (2 * κ₂) x₂ := by
    simpa using (hasDerivAt_id x₂).const_mul (2 * κ₂)
  have h2 : HasDerivAt (fun t ↦ 1 + Real.cosh (2 * κ₂ * t))
      (Real.sinh (2 * κ₂ * x₂) * (2 * κ₂)) x₂ := by
    simpa using ((Real.hasDerivAt_cosh (2 * κ₂ * x₂)).comp x₂ h1).const_add 1
  have hfn : cubicBrightSolitonDensity ρ₀ κ₂ =
      fun t ↦ ρ₀ * (1 + Real.cosh (2 * κ₂ * t))⁻¹ := by
    ext t; rw [cubicBrightSolitonDensity_apply, div_eq_mul_inv]
  have hd : HasDerivAt (cubicBrightSolitonDensity ρ₀ κ₂)
      (ρ₀ * (-(Real.sinh (2 * κ₂ * x₂) * (2 * κ₂)) /
        (1 + Real.cosh (2 * κ₂ * x₂)) ^ 2)) x₂ := by
    rw [hfn]
    exact (h2.inv hden).const_mul ρ₀
  rw [hd.deriv, cubicBrightSolitonDensity_apply]
  have hsh : Real.sinh (2 * κ₂ * x₂) ^ 2 = Real.cosh (2 * κ₂ * x₂) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (2 * κ₂ * x₂)]
  have h1' :
      (ρ₀ * (-(Real.sinh (2 * κ₂ * x₂) * (2 * κ₂)) /
        (1 + Real.cosh (2 * κ₂ * x₂)) ^ 2)) ^ 2 =
      4 * κ₂ ^ 2 * ρ₀ ^ 2 * (Real.cosh (2 * κ₂ * x₂) ^ 2 - 1) /
        (1 + Real.cosh (2 * κ₂ * x₂)) ^ 4 := by
    have hpow : ((1 + Real.cosh (2 * κ₂ * x₂)) ^ 2) ^ 2 =
        (1 + Real.cosh (2 * κ₂ * x₂)) ^ 4 := by ring
    rw [mul_pow, div_pow, hpow]
    calc
      ρ₀ ^ 2 * ((-(Real.sinh (2 * κ₂ * x₂) * (2 * κ₂))) ^ 2 /
          (1 + Real.cosh (2 * κ₂ * x₂)) ^ 4)
        = 4 * κ₂ ^ 2 * ρ₀ ^ 2 * Real.sinh (2 * κ₂ * x₂) ^ 2 /
            (1 + Real.cosh (2 * κ₂ * x₂)) ^ 4 := by ring
      _ = 4 * κ₂ ^ 2 * ρ₀ ^ 2 * (Real.cosh (2 * κ₂ * x₂) ^ 2 - 1) /
            (1 + Real.cosh (2 * κ₂ * x₂)) ^ 4 := by rw [hsh]
  rw [h1']
  set u := 2 * κ₂ * x₂
  simp only [div_pow]
  field_simp [hρ, hden]
  ring

/-- Quartic ODE satisfied by `cqTrigDensity` (Eq. (S37)):
$(d\sigma/dx_3)^2 = -\frac{4 \kappa_3^2}{\sigma_0^2 \eta} \sigma^2
(\sigma - \sigma_0(1 - \sqrt{1 - \eta}))(\sigma - \sigma_0(1 + \sqrt{1 - \eta}))$. -/
theorem cqTrigDensity_ode {σ₀ η κ₃ x₃ : ℝ}
    (hσ : σ₀ ≠ 0) (hη_ne : η ≠ 0) (hη_lt : η < 1)
    (hden : 1 + Real.sqrt (1 - η) * Real.cos (2 * κ₃ * x₃) ≠ 0) :
    deriv (cqTrigDensity σ₀ η κ₃) x₃ ^ 2 =
      -(4 * κ₃ ^ 2 / (σ₀ ^ 2 * η)) * cqTrigDensity σ₀ η κ₃ x₃ ^ 2 *
        (cqTrigDensity σ₀ η κ₃ x₃ - σ₀ * (1 - Real.sqrt (1 - η))) *
        (cqTrigDensity σ₀ η κ₃ x₃ - σ₀ * (1 + Real.sqrt (1 - η))) := by
  set α := Real.sqrt (1 - η)
  have hα_sq : α ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
  have h1 : HasDerivAt (fun t ↦ 2 * κ₃ * t) (2 * κ₃) x₃ := by
    simpa using (hasDerivAt_id x₃).const_mul (2 * κ₃)
  have h2 : HasDerivAt (fun t ↦ 1 + α * Real.cos (2 * κ₃ * t))
      (α * (-Real.sin (2 * κ₃ * x₃) * (2 * κ₃))) x₃ := by
    simpa using (((Real.hasDerivAt_cos (2 * κ₃ * x₃)).comp x₃ h1).const_mul α).const_add 1
  have hfn : cqTrigDensity σ₀ η κ₃ =
      fun t ↦ (σ₀ * η) * (1 + α * Real.cos (2 * κ₃ * t))⁻¹ := by
    ext t; rw [cqTrigDensity_apply, div_eq_mul_inv]
  have hd : HasDerivAt (cqTrigDensity σ₀ η κ₃)
      ((σ₀ * η) * (-(α * (-Real.sin (2 * κ₃ * x₃) * (2 * κ₃))) /
        (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 2)) x₃ := by
    rw [hfn]
    exact (h2.inv hden).const_mul (σ₀ * η)
  rw [hd.deriv, cqTrigDensity_apply]
  change ((σ₀ * η) * (-(α * (-Real.sin (2 * κ₃ * x₃) * (2 * κ₃))) /
      (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 2)) ^ 2 =
    -(4 * κ₃ ^ 2 / (σ₀ ^ 2 * η)) * (σ₀ * η / (1 + α * Real.cos (2 * κ₃ * x₃))) ^ 2 *
      (σ₀ * η / (1 + α * Real.cos (2 * κ₃ * x₃)) - σ₀ * (1 - α)) *
      (σ₀ * η / (1 + α * Real.cos (2 * κ₃ * x₃)) - σ₀ * (1 + α))
  have hsn : Real.sin (2 * κ₃ * x₃) ^ 2 = 1 - Real.cos (2 * κ₃ * x₃) ^ 2 :=
    Real.sin_sq (2 * κ₃ * x₃)
  have h1' :
      ((σ₀ * η) * (-(α * (-Real.sin (2 * κ₃ * x₃) * (2 * κ₃))) /
        (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 2)) ^ 2 =
      4 * κ₃ ^ 2 * σ₀ ^ 2 * η ^ 2 * α ^ 2 * (1 - Real.cos (2 * κ₃ * x₃) ^ 2) /
        (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 4 := by
    have hpow : ((1 + α * Real.cos (2 * κ₃ * x₃)) ^ 2) ^ 2 =
        (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 4 := by ring
    rw [mul_pow, div_pow, hpow]
    calc
      (σ₀ * η) ^ 2 * ((-(α * (-Real.sin (2 * κ₃ * x₃) * (2 * κ₃)))) ^ 2 /
          (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 4)
        = 4 * κ₃ ^ 2 * σ₀ ^ 2 * η ^ 2 * α ^ 2 * Real.sin (2 * κ₃ * x₃) ^ 2 /
            (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 4 := by ring
      _ = 4 * κ₃ ^ 2 * σ₀ ^ 2 * η ^ 2 * α ^ 2 * (1 - Real.cos (2 * κ₃ * x₃) ^ 2) /
            (1 + α * Real.cos (2 * κ₃ * x₃)) ^ 4 := by rw [hsn]
  rw [h1']
  set u := 2 * κ₃ * x₃
  simp only [div_pow, mul_pow]
  field_simp [hσ, hη_ne, hden]
  ring_nf
  linear_combination
    -κ₃ ^ 2 * (1 - η + 2 * α * Real.cos u + α ^ 2 * Real.cos u ^ 2) * hα_sq

/-- Quartic ODE satisfied by `cqFlatTopSolitonDensity` (Eq. (S38)), exhibiting the opposite
sign $+\frac{4 \kappa_3^2}{\sigma_0^2 \eta}$ compared to `cqTrigDensity_ode`:
$(d\tilde{\sigma}/dx_3)^2 = \frac{4 \kappa_3^2}{\sigma_0^2 \eta} \tilde{\sigma}^2
(\tilde{\sigma} - \sigma_0(1 - \sqrt{1 - \eta}))
(\tilde{\sigma} - \sigma_0(1 + \sqrt{1 - \eta}))$. -/
theorem cqFlatTopSolitonDensity_ode {σ₀ η κ₃ : ℝ}
    (hσ : σ₀ ≠ 0) (hη_pos : 0 < η) (hη_lt : η < 1) (x₃ : ℝ) :
    deriv (cqFlatTopSolitonDensity σ₀ η κ₃) x₃ ^ 2 =
      (4 * κ₃ ^ 2 / (σ₀ ^ 2 * η)) * cqFlatTopSolitonDensity σ₀ η κ₃ x₃ ^ 2 *
        (cqFlatTopSolitonDensity σ₀ η κ₃ x₃ - σ₀ * (1 - Real.sqrt (1 - η))) *
        (cqFlatTopSolitonDensity σ₀ η κ₃ x₃ - σ₀ * (1 + Real.sqrt (1 - η))) := by
  set α := Real.sqrt (1 - η)
  have hα_nonneg : 0 ≤ α := Real.sqrt_nonneg _
  have hα_sq : α ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
  have hch_pos : 0 < Real.cosh (2 * κ₃ * x₃) := Real.cosh_pos _
  have hden_pos : 0 < 1 + α * Real.cosh (2 * κ₃ * x₃) := by
    nlinarith
  have hden : 1 + α * Real.cosh (2 * κ₃ * x₃) ≠ 0 := ne_of_gt hden_pos
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have h1 : HasDerivAt (fun t ↦ 2 * κ₃ * t) (2 * κ₃) x₃ := by
    simpa using (hasDerivAt_id x₃).const_mul (2 * κ₃)
  have h2 : HasDerivAt (fun t ↦ 1 + α * Real.cosh (2 * κ₃ * t))
      (α * (Real.sinh (2 * κ₃ * x₃) * (2 * κ₃))) x₃ := by
    simpa using (((Real.hasDerivAt_cosh (2 * κ₃ * x₃)).comp x₃ h1).const_mul α).const_add 1
  have hfn : cqFlatTopSolitonDensity σ₀ η κ₃ =
      fun t ↦ (σ₀ * η) * (1 + α * Real.cosh (2 * κ₃ * t))⁻¹ := by
    ext t; rw [cqFlatTopSolitonDensity_apply, div_eq_mul_inv]
  have hd : HasDerivAt (cqFlatTopSolitonDensity σ₀ η κ₃)
      ((σ₀ * η) * (-(α * (Real.sinh (2 * κ₃ * x₃) * (2 * κ₃))) /
        (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 2)) x₃ := by
    rw [hfn]
    exact (h2.inv hden).const_mul (σ₀ * η)
  rw [hd.deriv, cqFlatTopSolitonDensity_apply]
  change ((σ₀ * η) * (-(α * (Real.sinh (2 * κ₃ * x₃) * (2 * κ₃))) /
      (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 2)) ^ 2 =
    (4 * κ₃ ^ 2 / (σ₀ ^ 2 * η)) * (σ₀ * η / (1 + α * Real.cosh (2 * κ₃ * x₃))) ^ 2 *
      (σ₀ * η / (1 + α * Real.cosh (2 * κ₃ * x₃)) - σ₀ * (1 - α)) *
      (σ₀ * η / (1 + α * Real.cosh (2 * κ₃ * x₃)) - σ₀ * (1 + α))
  have hsh : Real.sinh (2 * κ₃ * x₃) ^ 2 = Real.cosh (2 * κ₃ * x₃) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (2 * κ₃ * x₃)]
  have h1' :
      ((σ₀ * η) * (-(α * (Real.sinh (2 * κ₃ * x₃) * (2 * κ₃))) /
        (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 2)) ^ 2 =
      4 * κ₃ ^ 2 * σ₀ ^ 2 * η ^ 2 * α ^ 2 * (Real.cosh (2 * κ₃ * x₃) ^ 2 - 1) /
        (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 4 := by
    have hpow : ((1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 2) ^ 2 =
        (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 4 := by ring
    rw [mul_pow, div_pow, hpow]
    calc
      (σ₀ * η) ^ 2 * ((-(α * (Real.sinh (2 * κ₃ * x₃) * (2 * κ₃)))) ^ 2 /
          (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 4)
        = 4 * κ₃ ^ 2 * σ₀ ^ 2 * η ^ 2 * α ^ 2 * Real.sinh (2 * κ₃ * x₃) ^ 2 /
            (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 4 := by ring
      _ = 4 * κ₃ ^ 2 * σ₀ ^ 2 * η ^ 2 * α ^ 2 * (Real.cosh (2 * κ₃ * x₃) ^ 2 - 1) /
            (1 + α * Real.cosh (2 * κ₃ * x₃)) ^ 4 := by rw [hsh]
  rw [h1']
  set u := 2 * κ₃ * x₃
  simp only [div_pow, mul_pow]
  field_simp [hσ, hη_ne, hden]
  ring_nf
  linear_combination
    κ₃ ^ 2 * (1 - η + 2 * α * Real.cosh u + α ^ 2 * Real.cosh u ^ 2) * hα_sq

/-! ### Conformal reduction coefficients (Eqs. (S39)--(S40)) -/

/-- Counterexample showing that the printed coefficients $A, B, C, D$ in Eqs. (S39)--(S40)
satisfy $A/C = \sigma_0(1 + \sqrt{1 - \eta})$ and $AD - BC = \kappa_2 / \kappa_3$, yet map
$\tilde{\rho}(0) = 1$ to $1 \neq 1/2 = \tilde{\sigma}(0)$ because $\rho_0$ is placed in the
numerator of $A, C$ and denominator of $D$ instead of $\rho_0^{-1}$. -/
theorem soliton_coefficients_paper_counterexample :
    let ρ₀ : ℝ := 2
    let σ₀ : ℝ := 1
    let η : ℝ := 3 / 4
    let κ₂ : ℝ := 1
    let κ₃ : ℝ := 1
    let A : ℝ := Real.sqrt (κ₂ / κ₃) * Real.sqrt (ρ₀ * σ₀ * η / Real.sqrt (1 - η))
    let B : ℝ := 0
    let C : ℝ := Real.sqrt (κ₂ / κ₃) * Real.sqrt (ρ₀ / σ₀) *
      (1 / (1 + Real.sqrt (1 - η))) * Real.sqrt (η / Real.sqrt (1 - η))
    let D : ℝ := Real.sqrt (κ₂ / κ₃) * Real.sqrt (Real.sqrt (1 - η) / (ρ₀ * σ₀ * η))
    A / C = σ₀ * (1 + Real.sqrt (1 - η)) ∧
      A * D - B * C = κ₂ / κ₃ ∧
      moebiusTransform A B C D (cubicBrightSolitonDensity ρ₀ κ₂ 0) ≠
        cqFlatTopSolitonDensity σ₀ η κ₃ ((A * D - B * C) * 0) := by
  dsimp only
  have h14 : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
  have hsq14 : Real.sqrt ((1 : ℝ) - 3 / 4) = 1 / 2 := by
    rw [h14, Real.sqrt_sq (by norm_num)]
  have hsq3 : Real.sqrt (2 * 1 * (3 / 4) / (1 / 2)) = Real.sqrt 3 := by
    congr 1; norm_num
  have hsq32 : Real.sqrt ((3 / 4) / (1 / 2)) = Real.sqrt 3 / Real.sqrt 2 := by
    have : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
    rw [this, Real.sqrt_div (by norm_num)]
  have hsqD : Real.sqrt ((1 / 2) / (2 * 1 * (3 / 4))) = 1 / Real.sqrt 3 := by
    have : (1 / 2 : ℝ) / (2 * 1 * (3 / 4)) = 1 / 3 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [moebiusTransform_apply, cubicBrightSolitonDensity_apply,
    cqFlatTopSolitonDensity_apply, hsq14, hsq3, hsq32, hsqD, div_one, Real.sqrt_one, one_mul,
    mul_zero, Real.cosh_zero]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hsq2_ne, hsq3_ne]
  · simp only [zero_mul, sub_zero]
    field_simp [hsq3_ne]
  · intro h
    have h1 : Real.sqrt 3 / (Real.sqrt 2 * (1 / (1 + 1 / 2)) * (Real.sqrt 3 / Real.sqrt 2) +
        1 / Real.sqrt 3) = 1 := by
      have hden_ne : Real.sqrt 2 * (1 / (1 + 1 / 2)) * (Real.sqrt 3 / Real.sqrt 2) +
          1 / Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hden_ne, hsq2_ne, hsq3_ne]
      nlinarith [hsq3_sq]
    have h2 : (2 : ℝ) / (1 + 1) = 1 := by norm_num
    have h3 : (3 / 4 : ℝ) / (1 + 1 / 2 * 1) = 1 / 2 := by norm_num
    rw [h2, h3, mul_one, mul_one, add_zero, h1] at h
    norm_num at h

/-- Repaired M\"obius conformal reduction (Eqs. (S39)--(S40) with $\rho_0^{-1}$ in place of
$\rho_0$, i.e. $A' = A / \rho_0$, $B' = 0$, $C' = C / \rho_0$, $D' = \rho_0 D$): satisfies
$A' / C' = \sigma_0(1 + \sqrt{1 - \eta})$, $A' D' - B' C' = \kappa_2 / \kappa_3$, and maps
both `cubicTrigDensity` to `cqTrigDensity` and `cubicBrightSolitonDensity` to
`cqFlatTopSolitonDensity`. -/
theorem soliton_conformal_reduction_repaired {ρ₀ σ₀ η κ₂ κ₃ : ℝ}
    (hρ : 0 < ρ₀) (hσ : 0 < σ₀) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) :
    let α := Real.sqrt (1 - η)
    let r := Real.sqrt (κ₂ / κ₃)
    let A' := r * Real.sqrt (σ₀ * η / (ρ₀ * α))
    let B' := (0 : ℝ)
    let C' := r * (1 / (1 + α)) * Real.sqrt (η / (ρ₀ * σ₀ * α))
    let D' := r * Real.sqrt (ρ₀ * α / (σ₀ * η))
    A' / C' = σ₀ * (1 + α) ∧
      A' * D' - B' * C' = κ₂ / κ₃ ∧
      (∀ x₂ : ℝ, 1 + Real.cos (2 * κ₂ * x₂) ≠ 0 →
        1 + α * Real.cos (2 * κ₂ * x₂) ≠ 0 →
        moebiusTransform A' B' C' D' (cubicTrigDensity ρ₀ κ₂ x₂) =
          cqTrigDensity σ₀ η κ₃ ((A' * D' - B' * C') * x₂)) ∧
      (∀ x₂ : ℝ,
        moebiusTransform A' B' C' D' (cubicBrightSolitonDensity ρ₀ κ₂ x₂) =
          cqFlatTopSolitonDensity σ₀ η κ₃ ((A' * D' - B' * C') * x₂)) := by
  dsimp only
  set α := Real.sqrt (1 - η)
  set r := Real.sqrt (κ₂ / κ₃)
  have h1η : 0 < 1 - η := by linarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1η
  have hα_sq : α ^ 2 = 1 - η := Real.sq_sqrt (le_of_lt h1η)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hκ₂ hκ₃)
  have hr_sq : r ^ 2 = κ₂ / κ₃ := Real.sq_sqrt (le_of_lt (div_pos hκ₂ hκ₃))
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h1α_pos : 0 < 1 + α := by linarith
  have h1α_ne : 1 + α ≠ 0 := ne_of_gt h1α_pos
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hσ_ne : σ₀ ≠ 0 := ne_of_gt hσ
  have hρ_ne : ρ₀ ≠ 0 := ne_of_gt hρ
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  set p := Real.sqrt (σ₀ * η / (ρ₀ * α))
  set q := Real.sqrt (η / (ρ₀ * σ₀ * α))
  set d := Real.sqrt (ρ₀ * α / (σ₀ * η))
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (div_pos (mul_pos hσ hη_pos) (mul_pos hρ hα_pos))
  have hq_pos : 0 < q :=
    Real.sqrt_pos.mpr (div_pos hη_pos (mul_pos (mul_pos hρ hσ) hα_pos))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (div_pos (mul_pos hρ hα_pos) (mul_pos hσ hη_pos))
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hp_sq : p ^ 2 = σ₀ * η / (ρ₀ * α) :=
    Real.sq_sqrt (le_of_lt (div_pos (mul_pos hσ hη_pos) (mul_pos hρ hα_pos)))
  have hq_sq : q ^ 2 = η / (ρ₀ * σ₀ * α) :=
    Real.sq_sqrt (le_of_lt (div_pos hη_pos (mul_pos (mul_pos hρ hσ) hα_pos)))
  have hd_sq : d ^ 2 = ρ₀ * α / (σ₀ * η) :=
    Real.sq_sqrt (le_of_lt (div_pos (mul_pos hρ hα_pos) (mul_pos hσ hη_pos)))
  have hpd : p * d = 1 := by
    have hpd_sq : (p * d) ^ 2 = 1 := by
      calc
        (p * d) ^ 2 = p ^ 2 * d ^ 2 := by ring
        _ = (σ₀ * η / (ρ₀ * α)) * (ρ₀ * α / (σ₀ * η)) := by rw [hp_sq, hd_sq]
        _ = 1 := by field_simp [hσ_ne, hη_ne, hρ_ne, hα_ne]
    nlinarith [mul_pos hp_pos hd_pos]
  have hpq : p = σ₀ * q := by
    have hpq_sq : p ^ 2 = (σ₀ * q) ^ 2 := by
      calc
        p ^ 2 = σ₀ * η / (ρ₀ * α) := hp_sq
        _ = σ₀ ^ 2 * (η / (ρ₀ * σ₀ * α)) := by field_simp [hσ_ne, hρ_ne, hα_ne]
        _ = (σ₀ * q) ^ 2 := by rw [← hq_sq]; ring
    nlinarith [hp_pos, mul_pos hσ hq_pos]
  have hAC : (r * p) / (r * (1 / (1 + α)) * q) = σ₀ * (1 + α) := by
    rw [hpq]
    field_simp [hr_ne, h1α_ne, hq_ne]
  have hdet : (r * p) * (r * d) - 0 * (r * (1 / (1 + α)) * q) = κ₂ / κ₃ := by
    calc
      (r * p) * (r * d) - 0 * (r * (1 / (1 + α)) * q)
        = r ^ 2 * (p * d) := by ring
      _ = κ₂ / κ₃ := by rw [hr_sq, hpd, mul_one]
  have hmap : ∀ w : ℝ, 1 + w ≠ 0 → 1 + α * w ≠ 0 →
      (r * p * (ρ₀ / (1 + w)) + 0) /
        (r * (1 / (1 + α)) * q * (ρ₀ / (1 + w)) + r * d) =
      σ₀ * η / (1 + α * w) := by
    intro w hw1 hw2
    have hden_ne : r * (1 / (1 + α)) * q * (ρ₀ / (1 + w)) + r * d ≠ 0 := by
      intro hzero
      have hscaled : q * ρ₀ + d * (1 + α) * (1 + w) = 0 := by
        have h1 := congrArg (fun t ↦ t * ((1 + α) * (1 + w) / r)) hzero
        calc
          q * ρ₀ + d * (1 + α) * (1 + w)
            = (r * (1 / (1 + α)) * q * (ρ₀ / (1 + w)) + r * d) *
                ((1 + α) * (1 + w) / r) := by
              field_simp [hr_ne, h1α_ne, hw1]
          _ = 0 * ((1 + α) * (1 + w) / r) := h1
          _ = 0 := zero_mul _
      have hmul := congrArg (fun t ↦ p * t) hscaled
      have h3 : p * q * ρ₀ + (1 + α) * (1 + w) = 0 := by
        have : p * (q * ρ₀ + d * (1 + α) * (1 + w)) =
            p * q * ρ₀ + (p * d) * (1 + α) * (1 + w) := by ring
        rw [this, hpd, one_mul, mul_zero] at hmul
        exact hmul
      have hpq_val : p * q * ρ₀ = η / α := by
        rw [hpq]
        calc
          σ₀ * q * q * ρ₀ = σ₀ * ρ₀ * q ^ 2 := by ring
          _ = σ₀ * ρ₀ * (η / (ρ₀ * σ₀ * α)) := by rw [hq_sq]
          _ = η / α := by field_simp [hσ_ne, hρ_ne, hα_ne]
      rw [hpq_val] at h3
      have h4 : η + α * (1 + α) * (1 + w) = 0 := by
        have := congrArg (fun t ↦ α * t) h3
        have h5 : α * (η / α + (1 + α) * (1 + w)) = η + α * (1 + α) * (1 + w) := by
          field_simp [hα_ne]
        rw [h5, mul_zero] at this
        exact this
      have h5 : (1 + α) * (1 + α * w) = 0 := by
        linear_combination h4 - hα_sq
      rcases mul_eq_zero.mp h5 with h1α0 | hw20
      · exact h1α_ne h1α0
      · exact hw2 hw20
    rw [div_eq_div_iff hden_ne hw2]
    suffices hcleared :
        r * p * ρ₀ * (1 + α) * (1 + α * w) =
        σ₀ * η * r * (q * ρ₀ + d * (1 + α) * (1 + w)) by
      have := congrArg (fun t ↦ t / ((1 + α) * (1 + w))) hcleared
      have hl :
          r * p * ρ₀ * (1 + α) * (1 + α * w) / ((1 + α) * (1 + w)) =
          (r * p * (ρ₀ / (1 + w)) + 0) * (1 + α * w) := by
        field_simp [h1α_ne, hw1]; ring
      have hr :
          σ₀ * η * r * (q * ρ₀ + d * (1 + α) * (1 + w)) / ((1 + α) * (1 + w)) =
          σ₀ * η * (r * (1 / (1 + α)) * q * (ρ₀ / (1 + w)) + r * d) := by
        field_simp [h1α_ne, hw1]
      rw [hl, hr] at this
      exact this
    have hmul_p :
        p * (r * p * ρ₀ * (1 + α) * (1 + α * w)) =
        p * (σ₀ * η * r * (q * ρ₀ + d * (1 + α) * (1 + w))) := by
      have hl : p * (r * p * ρ₀ * (1 + α) * (1 + α * w)) =
          r * ρ₀ * p ^ 2 * (1 + α) * (1 + α * w) := by ring
      have hr : p * (σ₀ * η * r * (q * ρ₀ + d * (1 + α) * (1 + w))) =
          σ₀ * η * r * (p * q * ρ₀ + (p * d) * (1 + α) * (1 + w)) := by ring
      rw [hl, hr, hp_sq, hpd, hpq]
      have hq2 : σ₀ * q * q * ρ₀ = η / α := by
        calc
          σ₀ * q * q * ρ₀ = σ₀ * ρ₀ * q ^ 2 := by ring
          _ = σ₀ * ρ₀ * (η / (ρ₀ * σ₀ * α)) := by rw [hq_sq]
          _ = η / α := by field_simp [hσ_ne, hρ_ne, hα_ne]
      rw [hq2]
      field_simp [hρ_ne, hα_ne]
      linear_combination -hα_sq
    exact mul_left_cancel₀ hp_ne hmul_p
  refine ⟨hAC, hdet, ?_, ?_⟩
  · intro x₂ hcos1 hcos2
    simp only [moebiusTransform_apply, cubicTrigDensity_apply, cqTrigDensity_apply]
    rw [hdet]
    have harg : 2 * κ₃ * ((κ₂ / κ₃) * x₂) = 2 * κ₂ * x₂ := by
      field_simp [ne_of_gt hκ₃]
    rw [harg]
    exact hmap (Real.cos (2 * κ₂ * x₂)) hcos1 hcos2
  · intro x₂
    simp only [moebiusTransform_apply, cubicBrightSolitonDensity_apply,
      cqFlatTopSolitonDensity_apply]
    rw [hdet]
    have harg : 2 * κ₃ * ((κ₂ / κ₃) * x₂) = 2 * κ₂ * x₂ := by
      field_simp [ne_of_gt hκ₃]
    rw [harg]
    have hch1 : 1 + Real.cosh (2 * κ₂ * x₂) ≠ 0 := by
      linarith [Real.one_le_cosh (2 * κ₂ * x₂)]
    have hch2 : 1 + α * Real.cosh (2 * κ₂ * x₂) ≠ 0 := by
      nlinarith [Real.cosh_pos (2 * κ₂ * x₂)]
    exact hmap (Real.cosh (2 * κ₂ * x₂)) hch1 hch2

/-! ### Imaginary coordinate duality $x = i \tilde{x}$ -/

/-- With $A = D = (1 + i)/\sqrt{2}$ and $B = C = 0$, the M\"obius density map acts as the
identity on densities while the spatial coordinate transforms by $x = i \tilde{x}$. -/
theorem imaginary_coord_moebius_params :
    let A : ℂ := (1 + Complex.I) / Real.sqrt 2
    let B : ℂ := 0
    let C : ℂ := 0
    let D : ℂ := (1 + Complex.I) / Real.sqrt 2
    (∀ z : ℂ, moebiusTransform A B C D z = z) ∧
      (∀ xTilde : ℂ, conformalCoord 0 A B C D xTilde = Complex.I * xTilde) := by
  dsimp only
  set A : ℂ := (1 + Complex.I) / Real.sqrt 2
  have hA_ne : A ≠ 0 := by
    dsimp only [A]
    apply div_ne_zero
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hA_sq : A * A = Complex.I := by
    dsimp only [A]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num)
    calc
      ((1 + Complex.I) / Real.sqrt 2) * ((1 + Complex.I) / Real.sqrt 2)
        = (1 + 2 * Complex.I + Complex.I ^ 2) / ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = (1 + 2 * Complex.I + (-1)) / 2 := by rw [Complex.I_sq, hsq]
      _ = Complex.I := by ring
  refine ⟨fun z ↦ ?_, fun xTilde ↦ ?_⟩
  · simp only [moebiusTransform_apply, zero_mul, add_zero, zero_add]
    exact mul_div_cancel_left₀ z hA_ne
  · simp only [conformalCoord_apply, zero_add, mul_zero, sub_zero]
    rw [hA_sq]

/-- Under $x = i \tilde{x}$, $\cos(2\kappa (i \tilde{x})) = \cosh(2\kappa \tilde{x})$,
converting trigonometric denominator profiles (Eq. (S37)) to hyperbolic ones (Eq. (S38)). -/
theorem imaginary_coord_cos_eq_cosh (κ xTilde : ℝ) :
    Complex.cos (2 * (κ : ℂ) * (Complex.I * (xTilde : ℂ))) =
      Complex.cosh (2 * (κ : ℂ) * (xTilde : ℂ)) := by
  have h : 2 * (κ : ℂ) * (Complex.I * (xTilde : ℂ)) =
      (2 * (κ : ℂ) * (xTilde : ℂ)) * Complex.I := by ring
  rw [h, Complex.cos_mul_I]

/-- Under $x = i \tilde{x}$, $\sin^2(\kappa (i \tilde{x})) = -\sinh^2(\kappa \tilde{x})$,
converting $\sin^2(\kappa x)$ in Eq. (S37) to $-\sinh^2(\kappa \tilde{x})$ in Eq. (S38). -/
theorem imaginary_coord_sin_sq_eq_neg_sinh_sq (κ xTilde : ℝ) :
    Complex.sin ((κ : ℂ) * (Complex.I * (xTilde : ℂ))) ^ 2 =
      -Complex.sinh ((κ : ℂ) * (xTilde : ℂ)) ^ 2 := by
  have h : (κ : ℂ) * (Complex.I * (xTilde : ℂ)) =
      ((κ : ℂ) * (xTilde : ℂ)) * Complex.I := by ring
  rw [h, Complex.sin_mul_I]
  calc
    (Complex.sinh ((κ : ℂ) * (xTilde : ℂ)) * Complex.I) ^ 2
      = Complex.sinh ((κ : ℂ) * (xTilde : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
    _ = Complex.sinh ((κ : ℂ) * (xTilde : ℂ)) ^ 2 * (-1) := by rw [Complex.I_sq]
    _ = -Complex.sinh ((κ : ℂ) * (xTilde : ℂ)) ^ 2 := by ring

end Papers.arxiv_2306_17720
