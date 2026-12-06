module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. F. Barna, L. Matyas, "Analytic solutions
   for irregular diffusion equations with concentration dependent diffusion coefficients",
   arXiv:2310.01466 (v1), https://arxiv.org/abs/2310.01466v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01466.SelfSimilarReduction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Similar Solutions for Power-Law Diffusion (`β = 1`, `n = -1`)

Formalizes Subsection 2.3.2 of Barna and Mátyás (`arXiv:2310.01466v1`), analyzing the
exponential-linear self-similar profile for `β = 1, n = -1` (Eq. (21), Eqs. (22)–(26),
Eq. (27)):

- `betaOnePaperShape`, `hasDerivAt_betaOnePaperShape`, `isSelfSimilarPowerLawODE_betaOnePaperShape`:
  the similarity profile
  $f(\eta) = c_1^2 / (-\rho c_p (1 + c_1 \eta) + c_1^2 c_2 e^{c_1 \eta})$ (Eq. (21)), its
  derivative (Eq. (22)), and ODE satisfaction.
- `betaOnePaperCriticalPoint`, `deriv_betaOnePaperShape_criticalPoint`,
  `betaOnePaperCriticalPoint_pos`, `betaOnePaperCriticalPoint_neg`: critical point
  $\eta_* = \frac{1}{c_1} \ln \frac{\rho c_p}{c_1^2 c_2}$ (Eq. (24)) and sign criteria
  (Eqs. (25)–(26)), plus exact values for Figure 1 (lines 428–436).
- `betaOneSol`, `isPowerLawDiffusionSol_betaOneSol`, `isPowerLawDiffusionSol_betaOneSol_fig2`:
  the spacetime solution $C(x,t) = \frac{1}{t} f(x/t)$ and global positivity / PDE verification
  on the Figure 2 parameter set `(ρ, cp, c₁, c₂) = (1, 0.1, 15, 0.7)` (lines 467–475).
- `betaOnePaperCxt`, `betaOnePaperCxt_pos_at_one`, `not_isPowerLawDiffusionSol_betaOnePaperCxt`,
  `betaOneRepairedShape`, `betaOneRepairedSol`: counterexample to the literal printed Eq. (27)
  when `ρ ≠ 1` and the parameter-reflected family `c₁ ↦ -c₁`.

## Source correspondence

* `non-linear-diffusion-5h.tex`, Subsection 2.3.2 (lines 411–476).

## Formalization Notes

* In Eq. (27) (line 462), the denominator prints `-c_p \rho (1 + c_1 \rho (x/t)` with
  a spurious extra factor of `ρ` multiplying `c_1 (x/t)` (and a missing closing parenthesis); for
  `ρ ≠ 1` this fails `IsPowerLawDiffusionSol` (`not_isPowerLawDiffusionSol_betaOnePaperCxt`),
  whereas `betaOneSol` solves the PDE (`isPowerLawDiffusionSol_betaOneSol`).
* Eqs. (25)–(26) (lines 455–456) implicitly assume `0 < c₁`, `0 < c₂`, and `0 < ρ * cp`;
  Figure 1's green curve `(1, 1, -2, 5)` satisfies `ρ * cp < c₁ ^ 2 * c₂` yet has `η_* > 0`
  because `c₁ < 0` (`not_betaOnePaperCriticalPoint_neg_of_c1_neg`).
-/

public section

open Filter Real
open scoped Topology

namespace Papers.arxiv_2310_01466

/-- Shape function $f(\eta)$ for `β = 1, n = -1` (Eq. (21), line 416):
$f(\eta) = \frac{c_1^2}{-\rho c_p (1 + c_1 \eta) + c_1^2 c_2 e^{c_1 \eta}}$. -/
noncomputable def betaOnePaperShape (ρ cp c₁ c₂ η : ℝ) : ℝ :=
  c₁ ^ 2 / (-ρ * cp * (1 + c₁ * η) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η))

/-- Derivative of `betaOnePaperShape` away from denominator zeros (Eq. (22), line 441). -/
theorem hasDerivAt_betaOnePaperShape {ρ cp c₁ c₂ η : ℝ}
    (hden : -ρ * cp * (1 + c₁ * η) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η) ≠ 0) :
    HasDerivAt (betaOnePaperShape ρ cp c₁ c₂)
      (c₁ ^ 2 * (ρ * cp * c₁ - c₁ ^ 3 * c₂ * Real.exp (c₁ * η)) /
        (-ρ * cp * (1 + c₁ * η) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η)) ^ 2) η := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ -ρ * cp * (1 + c₁ * ξ)) (-ρ * cp * c₁) η := by
    simpa using (((hasDerivAt_id η).const_mul c₁).const_add 1).const_mul (-ρ * cp)
  have hexp : HasDerivAt (fun ξ : ℝ ↦ c₁ ^ 2 * c₂ * Real.exp (c₁ * ξ))
      (c₁ ^ 3 * c₂ * Real.exp (c₁ * η)) η :=
    (((hasDerivAt_id η).const_mul c₁).exp.const_mul (c₁ ^ 2 * c₂)).congr_deriv
      (by simp only [id_eq]; ring)
  refine ((hlin.fun_add hexp).fun_inv hden |>.const_mul (c₁ ^ 2)).congr_deriv ?_
  field_simp [hden]; ring

/-- Extremal similarity coordinate $\eta_* = \frac{1}{c_1} \ln \frac{\rho c_p}{c_1^2 c_2}$
(Eq. (24), line 451). -/
noncomputable def betaOnePaperCriticalPoint (ρ cp c₁ c₂ : ℝ) : ℝ :=
  (1 / c₁) * Real.log (ρ * cp / (c₁ ^ 2 * c₂))

/-- Vanishing of the first derivative at `betaOnePaperCriticalPoint` away from the singular
touching locus where the denominator vanishes (Eqs. (23)–(24), lines 447–451; cf. lines 420–423). -/
theorem deriv_betaOnePaperShape_criticalPoint {ρ cp c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hpos : 0 < ρ * cp / (c₁ ^ 2 * c₂))
    (hden : -ρ * cp * (1 + c₁ * betaOnePaperCriticalPoint ρ cp c₁ c₂) +
      c₁ ^ 2 * c₂ * Real.exp (c₁ * betaOnePaperCriticalPoint ρ cp c₁ c₂) ≠ 0) :
    deriv (betaOnePaperShape ρ cp c₁ c₂) (betaOnePaperCriticalPoint ρ cp c₁ c₂) = 0 := by
  have hexp : Real.exp (c₁ * betaOnePaperCriticalPoint ρ cp c₁ c₂) = ρ * cp / (c₁ ^ 2 * c₂) := by
    rw [show c₁ * betaOnePaperCriticalPoint ρ cp c₁ c₂ = Real.log (ρ * cp / (c₁ ^ 2 * c₂)) by
      dsimp [betaOnePaperCriticalPoint]; field_simp [hc₁], Real.exp_log hpos]
  rw [(hasDerivAt_betaOnePaperShape hden).deriv, hexp]
  rw [show c₁ ^ 2 * (ρ * cp * c₁ - c₁ ^ 3 * c₂ * (ρ * cp / (c₁ ^ 2 * c₂))) = 0 by
    field_simp [hc₁, hc₂]; ring, zero_div]

/-- Positive extremum criterion $\rho c_p > c_1^2 c_2 \implies \eta_* > 0$ for `c₁ > 0, c₂ > 0`
(Eq. (25), line 455). -/
theorem betaOnePaperCriticalPoint_pos {ρ cp c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hgt : c₁ ^ 2 * c₂ < ρ * cp) :
    0 < betaOnePaperCriticalPoint ρ cp c₁ c₂ :=
  mul_pos (one_div_pos.mpr hc₁)
    (Real.log_pos ((one_lt_div (mul_pos (sq_pos_of_pos hc₁) hc₂)).mpr hgt))

/-- Negative extremum criterion $\rho c_p < c_1^2 c_2 \implies \eta_* < 0$ for `c₁ > 0, c₂ > 0,
\rho c_p > 0` (Eq. (26), line 456). -/
theorem betaOnePaperCriticalPoint_neg {ρ cp c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρcp : 0 < ρ * cp) (hlt : ρ * cp < c₁ ^ 2 * c₂) :
    betaOnePaperCriticalPoint ρ cp c₁ c₂ < 0 := by
  have hden : 0 < c₁ ^ 2 * c₂ := mul_pos (sq_pos_of_pos hc₁) hc₂
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hc₁)
    (Real.log_neg (div_pos hρcp hden) ((div_lt_one hden).mpr hlt))

/-- Necessity of `0 < c₁` in Eq. (26): on Figure 1's green parameter set `(1, 1, -2, 5)`,
`ρ * cp < c₁ ^ 2 * c₂` holds yet `0 < betaOnePaperCriticalPoint 1 1 (-2) 5`. -/
theorem not_betaOnePaperCriticalPoint_neg_of_c1_neg :
    (1 : ℝ) * 1 < (-2 : ℝ) ^ 2 * 5 ∧ 0 < betaOnePaperCriticalPoint 1 1 (-2) 5 := by
  refine ⟨by norm_num, ?_⟩
  dsimp [betaOnePaperCriticalPoint]
  rw [show (1 : ℝ) * 1 / ((-2 : ℝ) ^ 2 * 5) = (20 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog : 0 < Real.log 20 := Real.log_pos (by norm_num)
  nlinarith

/-- Figure 1 red curve `(ρ * cp, c₁, c₂) = (1, 1, 2)`: critical point
$\eta_* = -\ln 2$. -/
theorem betaOnePaperCriticalPoint_fig1_red :
    betaOnePaperCriticalPoint 1 1 1 2 = -Real.log 2 := by
  simp only [betaOnePaperCriticalPoint, one_mul, mul_one, one_pow, one_div, inv_one, Real.log_inv]

/-- Figure 1 red curve peak value $f(\eta_*) = 1 / \ln 2$. -/
theorem betaOnePaperShape_fig1_red_critical :
    betaOnePaperShape 1 1 1 2 (betaOnePaperCriticalPoint 1 1 1 2) = 1 / Real.log 2 := by
  rw [betaOnePaperCriticalPoint_fig1_red]; dsimp [betaOnePaperShape]
  rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num)]; ring

/-- Figure 1 green curve `(ρ * cp, c₁, c₂) = (1, -2, 5)`: critical point
$\eta_* = \frac{1}{2} \ln 20$. -/
theorem betaOnePaperCriticalPoint_fig1_green :
    betaOnePaperCriticalPoint 1 1 (-2) 5 = (1 / 2) * Real.log 20 := by
  dsimp [betaOnePaperCriticalPoint]
  rw [show (1 : ℝ) * 1 / ((-2 : ℝ) ^ 2 * 5) = (20 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring

/-- Figure 1 green curve peak value $f(\eta_*) = 4 / \ln 20$. -/
theorem betaOnePaperShape_fig1_green_critical :
    betaOnePaperShape 1 1 (-2) 5 (betaOnePaperCriticalPoint 1 1 (-2) 5) = 4 / Real.log 20 := by
  rw [betaOnePaperCriticalPoint_fig1_green]; dsimp [betaOnePaperShape]
  rw [show (-2 : ℝ) * ((1 / 2) * Real.log 20) = -Real.log 20 by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]; ring

/-- `betaOnePaperShape ρ cp c₁ c₂` solves `IsSelfSimilarPowerLawODE ρ cp 1 (-1)`
wherever its denominator is nonzero. -/
theorem isSelfSimilarPowerLawODE_betaOnePaperShape {ρ cp c₁ c₂ η : ℝ}
    (hden : -ρ * cp * (1 + c₁ * η) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η) ≠ 0) :
    IsSelfSimilarPowerLawODE ρ cp 1 (-1) (betaOnePaperShape ρ cp c₁ c₂) η := by
  set D : ℝ → ℝ := fun ξ ↦ -ρ * cp * (1 + c₁ * ξ) + c₁ ^ 2 * c₂ * Real.exp (c₁ * ξ)
  set D' : ℝ → ℝ := fun ξ ↦ -ρ * cp * c₁ + c₁ ^ 3 * c₂ * Real.exp (c₁ * ξ)
  have hcont : Continuous D := by dsimp [D]; fun_prop
  have hD'_eq : ∀ ξ : ℝ, D ξ ≠ 0 →
      deriv (betaOnePaperShape ρ cp c₁ c₂) ξ = -c₁ ^ 2 * D' ξ / (D ξ) ^ 2 := fun ξ hξ ↦ by
    rw [(hasDerivAt_betaOnePaperShape hξ).deriv]; dsimp [D, D']; ring
  have hD'_deriv : HasDerivAt D' (c₁ ^ 4 * c₂ * Real.exp (c₁ * η)) η :=
    ((((hasDerivAt_id η).const_mul c₁).exp.const_mul (c₁ ^ 3 * c₂)).const_add
      (-ρ * cp * c₁)).congr_deriv (by simp only [id_eq]; ring)
  have hD_deriv : HasDerivAt D (D' η) η := by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ -ρ * cp * (1 + c₁ * ξ)) (-ρ * cp * c₁) η := by
      simpa using (((hasDerivAt_id η).const_mul c₁).const_add 1).const_mul (-ρ * cp)
    have hexp : HasDerivAt (fun ξ : ℝ ↦ c₁ ^ 2 * c₂ * Real.exp (c₁ * ξ))
        (c₁ ^ 3 * c₂ * Real.exp (c₁ * η)) η :=
      (((hasDerivAt_id η).const_mul c₁).exp.const_mul (c₁ ^ 2 * c₂)).congr_deriv
        (by simp only [id_eq]; ring)
    exact hlin.fun_add hexp
  have hev : deriv (betaOnePaperShape ρ cp c₁ c₂) =ᶠ[𝓝 η] fun ξ ↦ -c₁ ^ 2 * D' ξ / (D ξ) ^ 2 := by
    filter_upwards [hcont.continuousAt.eventually_ne hden] with ξ hξ; exact hD'_eq ξ hξ
  have hquot2 : HasDerivAt (fun ξ ↦ -c₁ ^ 2 * D' ξ / (D ξ) ^ 2)
      ((-c₁ ^ 2 * (c₁ ^ 4 * c₂ * Real.exp (c₁ * η)) * (D η) ^ 2 -
        (-c₁ ^ 2 * D' η) * (2 * D η * D' η)) / ((D η) ^ 2) ^ 2) η :=
    ((hD'_deriv.const_mul (-c₁ ^ 2)).fun_div (hD_deriv.fun_pow 2)
      (pow_ne_zero 2 hden)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  rw [isSelfSimilarPowerLawODE_iff, hD'_eq η hden, (hquot2.congr_of_eventuallyEq hev).deriv]
  by_cases hc₁ : c₁ = 0
  · simp [betaOnePaperShape, D, D', hc₁]
  · dsimp [betaOnePaperShape, D, D']
    rw [show (-1 : ℝ) - 1 = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_neg_one, Real.rpow_intCast, zpow_neg, zpow_ofNat]
    field_simp [hc₁, hden]; ring

/-- True self-similar spacetime solution $C(x,t) = \frac{1}{t} f(x/t)$ built from
`betaOnePaperShape` (correcting the extra `ρ` factor printed in Eq. (27)). -/
noncomputable def betaOneSol (ρ cp c₁ c₂ x t : ℝ) : ℝ :=
  (1 / t) * betaOnePaperShape ρ cp c₁ c₂ (x / t)

/-- `betaOneSol` solves the power-law diffusion PDE with `n = -1` for `t > 0` wherever `c₁ ≠ 0`
and the similarity denominator is positive. -/
theorem isPowerLawDiffusionSol_betaOneSol {ρ cp c₁ c₂ x t : ℝ}
    (ht : 0 < t) (hc₁ : c₁ ≠ 0)
    (hden : 0 < -ρ * cp * (1 + c₁ * (x / t)) + c₁ ^ 2 * c₂ * Real.exp (c₁ * (x / t))) :
    IsPowerLawDiffusionSol ρ cp 1 (-1) (betaOneSol ρ cp c₁ c₂) x t := by
  have heq : betaOneSol ρ cp c₁ c₂ = selfSimilarAnsatz 1 1 (betaOnePaperShape ρ cp c₁ c₂) := by
    ext ξ τ; rw [betaOneSol, selfSimilarAnsatz_apply, Real.rpow_neg_one, one_div, div_eq_mul_inv]
  set η₀ := x * t ^ (-(1 : ℝ))
  have hden₀ : 0 < -ρ * cp * (1 + c₁ * η₀) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η₀) := by
    rwa [show η₀ = x / t by dsimp [η₀]; rw [Real.rpow_neg_one, div_eq_mul_inv]]
  have hcont : Continuous
      (fun η : ℝ ↦ -ρ * cp * (1 + c₁ * η) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η)) := by fun_prop
  have hf_pos : 0 < betaOnePaperShape ρ cp c₁ c₂ η₀ := div_pos (sq_pos_of_ne_zero hc₁) hden₀
  have hf_nhds : ∀ᶠ η in 𝓝 η₀, DifferentiableAt ℝ (betaOnePaperShape ρ cp c₁ c₂) η := by
    filter_upwards [hcont.continuousAt.eventually_ne hden₀.ne'] with η hη
    exact (hasDerivAt_betaOnePaperShape hη).differentiableAt
  have hf'_at : DifferentiableAt ℝ (deriv (betaOnePaperShape ρ cp c₁ c₂)) η₀ := by
    have hev : deriv (betaOnePaperShape ρ cp c₁ c₂) =ᶠ[𝓝 η₀]
        fun η ↦ c₁ ^ 2 * (ρ * cp * c₁ - c₁ ^ 3 * c₂ * Real.exp (c₁ * η)) /
          (-ρ * cp * (1 + c₁ * η) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η)) ^ 2 := by
      filter_upwards [hcont.continuousAt.eventually_ne hden₀.ne'] with η hη
      exact (hasDerivAt_betaOnePaperShape hη).deriv
    have hnum : DifferentiableAt ℝ
        (fun η : ℝ ↦ c₁ ^ 2 * (ρ * cp * c₁ - c₁ ^ 3 * c₂ * Real.exp (c₁ * η))) η₀ := by fun_prop
    have hden_sq : DifferentiableAt ℝ
        (fun η : ℝ ↦ (-ρ * cp * (1 + c₁ * η) + c₁ ^ 2 * c₂ * Real.exp (c₁ * η)) ^ 2) η₀ := by
      fun_prop
    exact (hnum.div hden_sq (pow_ne_zero 2 hden₀.ne')).congr_of_eventuallyEq hev
  rw [heq, isPowerLawDiffusionSol_selfSimilarAnsatz_iff ht (by norm_num) (by norm_num)
    hf_pos hf_nhds hf'_at]
  exact isSelfSimilarPowerLawODE_betaOnePaperShape hden₀.ne'

/-- Global strict positivity and PDE satisfaction for `betaOneSol` on the Figure 2 parameter set
`(ρ, cp, c₁, c₂) = (1, 0.1, 15, 0.7)` (lines 467–475) for all `x : ℝ` and `t > 0`. -/
theorem isPowerLawDiffusionSol_betaOneSol_fig2 {x t : ℝ} (ht : 0 < t) :
    0 < betaOneSol 1 0.1 15 0.7 x t ∧
      IsPowerLawDiffusionSol 1 0.1 1 (-1) (betaOneSol 1 0.1 15 0.7) x t := by
  set η := x / t
  have hexp_ge : 1 + 15 * η ≤ Real.exp (15 * η) := by
    linarith [Real.add_one_le_exp (15 * η)]
  have hexp_pos : 0 < Real.exp (15 * η) := Real.exp_pos _
  have hnum : (15 : ℝ) ^ 2 * 0.7 = 157.5 := by norm_num
  have hden : 0 < -1 * 0.1 * (1 + 15 * η) + 15 ^ 2 * 0.7 * Real.exp (15 * η) := by
    linarith
  refine ⟨mul_pos (one_div_pos.mpr ht) (div_pos (by norm_num) hden),
    isPowerLawDiffusionSol_betaOneSol ht (by norm_num) hden⟩

/-- Literal formula printed in Eq. (27) (line 462), containing a spurious extra
factor of `ρ` multiplying `c_1 (x/t)` in the denominator. -/
noncomputable def betaOnePaperCxt (ρ cp c₁ c₂ x t : ℝ) : ℝ :=
  (1 / t) * (c₁ ^ 2 / (-cp * ρ * (1 + c₁ * ρ * (x / t)) + c₁ ^ 2 * c₂ * Real.exp (c₁ * x / t)))

/-- Positivity of the literal Eq. (27) formula at the counterexample point
`(ρ, cp, c₁, c₂, x, t) = (2, 1, 1, 5, 1, 1)`. -/
theorem betaOnePaperCxt_pos_at_one :
    0 < betaOnePaperCxt 2 1 1 5 1 1 := by
  dsimp [betaOnePaperCxt]
  have hden : 0 < -(1 : ℝ) * 2 * (1 + 1 * 2 * (1 / 1)) + 1 ^ 2 * 5 * Real.exp (1 * 1 / 1) := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  exact mul_pos (by norm_num) (div_pos (by norm_num) hden)

/-- Exact counterexample showing that the literal Eq. (27) fails the power-law
diffusion PDE when `ρ ≠ 1` (at `(ρ, cp, c₁, c₂, x, t) = (2, 1, 1, 5, 1, 1)`, where
`betaOnePaperCxt 2 1 1 5 1 1 = 1 / (5 * exp 1 - 6) > 0`). -/
theorem not_isPowerLawDiffusionSol_betaOnePaperCxt :
    ¬ IsPowerLawDiffusionSol 2 1 1 (-1) (betaOnePaperCxt 2 1 1 5) 1 1 := by
  let D : ℝ → ℝ → ℝ := fun x t ↦ -2 * t - 4 * x + 5 * t * Real.exp (x / t)
  have hC_eq : ∀ x t : ℝ, t ≠ 0 → betaOnePaperCxt 2 1 1 5 x t = (D x t)⁻¹ := fun x t ht ↦ by
    dsimp [betaOnePaperCxt, D]
    rw [show 1 * x / t = x / t by ring]; field_simp [ht]; ring
  have hC_space : (fun ξ ↦ betaOnePaperCxt 2 1 1 5 ξ 1) = fun ξ ↦ (D ξ 1)⁻¹ :=
    funext fun ξ ↦ hC_eq ξ 1 one_ne_zero
  have hC_time : betaOnePaperCxt 2 1 1 5 1 =ᶠ[𝓝 1] fun τ ↦ (D 1 τ)⁻¹ := by
    filter_upwards [eventually_ne_nhds one_ne_zero] with τ hτ; exact hC_eq 1 τ hτ
  have hD11 : D 1 1 = 5 * Real.exp 1 - 6 := by dsimp [D]; rw [div_one]; ring
  have hD11_pos : 0 < D 1 1 := by linarith [hD11, Real.exp_one_gt_d9]
  have hD_space : ∀ x : ℝ, HasDerivAt (fun ξ ↦ D ξ 1) (-4 + 5 * Real.exp x) x := fun x ↦ by
    have hexp : HasDerivAt (fun ξ : ℝ ↦ 5 * 1 * Real.exp (ξ / 1)) (5 * Real.exp x) x := by
      simpa [div_one] using (Real.hasDerivAt_exp x).const_mul (5 : ℝ)
    have hlin : HasDerivAt (fun ξ : ℝ ↦ -2 * 1 - 4 * ξ) (-4) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).const_sub (-2 * 1 : ℝ)
    exact (hlin.fun_add hexp).congr_deriv (by ring)
  have hD_time : HasDerivAt (fun τ ↦ D 1 τ) (-2) 1 := by
    have hinv : HasDerivAt (fun τ : ℝ ↦ 1 / τ) (-1) 1 := by
      simpa [one_div] using (hasDerivAt_id (1 : ℝ)).fun_inv one_ne_zero
    have hexp : HasDerivAt (fun τ : ℝ ↦ 5 * τ * Real.exp (1 / τ))
        (5 * Real.exp 1 + 5 * 1 * (Real.exp 1 * (-1))) 1 := by
      simpa [div_one] using ((hasDerivAt_id (1 : ℝ)).const_mul (5 : ℝ)).fun_mul hinv.exp
    have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * τ - 4 * 1) (-2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ)).sub_const (4 * 1 : ℝ)
    exact (hlin.fun_add hexp).congr_deriv (by ring)
  have hCt : HasDerivAt (fun τ ↦ betaOnePaperCxt 2 1 1 5 1 τ) (2 / (D 1 1) ^ 2) 1 :=
    ((hD_time.fun_inv hD11_pos.ne').congr_of_eventuallyEq hC_time).congr_deriv (by ring)
  have hcontD : Continuous (fun ξ : ℝ ↦ D ξ 1) := by dsimp [D]; fun_prop
  have hCx_eq : deriv (fun ξ ↦ betaOnePaperCxt 2 1 1 5 ξ 1) =ᶠ[𝓝 1]
      fun ξ ↦ -(-4 + 5 * Real.exp ξ) / (D ξ 1) ^ 2 := by
    filter_upwards [hcontD.continuousAt.eventually_ne hD11_pos.ne'] with ξ hξ
    rw [hC_space, ((hD_space ξ).fun_inv hξ).deriv]
  have hD'_space : HasDerivAt (fun ξ : ℝ ↦ -4 + 5 * Real.exp ξ) (5 * Real.exp 1) 1 := by
    simpa using ((Real.hasDerivAt_exp (1 : ℝ)).const_mul (5 : ℝ)).const_add (-4 : ℝ)
  have hCxx : HasDerivAt (deriv (fun ξ ↦ betaOnePaperCxt 2 1 1 5 ξ 1))
      ((-5 * Real.exp 1 * (D 1 1) ^ 2 -
        (-(-4 + 5 * Real.exp 1)) * (2 * D 1 1 * (-4 + 5 * Real.exp 1))) / ((D 1 1) ^ 2) ^ 2) 1 :=
    ((hD'_space.fun_neg.fun_div ((hD_space 1).fun_pow 2)
      (pow_ne_zero 2 hD11_pos.ne')).congr_of_eventuallyEq hCx_eq).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  rw [isPowerLawDiffusionSol_iff_expanded
    (by rw [hC_eq 1 1 one_ne_zero]; exact inv_pos.mpr hD11_pos)
    (by filter_upwards [hcontD.continuousAt.eventually_ne hD11_pos.ne'] with ξ hξ
        rw [hC_space]; exact ((hD_space ξ).fun_inv hξ).differentiableAt)
    hCxx.differentiableAt]
  rw [hCt.deriv, hCxx.deriv, hCx_eq.self_of_nhds, hC_eq 1 1 one_ne_zero]
  dsimp only
  rw [show (-1 : ℝ) - 1 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_neg_one, Real.rpow_intCast,
    zpow_neg, zpow_ofNat, inv_inv, inv_pow, inv_inv, hD11]
  have hden_ne : (5 * Real.exp 1 - 6 : ℝ) ≠ 0 := by linarith [Real.exp_one_gt_d9]
  intro hsol
  field_simp [hden_ne] at hsol
  linarith [Real.exp_one_gt_d9]

/-- Reflected-parameter shape function `betaOnePaperShape ρ cp (-c₁) c₂ η` for `β = 1, n = -1`. -/
noncomputable def betaOneRepairedShape (ρ cp c₁ c₂ η : ℝ) : ℝ :=
  c₁ ^ 2 / (ρ * cp * (c₁ * η - 1) + c₁ ^ 2 * c₂ * Real.exp (-c₁ * η))

/-- `betaOneRepairedShape` equals `betaOnePaperShape` under `c₁ ↦ -c₁`. -/
theorem betaOneRepairedShape_eq_paperShape_neg (ρ cp c₁ c₂ η : ℝ) :
    betaOneRepairedShape ρ cp c₁ c₂ η = betaOnePaperShape ρ cp (-c₁) c₂ η := by
  dsimp [betaOneRepairedShape, betaOnePaperShape]
  rw [show (-c₁) * η = -(c₁ * η) by ring, neg_eq_neg_one_mul (c₁ * η)]
  ring_nf

/-- `betaOneRepairedShape ρ cp c₁ c₂` solves `IsSelfSimilarPowerLawODE ρ cp 1 (-1)` wherever its
denominator is nonzero. -/
theorem isSelfSimilarPowerLawODE_betaOneRepairedShape {ρ cp c₁ c₂ η : ℝ}
    (hden : ρ * cp * (c₁ * η - 1) + c₁ ^ 2 * c₂ * Real.exp (-c₁ * η) ≠ 0) :
    IsSelfSimilarPowerLawODE ρ cp 1 (-1) (betaOneRepairedShape ρ cp c₁ c₂) η := by
  rw [funext (betaOneRepairedShape_eq_paperShape_neg ρ cp c₁ c₂)]
  apply isSelfSimilarPowerLawODE_betaOnePaperShape
  rw [show (-c₁) * η = -c₁ * η by ring]
  convert hden using 1; ring

/-- Spacetime solution $C(x,t) = \frac{1}{t} f_{\mathrm{rep}}(x/t)$ built from
`betaOneRepairedShape`. -/
noncomputable def betaOneRepairedSol (ρ cp c₁ c₂ x t : ℝ) : ℝ :=
  (1 / t) * betaOneRepairedShape ρ cp c₁ c₂ (x / t)

/-- `betaOneRepairedSol` solves the power-law diffusion PDE with `n = -1` for `t > 0`, `c₁ ≠ 0`,
and positive similarity denominator. -/
theorem isPowerLawDiffusionSol_betaOneRepairedSol {ρ cp c₁ c₂ x t : ℝ}
    (ht : 0 < t) (hc₁ : c₁ ≠ 0)
    (hden : 0 < ρ * cp * (c₁ * (x / t) - 1) + c₁ ^ 2 * c₂ * Real.exp (-c₁ * x / t)) :
    IsPowerLawDiffusionSol ρ cp 1 (-1) (betaOneRepairedSol ρ cp c₁ c₂) x t := by
  have heq : betaOneRepairedSol ρ cp c₁ c₂ = betaOneSol ρ cp (-c₁) c₂ := by
    ext ξ τ; dsimp [betaOneRepairedSol, betaOneSol]; rw [betaOneRepairedShape_eq_paperShape_neg]
  rw [heq]
  apply isPowerLawDiffusionSol_betaOneSol ht (neg_ne_zero.mpr hc₁)
  rw [show (-c₁) * (x / t) = -c₁ * x / t by ring]
  convert hden using 1; ring

end Papers.arxiv_2310_01466
