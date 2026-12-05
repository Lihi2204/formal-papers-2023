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
# Explicit Jacobi-Elliptic Oscillating Solutions and Conformal Duality

Formalization under standard Lean axioms of the explicit Jacobi-elliptic oscillating stationary
density profiles, their ordinary differential equations, and their M\"obius conformal duality from
the Supplemental Material of:
David B. Reinhardt, Dean Lee, Wolfgang P. Schleich, and Matthias Meister,
*"Conformal duality of the nonlinear Schr\"odinger equation: Theory and applications to
parameter estimation"*, `arXiv:2306.17720v1` (2023), Eqs. (S33)--(S36).

## Main declarations

- `Papers.arxiv_2306_17720.cubicOscillatingDensity` and `cubicOscillatingDensity_ode`:
  Jacobi-elliptic oscillating solution $\rho(x_2)$ of the cubic NLSE (Eq. (S33)).
- `Papers.arxiv_2306_17720.cqOscillatingDensity`, `cqOscillatingDensity_bounds`, and
  `cqOscillatingDensity_ode`: Jacobi-elliptic oscillating solution $\sigma(x_3)$ of the
  cubic-quintic NLSE bounded between $\sigma_2$ and $\sigma_3$ (Eq. (S34)).
- `Papers.arxiv_2306_17720.oscillating_coefficients_paper_counterexample` and
  `oscillating_moebius_correspondence_repaired`: Counterexample and sign-repaired M\"obius map
  connecting $\rho(x_2)$ and $\sigma(x_3)$ (Eqs. (S35)--(S36)).
-/

public section

namespace Papers.arxiv_2306_17720

/-! ### Jacobi-elliptic oscillating solutions (Eqs. (S33)--(S36)) -/

/-- Jacobi-elliptic oscillating density profile of the cubic NLSE (Eq. (S33)):
$\rho(x_2) = (\rho_2 - \rho_1)\,\mathrm{sn}^2(\kappa_2 x_2, k) + \rho_1$. -/
noncomputable def cubicOscillatingDensity (ρ₁ ρ₂ k κ₂ x₂ : ℝ) : ℝ :=
  (ρ₂ - ρ₁) * TauCeti.Real.jacobiSn k (κ₂ * x₂) ^ 2 + ρ₁

@[simp]
theorem cubicOscillatingDensity_apply (ρ₁ ρ₂ k κ₂ x₂ : ℝ) :
    cubicOscillatingDensity ρ₁ ρ₂ k κ₂ x₂ =
      (ρ₂ - ρ₁) * TauCeti.Real.jacobiSn k (κ₂ * x₂) ^ 2 + ρ₁ := by
  unfold cubicOscillatingDensity; rfl

private theorem hasDerivAt_jacobiSn_sq_mul {k : ℝ} (hk : k ^ 2 < 1) (κ x : ℝ) :
    HasDerivAt (fun t ↦ TauCeti.Real.jacobiSn k (κ * t) ^ 2)
      (2 * κ * TauCeti.Real.jacobiSn k (κ * x) *
        TauCeti.Real.jacobiCn k (κ * x) * TauCeti.Real.jacobiDn k (κ * x)) x := by
  have h1 : HasDerivAt (fun t ↦ κ * t) κ x := by
    simpa using (hasDerivAt_id x).const_mul κ
  have h2 : HasDerivAt (fun t ↦ TauCeti.Real.jacobiSn k (κ * t))
      (TauCeti.Real.jacobiCn k (κ * x) * TauCeti.Real.jacobiDn k (κ * x) * κ) x :=
    (TauCeti.Real.hasDerivAt_jacobiSn hk (κ * x)).comp x h1
  have hsq : HasDerivAt (fun t ↦ TauCeti.Real.jacobiSn k (κ * t) ^ 2)
      (TauCeti.Real.jacobiCn k (κ * x) * TauCeti.Real.jacobiDn k (κ * x) * κ *
        TauCeti.Real.jacobiSn k (κ * x) +
        TauCeti.Real.jacobiSn k (κ * x) *
          (TauCeti.Real.jacobiCn k (κ * x) * TauCeti.Real.jacobiDn k (κ * x) * κ)) x := by
    simpa only [sq] using h2.fun_mul h2
  convert hsq using 1
  ring

/-- Differential equation satisfied by the cubic Jacobi-elliptic oscillating solution (Eq. (S33)):
$(d\rho/dx_2)^2 = a_3^2 (\rho - \rho_1)(\rho - \rho_2)(\rho - \rho_3)$ when
$\rho_1 < \rho_2 < \rho_3$, $k^2 = (\rho_2 - \rho_1)/(\rho_3 - \rho_1)$, and
$\kappa_2 = a_3 \sqrt{\rho_3 - \rho_1} / 2$. -/
theorem cubicOscillatingDensity_ode {ρ₁ ρ₂ ρ₃ k κ₂ a₃ : ℝ}
    (h12 : ρ₁ < ρ₂) (h23 : ρ₂ < ρ₃)
    (hk : k ^ 2 = (ρ₂ - ρ₁) / (ρ₃ - ρ₁))
    (hκ : κ₂ = a₃ * Real.sqrt (ρ₃ - ρ₁) / 2) (x₂ : ℝ) :
    deriv (cubicOscillatingDensity ρ₁ ρ₂ k κ₂) x₂ ^ 2 =
      a₃ ^ 2 * (cubicOscillatingDensity ρ₁ ρ₂ k κ₂ x₂ - ρ₁) *
        (cubicOscillatingDensity ρ₁ ρ₂ k κ₂ x₂ - ρ₂) *
        (cubicOscillatingDensity ρ₁ ρ₂ k κ₂ x₂ - ρ₃) := by
  have h13 : 0 < ρ₃ - ρ₁ := by linarith
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one h13]
    linarith
  have hfn : cubicOscillatingDensity ρ₁ ρ₂ k κ₂ =
      fun t ↦ (ρ₂ - ρ₁) * TauCeti.Real.jacobiSn k (κ₂ * t) ^ 2 + ρ₁ := by
    ext t; exact cubicOscillatingDensity_apply ρ₁ ρ₂ k κ₂ t
  have hd : HasDerivAt (cubicOscillatingDensity ρ₁ ρ₂ k κ₂)
      ((ρ₂ - ρ₁) * (2 * κ₂ * TauCeti.Real.jacobiSn k (κ₂ * x₂) *
        TauCeti.Real.jacobiCn k (κ₂ * x₂) * TauCeti.Real.jacobiDn k (κ₂ * x₂))) x₂ := by
    rw [hfn]
    exact ((hasDerivAt_jacobiSn_sq_mul hk_lt κ₂ x₂).const_mul (ρ₂ - ρ₁)).add_const ρ₁
  rw [hd.deriv, cubicOscillatingDensity_apply]
  have hcn : TauCeti.Real.jacobiCn k (κ₂ * x₂) ^ 2 =
      1 - TauCeti.Real.jacobiSn k (κ₂ * x₂) ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (κ₂ * x₂)]
  have hdn : TauCeti.Real.jacobiDn k (κ₂ * x₂) ^ 2 =
      1 - k ^ 2 * TauCeti.Real.jacobiSn k (κ₂ * x₂) ^ 2 :=
    TauCeti.Real.jacobiDn_sq (le_of_lt hk_lt) (κ₂ * x₂)
  have hκ_sq : 4 * κ₂ ^ 2 = a₃ ^ 2 * (ρ₃ - ρ₁) := by
    rw [hκ]
    have hsq : Real.sqrt (ρ₃ - ρ₁) ^ 2 = ρ₃ - ρ₁ := Real.sq_sqrt (le_of_lt h13)
    calc
      4 * (a₃ * Real.sqrt (ρ₃ - ρ₁) / 2) ^ 2 = a₃ ^ 2 * Real.sqrt (ρ₃ - ρ₁) ^ 2 := by ring
      _ = a₃ ^ 2 * (ρ₃ - ρ₁) := by rw [hsq]
  have hk_mul : k ^ 2 * (ρ₃ - ρ₁) = ρ₂ - ρ₁ := by
    rw [hk, div_mul_cancel₀ _ (ne_of_gt h13)]
  set s := TauCeti.Real.jacobiSn k (κ₂ * x₂)
  calc
    ((ρ₂ - ρ₁) * (2 * κ₂ * s *
        TauCeti.Real.jacobiCn k (κ₂ * x₂) * TauCeti.Real.jacobiDn k (κ₂ * x₂))) ^ 2
      = (4 * κ₂ ^ 2) * (ρ₂ - ρ₁) ^ 2 * s ^ 2 *
          TauCeti.Real.jacobiCn k (κ₂ * x₂) ^ 2 * TauCeti.Real.jacobiDn k (κ₂ * x₂) ^ 2 := by ring
    _ = a₃ ^ 2 * (ρ₃ - ρ₁) * (ρ₂ - ρ₁) ^ 2 * s ^ 2 * (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2) := by
        rw [hκ_sq, hcn, hdn]
    _ = a₃ ^ 2 * (ρ₂ - ρ₁) ^ 2 * s ^ 2 * (1 - s ^ 2) *
          ((ρ₃ - ρ₁) - (k ^ 2 * (ρ₃ - ρ₁)) * s ^ 2) := by ring
    _ = a₃ ^ 2 * (ρ₂ - ρ₁) ^ 2 * s ^ 2 * (1 - s ^ 2) *
          ((ρ₃ - ρ₁) - (ρ₂ - ρ₁) * s ^ 2) := by rw [hk_mul]
    _ = a₃ ^ 2 * (((ρ₂ - ρ₁) * s ^ 2 + ρ₁) - ρ₁) *
          (((ρ₂ - ρ₁) * s ^ 2 + ρ₁) - ρ₂) *
          (((ρ₂ - ρ₁) * s ^ 2 + ρ₁) - ρ₃) := by ring

/-- Jacobi-elliptic oscillating density profile of the cubic-quintic NLSE (Eq. (S34)):
$\sigma(x_3) = \frac{\sigma_2 \eta - \sigma_1\,\mathrm{sn}^2(\kappa_3 x_3, k)}
{\eta - \mathrm{sn}^2(\kappa_3 x_3, k)}$ with
$\eta = (\sigma_3 - \sigma_1)/(\sigma_3 - \sigma_2)$. -/
noncomputable def cqOscillatingDensity (σ₁ σ₂ σ₃ k κ₃ x₃ : ℝ) : ℝ :=
  let η := (σ₃ - σ₁) / (σ₃ - σ₂)
  (σ₂ * η - σ₁ * TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2) /
    (η - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2)

@[simp]
theorem cqOscillatingDensity_apply (σ₁ σ₂ σ₃ k κ₃ x₃ : ℝ) :
    cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ x₃ =
      (σ₂ * ((σ₃ - σ₁) / (σ₃ - σ₂)) - σ₁ * TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2) /
        (((σ₃ - σ₁) / (σ₃ - σ₂)) - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2) := by
  unfold cqOscillatingDensity; rfl

private theorem jacobiSn_sq_le_one (k u : ℝ) :
    TauCeti.Real.jacobiSn k u ^ 2 ≤ 1 := by
  have h1 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k u
  have h2 : 0 ≤ TauCeti.Real.jacobiCn k u ^ 2 := sq_nonneg _
  linarith

private theorem cqOscillating_denom_pos {σ₁ σ₂ σ₃ : ℝ}
    (h12 : σ₁ < σ₂) (h23 : σ₂ < σ₃) (k u : ℝ) :
    0 < (σ₃ - σ₁) / (σ₃ - σ₂) - TauCeti.Real.jacobiSn k u ^ 2 := by
  have h32 : 0 < σ₃ - σ₂ := by linarith
  have hη : 1 < (σ₃ - σ₁) / (σ₃ - σ₂) := by
    rw [one_lt_div h32]
    linarith
  have hs : TauCeti.Real.jacobiSn k u ^ 2 ≤ 1 := jacobiSn_sq_le_one k u
  linarith

/-- Oscillation bounds for `cqOscillatingDensity` (Eq. (S34)): when $\sigma_1 < \sigma_2 < \sigma_3$
and $k^2 < 1$, $\sigma(x_3)$ oscillates within $[\sigma_2, \sigma_3]$. -/
theorem cqOscillatingDensity_bounds {σ₁ σ₂ σ₃ k κ₃ : ℝ}
    (h12 : σ₁ < σ₂) (h23 : σ₂ < σ₃) (_hk : k ^ 2 < 1) (x₃ : ℝ) :
    σ₂ ≤ cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ x₃ ∧
      cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ x₃ ≤ σ₃ := by
  have h32 : 0 < σ₃ - σ₂ := by linarith
  have h32_ne : σ₃ - σ₂ ≠ 0 := ne_of_gt h32
  have hden : 0 < (σ₃ - σ₁) / (σ₃ - σ₂) - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2 :=
    cqOscillating_denom_pos h12 h23 k (κ₃ * x₃)
  set η := (σ₃ - σ₁) / (σ₃ - σ₂)
  set s := TauCeti.Real.jacobiSn k (κ₃ * x₃)
  have hη_mul : η * (σ₃ - σ₂) = σ₃ - σ₁ := div_mul_cancel₀ _ h32_ne
  constructor
  · rw [cqOscillatingDensity_apply, le_div_iff₀ hden]
    have hs_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
    have hdiff : 0 ≤ (σ₂ - σ₁) * s ^ 2 := mul_nonneg (by linarith) hs_nonneg
    nlinarith
  · rw [cqOscillatingDensity_apply, div_le_iff₀ hden]
    have hs_le : s ^ 2 ≤ 1 := jacobiSn_sq_le_one k (κ₃ * x₃)
    have hdiff : 0 ≤ (σ₃ - σ₁) * (1 - s ^ 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- Differential equation satisfied by `cqOscillatingDensity` (Eq. (S34)): when
$\sigma_1 < \sigma_2 < \sigma_3 < \sigma_4$ and $k^2 = k'^2(\sigma_1, \sigma_2, \sigma_3, \sigma_4)
= \frac{(\sigma_3 - \sigma_2)(\sigma_4 - \sigma_1)}{(\sigma_4 - \sigma_2)(\sigma_3 - \sigma_1)}$
(the modulus $1/\Lambda$ induced by pulling $\infty$ to $\sigma_1$),
$(d\sigma/dx_3)^2 = \frac{4 \kappa_3^2}{(\sigma_3 - \sigma_1)(\sigma_4 - \sigma_2)}
(\sigma - \sigma_1)(\sigma - \sigma_2)(\sigma - \sigma_3)(\sigma - \sigma_4)$. -/
theorem cqOscillatingDensity_ode {σ₁ σ₂ σ₃ σ₄ k κ₃ : ℝ}
    (h12 : σ₁ < σ₂) (h23 : σ₂ < σ₃) (h34 : σ₃ < σ₄)
    (hk : k ^ 2 = complementaryModulusSq σ₁ σ₂ σ₃ σ₄) (x₃ : ℝ) :
    deriv (cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃) x₃ ^ 2 =
      (4 * κ₃ ^ 2 / ((σ₃ - σ₁) * (σ₄ - σ₂))) *
        (cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ x₃ - σ₁) *
        (cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ x₃ - σ₂) *
        (cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ x₃ - σ₃) *
        (cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ x₃ - σ₄) := by
  have h13 : 0 < σ₃ - σ₁ := by linarith
  have h14 : 0 < σ₄ - σ₁ := by linarith
  have h24 : 0 < σ₄ - σ₂ := by linarith
  have h32 : 0 < σ₃ - σ₂ := by linarith
  have h43 : 0 < σ₄ - σ₃ := by linarith
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, complementaryModulusSq_apply]
    have hsum : ((σ₃ - σ₂) / (σ₄ - σ₂)) * ((σ₄ - σ₁) / (σ₃ - σ₁)) +
        ((σ₄ - σ₃) / (σ₄ - σ₂)) * ((σ₂ - σ₁) / (σ₃ - σ₁)) = 1 := by
      field_simp [ne_of_gt h24, ne_of_gt h13]
      ring
    have hpos : 0 < ((σ₄ - σ₃) / (σ₄ - σ₂)) * ((σ₂ - σ₁) / (σ₃ - σ₁)) :=
      mul_pos (div_pos h43 h24) (div_pos (by linarith) h13)
    linarith
  set η := (σ₃ - σ₁) / (σ₃ - σ₂)
  have hden : 0 < η - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2 :=
    cqOscillating_denom_pos h12 h23 k (κ₃ * x₃)
  have hden_ne : η - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2 ≠ 0 := ne_of_gt hden
  have hnum_d : HasDerivAt
      (fun t ↦ σ₂ * η - σ₁ * TauCeti.Real.jacobiSn k (κ₃ * t) ^ 2)
      (-σ₁ * (2 * κ₃ * TauCeti.Real.jacobiSn k (κ₃ * x₃) *
        TauCeti.Real.jacobiCn k (κ₃ * x₃) * TauCeti.Real.jacobiDn k (κ₃ * x₃))) x₃ := by
    simpa using ((hasDerivAt_jacobiSn_sq_mul hk_lt κ₃ x₃).const_mul σ₁).const_sub (σ₂ * η)
  have hden_d : HasDerivAt
      (fun t ↦ η - TauCeti.Real.jacobiSn k (κ₃ * t) ^ 2)
      (-(2 * κ₃ * TauCeti.Real.jacobiSn k (κ₃ * x₃) *
        TauCeti.Real.jacobiCn k (κ₃ * x₃) * TauCeti.Real.jacobiDn k (κ₃ * x₃))) x₃ := by
    simpa using (hasDerivAt_jacobiSn_sq_mul hk_lt κ₃ x₃).const_sub η
  have hfn : cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ =
      fun t ↦ (σ₂ * η - σ₁ * TauCeti.Real.jacobiSn k (κ₃ * t) ^ 2) /
        (η - TauCeti.Real.jacobiSn k (κ₃ * t) ^ 2) := by
    ext t; exact cqOscillatingDensity_apply σ₁ σ₂ σ₃ k κ₃ t
  have hquot : HasDerivAt (cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃)
      ((-σ₁ * (2 * κ₃ * TauCeti.Real.jacobiSn k (κ₃ * x₃) *
          TauCeti.Real.jacobiCn k (κ₃ * x₃) * TauCeti.Real.jacobiDn k (κ₃ * x₃)) *
        (η - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2) -
        (σ₂ * η - σ₁ * TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2) *
        (-(2 * κ₃ * TauCeti.Real.jacobiSn k (κ₃ * x₃) *
          TauCeti.Real.jacobiCn k (κ₃ * x₃) * TauCeti.Real.jacobiDn k (κ₃ * x₃)))) /
        (η - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2) ^ 2) x₃ := by
    rw [hfn]
    exact hnum_d.div hden_d hden_ne
  rw [hquot.deriv, cqOscillatingDensity_apply]
  have hcn : TauCeti.Real.jacobiCn k (κ₃ * x₃) ^ 2 =
      1 - TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (κ₃ * x₃)]
  have hdn : TauCeti.Real.jacobiDn k (κ₃ * x₃) ^ 2 =
      1 - k ^ 2 * TauCeti.Real.jacobiSn k (κ₃ * x₃) ^ 2 :=
    TauCeti.Real.jacobiDn_sq (le_of_lt hk_lt) (κ₃ * x₃)
  set s := TauCeti.Real.jacobiSn k (κ₃ * x₃)
  rw [hk, complementaryModulusSq_apply] at hdn
  have hlhs :
      ((-σ₁ * (2 * κ₃ * s * TauCeti.Real.jacobiCn k (κ₃ * x₃) *
          TauCeti.Real.jacobiDn k (κ₃ * x₃)) * (η - s ^ 2) -
        (σ₂ * η - σ₁ * s ^ 2) *
        (-(2 * κ₃ * s * TauCeti.Real.jacobiCn k (κ₃ * x₃) *
          TauCeti.Real.jacobiDn k (κ₃ * x₃)))) / (η - s ^ 2) ^ 2) ^ 2 =
      4 * κ₃ ^ 2 * (σ₂ - σ₁) ^ 2 * η ^ 2 * s ^ 2 *
        (1 - s ^ 2) *
        (1 - ((σ₃ - σ₂) / (σ₄ - σ₂)) * ((σ₄ - σ₁) / (σ₃ - σ₁)) * s ^ 2) /
        (η - s ^ 2) ^ 4 := by
    have hpow : ((η - s ^ 2) ^ 2) ^ 2 = (η - s ^ 2) ^ 4 := by ring
    rw [div_pow, hpow]
    congr 1
    calc
      (-σ₁ * (2 * κ₃ * s * TauCeti.Real.jacobiCn k (κ₃ * x₃) *
          TauCeti.Real.jacobiDn k (κ₃ * x₃)) * (η - s ^ 2) -
        (σ₂ * η - σ₁ * s ^ 2) *
        (-(2 * κ₃ * s * TauCeti.Real.jacobiCn k (κ₃ * x₃) *
          TauCeti.Real.jacobiDn k (κ₃ * x₃)))) ^ 2
        = 4 * κ₃ ^ 2 * (σ₂ - σ₁) ^ 2 * η ^ 2 * s ^ 2 *
            TauCeti.Real.jacobiCn k (κ₃ * x₃) ^ 2 *
            TauCeti.Real.jacobiDn k (κ₃ * x₃) ^ 2 := by ring
      _ = 4 * κ₃ ^ 2 * (σ₂ - σ₁) ^ 2 * η ^ 2 * s ^ 2 *
            (1 - s ^ 2) *
            (1 - ((σ₃ - σ₂) / (σ₄ - σ₂)) * ((σ₄ - σ₁) / (σ₃ - σ₁)) * s ^ 2) := by
          rw [hcn, hdn]
  change ((-σ₁ * (2 * κ₃ * s * TauCeti.Real.jacobiCn k (κ₃ * x₃) *
          TauCeti.Real.jacobiDn k (κ₃ * x₃)) * (η - s ^ 2) -
        (σ₂ * η - σ₁ * s ^ 2) *
        (-(2 * κ₃ * s * TauCeti.Real.jacobiCn k (κ₃ * x₃) *
          TauCeti.Real.jacobiDn k (κ₃ * x₃)))) / (η - s ^ 2) ^ 2) ^ 2 =
      (4 * κ₃ ^ 2 / ((σ₃ - σ₁) * (σ₄ - σ₂))) *
        ((σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₁) *
        ((σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₂) *
        ((σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₃) *
        ((σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₄)
  have hf1 : (σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₁ =
      (σ₂ - σ₁) * η / (η - s ^ 2) := by
    rw [div_sub' hden_ne]; congr 1; ring
  have hf2 : (σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₂ =
      (σ₂ - σ₁) * s ^ 2 / (η - s ^ 2) := by
    rw [div_sub' hden_ne]; congr 1; ring
  have hf3 : (σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₃ =
      -(σ₃ - σ₁) * (1 - s ^ 2) / (η - s ^ 2) := by
    rw [div_sub' hden_ne]; congr 1; dsimp only [η]; field_simp [ne_of_gt h32]; ring
  have hf4 : (σ₂ * η - σ₁ * s ^ 2) / (η - s ^ 2) - σ₄ =
      -(σ₄ - σ₂) * η *
        (1 - ((σ₃ - σ₂) / (σ₄ - σ₂)) * ((σ₄ - σ₁) / (σ₃ - σ₁)) * s ^ 2) / (η - s ^ 2) := by
    rw [div_sub' hden_ne]
    congr 1
    dsimp only [η]
    field_simp [ne_of_gt h32, ne_of_gt h13, ne_of_gt h24]
    ring
  rw [hlhs, hf1, hf2, hf3, hf4]
  field_simp [hden_ne, ne_of_gt h13, ne_of_gt h24]

/-- Counterexample showing that the signs in Eqs. (S35)--(S36) of the paper produce
$\frac{A \rho + B}{C \rho + D} =
\frac{-\sigma_2 \eta + \sigma_1 \mathrm{sn}^2}{\eta + \mathrm{sn}^2}$
rather than $\sigma(x_3)$, and give $AD - BC = 0$ when $\sigma_1 = -1, \sigma_2 = 1$. -/
theorem oscillating_coefficients_paper_counterexample :
    let σ₁ : ℝ := -1
    let σ₂ : ℝ := 1
    let σ₃ : ℝ := 2
    let ρ₁ : ℝ := 0
    let ρ₂ : ℝ := 1
    let k : ℝ := 0
    let κ₂ : ℝ := 1
    let κ₃ : ℝ := 1
    let x₂ : ℝ := 0
    let η : ℝ := (σ₃ - σ₁) / (σ₃ - σ₂)
    let A : ℝ := σ₁ / (ρ₂ - ρ₁)
    let B : ℝ := -σ₂ * η - σ₁ * ρ₁ / (ρ₂ - ρ₁)
    let C : ℝ := 1 / (ρ₂ - ρ₁)
    let D : ℝ := η - ρ₁ / (ρ₂ - ρ₁)
    moebiusTransform A B C D (cubicOscillatingDensity ρ₁ ρ₂ k κ₂ x₂) ≠
      cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ ((A * D - B * C) * x₂) := by
  dsimp only
  simp only [moebiusTransform_apply, cubicOscillatingDensity_apply, cqOscillatingDensity_apply,
    mul_zero, TauCeti.Real.jacobiSn_zero]
  norm_num

/-- Sign-repaired M\"obius transformation connecting the cubic oscillating solution $\rho(x_2)$
(Eq. (S33)) to the cubic-quintic oscillating solution $\sigma(x_3)$ (Eq. (S34)) with
$A/C = \sigma_1$, $AD - BC = \frac{(\sigma_2 - \sigma_1)\eta}{\rho_2 - \rho_1} \neq 0$, and
$\kappa_2 = \kappa_3 (AD - BC)$ (repaired Eqs. (S35)--(S36)). -/
theorem oscillating_moebius_correspondence_repaired {σ₁ σ₂ σ₃ ρ₁ ρ₂ k κ₂ κ₃ : ℝ}
    (hρ : ρ₁ ≠ ρ₂) (hσ₂₃ : σ₂ ≠ σ₃) (hσ₁₂ : σ₁ ≠ σ₂)
    (hη : (σ₃ - σ₁) / (σ₃ - σ₂) < 0 ∨ 1 < (σ₃ - σ₁) / (σ₃ - σ₂))
    (hk : k ^ 2 < 1)
    (hκ : κ₂ = κ₃ *
      ((-σ₁ / (ρ₂ - ρ₁)) * ((σ₃ - σ₁) / (σ₃ - σ₂) + ρ₁ / (ρ₂ - ρ₁)) -
        (σ₂ * ((σ₃ - σ₁) / (σ₃ - σ₂)) + σ₁ * ρ₁ / (ρ₂ - ρ₁)) * (-1 / (ρ₂ - ρ₁)))) :
    let η := (σ₃ - σ₁) / (σ₃ - σ₂)
    let A := -σ₁ / (ρ₂ - ρ₁)
    let B := σ₂ * η + σ₁ * ρ₁ / (ρ₂ - ρ₁)
    let C := -1 / (ρ₂ - ρ₁)
    let D := η + ρ₁ / (ρ₂ - ρ₁)
    A / C = σ₁ ∧
      A * D - B * C = (σ₂ - σ₁) * η / (ρ₂ - ρ₁) ∧
      A * D - B * C ≠ 0 ∧
      ∀ x₂ : ℝ, moebiusTransform A B C D (cubicOscillatingDensity ρ₁ ρ₂ k κ₂ x₂) =
        cqOscillatingDensity σ₁ σ₂ σ₃ k κ₃ ((A * D - B * C) * x₂) := by
  have _ := hk
  have hρ_sub : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have hσ₂₃_sub : σ₃ - σ₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ₂₃)
  have hσ₁₂_sub : σ₂ - σ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ₁₂)
  dsimp only
  set η := (σ₃ - σ₁) / (σ₃ - σ₂)
  set A := -σ₁ / (ρ₂ - ρ₁)
  set B := σ₂ * η + σ₁ * ρ₁ / (ρ₂ - ρ₁)
  set C := -1 / (ρ₂ - ρ₁)
  set D := η + ρ₁ / (ρ₂ - ρ₁)
  have hη_ne : η ≠ 0 := by
    rcases hη with h | h <;> linarith
  have hAC : A / C = σ₁ := by
    dsimp only [A, C]
    field_simp [hρ_sub]
  have hdet : A * D - B * C = (σ₂ - σ₁) * η / (ρ₂ - ρ₁) := by
    dsimp only [A, B, C, D]
    field_simp [hρ_sub]
    ring
  have hdet_ne : A * D - B * C ≠ 0 := by
    rw [hdet]
    exact div_ne_zero (mul_ne_zero hσ₁₂_sub hη_ne) hρ_sub
  refine ⟨hAC, hdet, hdet_ne, fun x₂ ↦ ?_⟩
  simp only [moebiusTransform_apply, cubicOscillatingDensity_apply, cqOscillatingDensity_apply]
  have harg : κ₂ * x₂ = κ₃ * ((A * D - B * C) * x₂) := by
    rw [hκ]
    ring
  rw [harg]
  set s := TauCeti.Real.jacobiSn k (κ₃ * ((A * D - B * C) * x₂))
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hs1 : s ^ 2 ≤ 1 := jacobiSn_sq_le_one k (κ₃ * ((A * D - B * C) * x₂))
  have hden_r : η - s ^ 2 ≠ 0 := by
    rcases hη with h | h <;> linarith
  have hden_l : C * ((ρ₂ - ρ₁) * s ^ 2 + ρ₁) + D ≠ 0 := by
    have heq : C * ((ρ₂ - ρ₁) * s ^ 2 + ρ₁) + D = η - s ^ 2 := by
      dsimp only [C, D]
      field_simp [hρ_sub]
      ring
    rw [heq]
    exact hden_r
  rw [div_eq_div_iff hden_l hden_r]
  dsimp only [A, B, C, D, η]
  field_simp [hρ_sub, hσ₂₃_sub]
  ring

end Papers.arxiv_2306_17720
