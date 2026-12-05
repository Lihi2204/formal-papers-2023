module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini, "Secrecy Outage Probability
Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users", arXiv:2308.08811 (v1),
https://arxiv.org/abs/2308.08811v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08811/README.md. -/

public import Papers.arxiv_2308_08811.ExactOutage

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic High-SNR Secrecy Outage Probability Analysis for Downlink Untrusted NOMA

Formalization of Section IV.B of Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini,
*Secrecy Outage Probability Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users*,
`arXiv:2308.08811v1`:

- **Closed-form asymptotic SOP expressions (\eqref{so1_asy}--\eqref{so2_C_asy})**:
  `Papers.arxiv_2308_08811.asympSop₁`, `Papers.arxiv_2308_08811.asympSop₁_def`,
  `Papers.arxiv_2308_08811.asympSop₂`, `Papers.arxiv_2308_08811.asympSop₂_def`,
  `Papers.arxiv_2308_08811.asympSop₁C`, `Papers.arxiv_2308_08811.asympSop₁C_def`,
  `Papers.arxiv_2308_08811.asympSop₂C`, and `Papers.arxiv_2308_08811.asympSop₂C_def`.
- **Proportional-numerator integral derivations**:
  `Papers.arxiv_2308_08811.asympSop₁_eq_integral`,
  `Papers.arxiv_2308_08811.asympSop₂_eq_integral`,
  `Papers.arxiv_2308_08811.asympSop₁C_eq_integral`, and
  `Papers.arxiv_2308_08811.asympSop₂C_eq_integral`.
- **High-SNR asymptotic convergence and diversity scaling (`ρt → atTop`)**:
  `Papers.arxiv_2308_08811.asympCoeff₁`, `Papers.arxiv_2308_08811.asympCoeff₁_pos`,
  `Papers.arxiv_2308_08811.tendsto_mul_asympSop₁_atTop`,
  `Papers.arxiv_2308_08811.tendsto_mul_exactSop₁_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₁_sub_asympSop₁_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₁_div_asympSop₁_atTop`,
  `Papers.arxiv_2308_08811.asympCoeff₂`, `Papers.arxiv_2308_08811.asympCoeff₂_pos`,
  `Papers.arxiv_2308_08811.tendsto_mul_asympSop₂_atTop`,
  `Papers.arxiv_2308_08811.tendsto_mul_exactSop₂_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₂_sub_asympSop₂_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₂_div_asympSop₂_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₁C_sub_asympSop₁C_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₁C_div_asympSop₁C_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₂C_sub_asympSop₂C_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₂C_div_asympSop₂C_atTop`,
  `Papers.arxiv_2308_08811.tendsto_exactSop₁_at_alpha1b_atTop`, and
  `Papers.arxiv_2308_08811.tendsto_exactSop₂_at_alpha2a_atTop`.

## Source correspondence

- `R1.tex`: Section IV.B (`\eqref{so1_asy}`, `\eqref{so2_asy}`,
  `\eqref{so1_C_asy}`, `\eqref{so2_C_asy}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology

namespace Papers.arxiv_2308_08811

/-! ### Asymptotic Closed-Form SOP Expressions (\eqref{so1_asy}--\eqref{so2_C_asy}) -/

/-- Asymptotic numerator coefficient in \eqref{so1_asy}:
$((\Pi_1 - 1)(1 - \alpha) + \alpha \Pi_1) \rho_t$. -/
def asympSop₁Numerator (α ρt rth₁ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₁ - 1) * (1 - α) * ρt + α * ρt * (2 : ℝ) ^ rth₁

@[simp]
theorem asympSop₁Numerator_def (α ρt rth₁ : ℝ) :
    asympSop₁Numerator α ρt rth₁ =
      ((2 : ℝ) ^ rth₁ - 1) * (1 - α) * ρt + α * ρt * (2 : ℝ) ^ rth₁ :=
  rfl

/-- Asymptotic denominator factor in \eqref{so1_asy}:
$(\alpha(1 - \alpha) - (\Pi_1 - 1)(1 - \alpha)^2 \beta -
\Pi_1 \beta \alpha (1 - \alpha)) \rho_t^2$. -/
def asympSop₁Denominator (α β ρt rth₁ : ℝ) : ℝ :=
  α * ρt ^ 2 * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β * ρt ^ 2 -
    (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2

@[simp]
theorem asympSop₁Denominator_def (α β ρt rth₁ : ℝ) :
    asympSop₁Denominator α β ρt rth₁ =
      α * ρt ^ 2 * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β * ρt ^ 2 -
        (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 :=
  rfl

/-- High-SNR closed-form asymptotic approximation $\widehat{s}_1$ of near-user SOP under decoding
order $\mathbf{D}_2$ in \eqref{so1_asy}. -/
def asympSop₁ (α β ρt lam₁ lam₂ rth₁ : ℝ) : ℝ :=
  if alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ then
    1 - (1 - Real.exp (-thresholdT₁ α β ρt rth₁ / lam₂)) *
      Real.exp (-(asympSop₁Numerator α ρt rth₁) / (asympSop₁Denominator α β ρt rth₁ * lam₁))
  else if alpha1b β rth₁ ≤ α then
    1 - Real.exp (-(asympSop₁Numerator α ρt rth₁) / (asympSop₁Denominator α β ρt rth₁ * lam₁))
  else 1

theorem asympSop₁_def (α β ρt lam₁ lam₂ rth₁ : ℝ) :
    asympSop₁ α β ρt lam₁ lam₂ rth₁ =
      if alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ then
        1 - (1 - Real.exp (-thresholdT₁ α β ρt rth₁ / lam₂)) *
          Real.exp (-(asympSop₁Numerator α ρt rth₁) / (asympSop₁Denominator α β ρt rth₁ * lam₁))
      else if alpha1b β rth₁ ≤ α then
        1 - Real.exp (-(asympSop₁Numerator α ρt rth₁) / (asympSop₁Denominator α β ρt rth₁ * lam₁))
      else 1 :=
  rfl

/-- Asymptotic numerator coefficient in \eqref{so2_asy}:
$((\Pi_2 - 1)\alpha + (1 - \alpha)\Pi_2) \rho_t$. -/
def asympSop₂Numerator (α ρt rth₂ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₂ - 1) * α * ρt + (1 - α) * ρt * (2 : ℝ) ^ rth₂

@[simp]
theorem asympSop₂Numerator_def (α ρt rth₂ : ℝ) :
    asympSop₂Numerator α ρt rth₂ =
      ((2 : ℝ) ^ rth₂ - 1) * α * ρt + (1 - α) * ρt * (2 : ℝ) ^ rth₂ :=
  rfl

/-- Asymptotic denominator factor in \eqref{so2_asy}:
$((1 - \alpha)\alpha - (\Pi_2 - 1)\alpha^2 \beta - (1 - \alpha)\Pi_2 \alpha \beta) \rho_t^2$. -/
def asympSop₂Denominator (α β ρt rth₂ : ℝ) : ℝ :=
  (1 - α) * ρt ^ 2 * α - ((2 : ℝ) ^ rth₂ - 1) * α ^ 2 * ρt ^ 2 * β -
    (1 - α) * (2 : ℝ) ^ rth₂ * ρt ^ 2 * α * β

@[simp]
theorem asympSop₂Denominator_def (α β ρt rth₂ : ℝ) :
    asympSop₂Denominator α β ρt rth₂ =
      (1 - α) * ρt ^ 2 * α - ((2 : ℝ) ^ rth₂ - 1) * α ^ 2 * ρt ^ 2 * β -
        (1 - α) * (2 : ℝ) ^ rth₂ * ρt ^ 2 * α * β :=
  rfl

/-- High-SNR closed-form asymptotic approximation $\widehat{s}_2$ of far-user SOP under decoding
order $\mathbf{D}_2$ in \eqref{so2_asy}. -/
def asympSop₂ (α β ρt lam₁ lam₂ rth₂ : ℝ) : ℝ :=
  if alpha2a β rth₂ < α ∧ α < alpha2b β rth₂ then
    1 - (1 - Real.exp (-thresholdT₂ α β ρt rth₂ / lam₁)) *
      Real.exp (-(asympSop₂Numerator α ρt rth₂) / (asympSop₂Denominator α β ρt rth₂ * lam₂))
  else if α ≤ alpha2a β rth₂ then
    1 - Real.exp (-(asympSop₂Numerator α ρt rth₂) / (asympSop₂Denominator α β ρt rth₂ * lam₂))
  else 1

theorem asympSop₂_def (α β ρt lam₁ lam₂ rth₂ : ℝ) :
    asympSop₂ α β ρt lam₁ lam₂ rth₂ =
      if alpha2a β rth₂ < α ∧ α < alpha2b β rth₂ then
        1 - (1 - Real.exp (-thresholdT₂ α β ρt rth₂ / lam₁)) *
          Real.exp (-(asympSop₂Numerator α ρt rth₂) / (asympSop₂Denominator α β ρt rth₂ * lam₂))
      else if α ≤ alpha2a β rth₂ then
        1 - Real.exp (-(asympSop₂Numerator α ρt rth₂) / (asympSop₂Denominator α β ρt rth₂ * lam₂))
      else 1 :=
  rfl

/-- Asymptotic numerator coefficient in \eqref{so1_C_asy}:
$((\Pi_1 - 1)\beta(1 - \alpha) + \alpha \Pi_1) \rho_t$. -/
def asympSop₁CNumerator (α β ρt rth₁ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) * ρt + α * ρt * (2 : ℝ) ^ rth₁

@[simp]
theorem asympSop₁CNumerator_def (α β ρt rth₁ : ℝ) :
    asympSop₁CNumerator α β ρt rth₁ =
      ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) * ρt + α * ρt * (2 : ℝ) ^ rth₁ :=
  rfl

/-- Asymptotic denominator factor in \eqref{so1_C_asy}:
$(\beta\alpha(1 - \alpha) - (\Pi_1 - 1)(1 - \alpha)^2\beta^2 -
\Pi_1\beta\alpha(1 - \alpha))\rho_t^2$. -/
def asympSop₁CDenominator (α β ρt rth₁ : ℝ) : ℝ :=
  β * α * ρt ^ 2 * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β ^ 2 * ρt ^ 2 -
    (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2

@[simp]
theorem asympSop₁CDenominator_def (α β ρt rth₁ : ℝ) :
    asympSop₁CDenominator α β ρt rth₁ =
      β * α * ρt ^ 2 * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β ^ 2 * ρt ^ 2 -
        (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 :=
  rfl

/-- High-SNR closed-form asymptotic approximation $\widehat{s}_{1[C]}$ of near-user SOP under
conventional decoding order $\mathbf{D}_1$ in \eqref{so1_C_asy}. -/
def asympSop₁C (α β ρt lam₁ lam₂ rth₁ : ℝ) : ℝ :=
  if alpha1C β rth₁ < α then
    1 - (1 - Real.exp (-thresholdT₁C α β ρt rth₁ / lam₂)) *
      Real.exp (-(asympSop₁CNumerator α β ρt rth₁) /
        (asympSop₁CDenominator α β ρt rth₁ * lam₁))
  else 1

theorem asympSop₁C_def (α β ρt lam₁ lam₂ rth₁ : ℝ) :
    asympSop₁C α β ρt lam₁ lam₂ rth₁ =
      if alpha1C β rth₁ < α then
        1 - (1 - Real.exp (-thresholdT₁C α β ρt rth₁ / lam₂)) *
          Real.exp (-(asympSop₁CNumerator α β ρt rth₁) /
            (asympSop₁CDenominator α β ρt rth₁ * lam₁))
      else 1 :=
  rfl

/-- Asymptotic numerator coefficient in \eqref{so2_C_asy}:
$((\Pi_2 - 1)\alpha + (1 - \alpha)\Pi_2) \rho_t$. -/
def asympSop₂CNumerator (α ρt rth₂ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₂ - 1) * α * ρt + (1 - α) * ρt * (2 : ℝ) ^ rth₂

@[simp]
theorem asympSop₂CNumerator_def (α ρt rth₂ : ℝ) :
    asympSop₂CNumerator α ρt rth₂ =
      ((2 : ℝ) ^ rth₂ - 1) * α * ρt + (1 - α) * ρt * (2 : ℝ) ^ rth₂ :=
  rfl

/-- Asymptotic denominator factor in \eqref{so2_C_asy}:
$(\alpha(1 - \alpha) - (\Pi_2 - 1)\alpha^2 - \Pi_2 \alpha (1 - \alpha)) \rho_t^2$. -/
def asympSop₂CDenominator (α ρt rth₂ : ℝ) : ℝ :=
  α * ρt ^ 2 * (1 - α) - ((2 : ℝ) ^ rth₂ - 1) * α ^ 2 * ρt ^ 2 -
    (2 : ℝ) ^ rth₂ * α * (1 - α) * ρt ^ 2

@[simp]
theorem asympSop₂CDenominator_def (α ρt rth₂ : ℝ) :
    asympSop₂CDenominator α ρt rth₂ =
      α * ρt ^ 2 * (1 - α) - ((2 : ℝ) ^ rth₂ - 1) * α ^ 2 * ρt ^ 2 -
        (2 : ℝ) ^ rth₂ * α * (1 - α) * ρt ^ 2 :=
  rfl

/-- High-SNR closed-form asymptotic approximation $\widehat{s}_{2[C]}$ of far-user SOP under
conventional decoding order $\mathbf{D}_1$ in \eqref{so2_C_asy}. -/
def asympSop₂C (α ρt lam₁ lam₂ rth₂ : ℝ) : ℝ :=
  if α < alpha2C rth₂ then
    1 - (1 - Real.exp (-thresholdT₂C α ρt rth₂ / lam₁)) *
      Real.exp (-(asympSop₂CNumerator α ρt rth₂) / (asympSop₂CDenominator α ρt rth₂ * lam₂))
  else 1

theorem asympSop₂C_def (α ρt lam₁ lam₂ rth₂ : ℝ) :
    asympSop₂C α ρt lam₁ lam₂ rth₂ =
      if α < alpha2C rth₂ then
        1 - (1 - Real.exp (-thresholdT₂C α ρt rth₂ / lam₁)) *
          Real.exp (-(asympSop₂CNumerator α ρt rth₂) / (asympSop₂CDenominator α ρt rth₂ * lam₂))
      else 1 :=
  rfl

/-! ### Proportional-Numerator Integral Derivations of \eqref{so1_asy}--\eqref{so2_C_asy} -/

private lemma prop_ioc_eq {lam₁ lam₂ p c T : ℝ} (hlam₂ : 0 < lam₂) :
    1 - (1 / lam₂) * ∫ y in (0 : ℝ)..T, Real.exp (-(p * y) / (c * y * lam₁) - y / lam₂) =
      1 - (1 - Real.exp (-T / lam₂)) * Real.exp (-p / (c * lam₁)) := by
  have h := measureReal_mul_lt_proportional_Ioc lam₁⁻¹ lam₂⁻¹ p c T (inv_pos.2 hlam₂).ne'
  have h_int : (∫ y in (0 : ℝ)..T, Real.exp (-(lam₁⁻¹ * ((p * y) / (c * y))) - lam₂⁻¹ * y)) =
      ∫ y in (0 : ℝ)..T, Real.exp (-(p * y) / (c * y * lam₁) - y / lam₂) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1
    ring
  have h1 : -T / lam₂ = -(lam₂⁻¹ * T) := by ring
  have h2 : -p / (c * lam₁) = -(lam₁⁻¹ * (p / c)) := by ring
  rw [one_div, h1, h2, ← h_int, h]

private lemma prop_ioi_eq {lam₁ lam₂ p c : ℝ} (hlam₂ : 0 < lam₂) :
    1 - (1 / lam₂) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(p * y) / (c * y * lam₁) - y / lam₂) =
      1 - Real.exp (-p / (c * lam₁)) := by
  have h := measureReal_mul_lt_proportional_Ioi lam₁⁻¹ lam₂⁻¹ p c (inv_pos.2 hlam₂)
  have h_int : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(lam₁⁻¹ * ((p * y) / (c * y))) - lam₂⁻¹ * y)) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(p * y) / (c * y * lam₁) - y / lam₂) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    congr 1
    ring
  have h2 : -p / (c * lam₁) = -(lam₁⁻¹ * (p / c)) := by ring
  rw [one_div, h2, ← h_int, h]

/-- Integral derivation of $\widehat{s}_1$ in \eqref{so1_asy} obtained by approximating
$(1 - \alpha)y_1\rho_t + 1 \approx (1 - \alpha)y_1\rho_t$ in \eqref{so1}. -/
theorem asympSop₁_eq_integral {α β ρt lam₁ lam₂ rth₁ : ℝ} (hlam₂ : 0 < lam₂) :
    asympSop₁ α β ρt lam₁ lam₂ rth₁ =
      if alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ then
        1 - (1 / lam₂) * ∫ y₁ in (0 : ℝ)..(thresholdT₁ α β ρt rth₁),
          Real.exp (-(asympSop₁Numerator α ρt rth₁ * y₁) /
            (asympSop₁Denominator α β ρt rth₁ * y₁ * lam₁) - y₁ / lam₂)
      else if alpha1b β rth₁ ≤ α then
        1 - (1 / lam₂) * ∫ y₁ in Set.Ioi (0 : ℝ),
          Real.exp (-(asympSop₁Numerator α ρt rth₁ * y₁) /
            (asympSop₁Denominator α β ρt rth₁ * y₁ * lam₁) - y₁ / lam₂)
      else 1 := by
  rw [asympSop₁_def]
  split_ifs
  · exact (prop_ioc_eq hlam₂).symm
  · exact (prop_ioi_eq hlam₂).symm
  · rfl

/-- Integral derivation of $\widehat{s}_2$ in \eqref{so2_asy} obtained by approximating
$\alpha y_2\rho_t + 1 \approx \alpha y_2\rho_t$ in \eqref{so2}. -/
theorem asympSop₂_eq_integral {α β ρt lam₁ lam₂ rth₂ : ℝ} (hlam₁ : 0 < lam₁) :
    asympSop₂ α β ρt lam₁ lam₂ rth₂ =
      if alpha2a β rth₂ < α ∧ α < alpha2b β rth₂ then
        1 - (1 / lam₁) * ∫ y₂ in (0 : ℝ)..(thresholdT₂ α β ρt rth₂),
          Real.exp (-(asympSop₂Numerator α ρt rth₂ * y₂) /
            (asympSop₂Denominator α β ρt rth₂ * y₂ * lam₂) - y₂ / lam₁)
      else if α ≤ alpha2a β rth₂ then
        1 - (1 / lam₁) * ∫ y₂ in Set.Ioi (0 : ℝ),
          Real.exp (-(asympSop₂Numerator α ρt rth₂ * y₂) /
            (asympSop₂Denominator α β ρt rth₂ * y₂ * lam₂) - y₂ / lam₁)
      else 1 := by
  rw [asympSop₂_def]
  split_ifs
  · exact (prop_ioc_eq hlam₁).symm
  · exact (prop_ioi_eq hlam₁).symm
  · rfl

/-- Integral derivation of $\widehat{s}_{1[C]}$ in \eqref{so1_C_asy}. -/
theorem asympSop₁C_eq_integral {α β ρt lam₁ lam₂ rth₁ : ℝ} (hlam₂ : 0 < lam₂) :
    asympSop₁C α β ρt lam₁ lam₂ rth₁ =
      if alpha1C β rth₁ < α then
        1 - (1 / lam₂) * ∫ y₁ in (0 : ℝ)..(thresholdT₁C α β ρt rth₁),
          Real.exp (-(asympSop₁CNumerator α β ρt rth₁ * y₁) /
            (asympSop₁CDenominator α β ρt rth₁ * y₁ * lam₁) - y₁ / lam₂)
      else 1 := by
  rw [asympSop₁C_def]
  split_ifs
  · exact (prop_ioc_eq hlam₂).symm
  · rfl

/-- Integral derivation of $\widehat{s}_{2[C]}$ in \eqref{so2_C_asy}. -/
theorem asympSop₂C_eq_integral {α ρt lam₁ lam₂ rth₂ : ℝ} (hlam₁ : 0 < lam₁) :
    asympSop₂C α ρt lam₁ lam₂ rth₂ =
      if α < alpha2C rth₂ then
        1 - (1 / lam₁) * ∫ y₂ in (0 : ℝ)..(thresholdT₂C α ρt rth₂),
          Real.exp (-(asympSop₂CNumerator α ρt rth₂ * y₂) /
            (asympSop₂CDenominator α ρt rth₂ * y₂ * lam₂) - y₂ / lam₁)
      else 1 := by
  rw [asympSop₂C_def]
  split_ifs
  · exact (prop_ioc_eq hlam₁).symm
  · rfl

/-! ### High-SNR Scaling Coefficients and User-Symmetry Identities -/

/-- High-SNR diversity scaling coefficient for near user $U_1$ when $\alpha > \alpha_{1b}$:
$\lim_{\rho_t \to \infty} \rho_t s_1(\rho_t) =
\lim_{\rho_t \to \infty} \rho_t \widehat{s}_1(\rho_t)$. -/
def asympCoeff₁ (α β lam₁ rth₁ : ℝ) : ℝ :=
  (((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁) /
    ((α * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β -
      (2 : ℝ) ^ rth₁ * β * α * (1 - α)) * lam₁)

@[simp]
theorem asympCoeff₁_def (α β lam₁ rth₁ : ℝ) :
    asympCoeff₁ α β lam₁ rth₁ =
      (((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁) /
        ((α * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β -
          (2 : ℝ) ^ rth₁ * β * α * (1 - α)) * lam₁) :=
  rfl

/-- High-SNR diversity scaling coefficient for far user $U_2$ when $\alpha < \alpha_{2a}$:
$\lim_{\rho_t \to \infty} \rho_t s_2(\rho_t) =
\lim_{\rho_t \to \infty} \rho_t \widehat{s}_2(\rho_t)$. -/
def asympCoeff₂ (α β lam₂ rth₂ : ℝ) : ℝ :=
  (((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * (2 : ℝ) ^ rth₂) /
    (((1 - α) * α - ((2 : ℝ) ^ rth₂ - 1) * α ^ 2 * β -
      (1 - α) * (2 : ℝ) ^ rth₂ * α * β) * lam₂)

@[simp]
theorem asympCoeff₂_def (α β lam₂ rth₂ : ℝ) :
    asympCoeff₂ α β lam₂ rth₂ =
      (((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * (2 : ℝ) ^ rth₂) /
        (((1 - α) * α - ((2 : ℝ) ^ rth₂ - 1) * α ^ 2 * β -
          (1 - α) * (2 : ℝ) ^ rth₂ * α * β) * lam₂) :=
  rfl

private lemma coeff₁_den_pos {α β rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₁ : β < 1) (hgt : alpha1b β rth₁ < α) :
    0 < α * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β -
      (2 : ℝ) ^ rth₁ * β * α * (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  rw [alpha1b_def, div_lt_iff₀ h1β] at hgt
  have h_id : α * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β -
      (2 : ℝ) ^ rth₁ * β * α * (1 - α) =
      (1 - α) * (α * (1 - β) - β * ((2 : ℝ) ^ rth₁ - 1)) := by
    ring
  rw [h_id]
  exact mul_pos h1α (sub_pos.2 hgt)

private lemma asympSop₂_eq_asympSop₁ {α β ρt lam₁ lam₂ rth₂ : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hrth : 0 ≤ rth₂) :
    asympSop₂ α β ρt lam₁ lam₂ rth₂ = asympSop₁ (1 - α) β ρt lam₂ lam₁ rth₂ := by
  rw [asympSop₂_def, asympSop₁_def]
  have h1 : (alpha2a β rth₂ < α ∧ α < alpha2b β rth₂) ↔
      (alpha1a β rth₂ < 1 - α ∧ 1 - α < alpha1b β rth₂) := by
    rw [← one_sub_alpha2b_eq hβ₀ hrth, ← one_sub_alpha2a_eq hβ₁]
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
  have h2 : α ≤ alpha2a β rth₂ ↔ alpha1b β rth₂ ≤ 1 - α := by
    rw [← one_sub_alpha2a_eq hβ₁]
    constructor <;> intro h <;> linarith
  have hT : thresholdT₂ α β ρt rth₂ = thresholdT₁ (1 - α) β ρt rth₂ := by
    rw [thresholdT₂_def, thresholdT₁_def]
    ring_nf
  have hnum : asympSop₂Numerator α ρt rth₂ = asympSop₁Numerator (1 - α) ρt rth₂ := by
    rw [asympSop₂Numerator_def, asympSop₁Numerator_def]
    ring
  have hden : asympSop₂Denominator α β ρt rth₂ = asympSop₁Denominator (1 - α) β ρt rth₂ := by
    rw [asympSop₂Denominator_def, asympSop₁Denominator_def]
    ring
  by_cases hc1 : alpha2a β rth₂ < α ∧ α < alpha2b β rth₂
  · rw [ite_eq_left hc1, ite_eq_left (h1.1 hc1), hT, hnum, hden]
  · rw [ite_eq_right hc1, ite_eq_right (mt h1.2 hc1)]
    by_cases hc2 : α ≤ alpha2a β rth₂
    · rw [ite_eq_left hc2, ite_eq_left (h2.1 hc2), hnum, hden]
    · rw [ite_eq_right hc2, ite_eq_right (mt h2.2 hc2)]

private lemma asympCoeff₂_eq_asympCoeff₁ (α β lam₂ rth₂ : ℝ) :
    asympCoeff₂ α β lam₂ rth₂ = asympCoeff₁ (1 - α) β lam₂ rth₂ := by
  rw [asympCoeff₂_def, asympCoeff₁_def]
  ring_nf

/-- Positivity of `asympCoeff₁` when `alpha1b β rth₁ < α < 1`, `0 ≤ β < 1`, `0 < lam₁`, and
`0 ≤ rth₁`. -/
theorem asympCoeff₁_pos {α β lam₁ rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁)
    (hrth : 0 ≤ rth₁) (hgt : alpha1b β rth₁ < α) :
    0 < asympCoeff₁ α β lam₁ rth₁ := by
  rw [asympCoeff₁_def]
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hα_nonneg : 0 ≤ alpha1b β rth₁ := by
    rw [alpha1b_def]
    positivity
  have hα₀ : 0 < α := lt_of_le_of_lt hα_nonneg hgt
  have hden := coeff₁_den_pos hα₁ hβ₁ hgt
  have hnum : 0 < ((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁ := by positivity
  positivity

/-- Positivity of `asympCoeff₂` when `0 < α < alpha2a β rth₂`, `0 ≤ β < 1`, `0 < lam₂`, and
`0 ≤ rth₂`. -/
theorem asympCoeff₂_pos {α β lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₂) (hlt : α < alpha2a β rth₂) :
    0 < asympCoeff₂ α β lam₂ rth₂ := by
  rw [asympCoeff₂_eq_asympCoeff₁]
  refine asympCoeff₁_pos (by linarith) hβ₀ hβ₁ hlam₂ hrth ?_
  rw [← one_sub_alpha2a_eq hβ₁]
  linarith

/-! ### High-SNR Filter Limit Helpers (`ρt → atTop`) -/

private lemma tendsto_mul_one_sub_exp_div_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x * (1 - Real.exp (-(c / x)))) atTop (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hu_lim : Tendsto (fun x : ℝ ↦ -(c / x)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := c)).div_atTop
        (tendsto_id : Tendsto id atTop atTop)).neg
    have hu_ne : ∀ᶠ x : ℝ in atTop, -(c / x) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact neg_ne_zero.2 (div_ne_zero hc hx.ne')
    have hslope : Tendsto (fun x : ℝ ↦ (-(c / x))⁻¹ * (Real.exp (-(c / x)) - 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
        simpa [smul_eq_mul, zero_add, Real.exp_zero] using
          (Real.hasDerivAt_exp 0).tendsto_slope_zero
      exact h0.comp (tendsto_nhdsWithin_iff.2 ⟨hu_lim, hu_ne⟩)
    have hmul : Tendsto (fun x : ℝ ↦ c * ((-(c / x))⁻¹ * (Real.exp (-(c / x)) - 1)))
        atTop (𝓝 (c * 1)) :=
      tendsto_const_nhds.mul hslope
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hc, hx.ne']
    ring

private lemma tendsto_one_sub_exp_div_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ 1 - Real.exp (-(c / x))) atTop (𝓝 0) := by
  have hu : Tendsto (fun x : ℝ ↦ -(c / x)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := c)).div_atTop
      (tendsto_id : Tendsto id atTop atTop)).neg
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.continuous_exp.tendsto 0 |>.comp hu)

private lemma exp_tail_unit_integral {lam : ℝ} (hlam : 0 < lam) :
    (1 / lam) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y / lam)) = 1 := by
  have h := integral_exp_sub_mul_Ioi (0 : ℝ) (inv_pos.2 hlam)
  simp only [zero_sub, Real.exp_zero, ← one_div] at h
  convert h using 3
  ext y
  ring_nf

private lemma exp_tail_integrableOn {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun y : ℝ ↦ (1 / lam) * Real.exp (-(y / lam))) (Set.Ioi 0) := by
  have h := (integrableOn_exp_sub_mul_Ioi (0 : ℝ) (inv_pos.2 hlam)).const_mul (1 / lam)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  ring_nf

private lemma tendsto_sop_scaled_ratio_atTop (p₀ n₀ c₀ a₀ lam y : ℝ)
    (hp₀ : 0 < p₀) (hn₀ : 0 ≤ n₀) (hc₀ : 0 < c₀) (ha₀ : 0 < a₀) (hlam : 0 < lam) (hy : 0 < y) :
    Tendsto (fun ρt : ℝ ↦ ρt * (1 - Real.exp (-((p₀ * y * ρt + n₀) /
        ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam)))))
      atTop (𝓝 (p₀ / (c₀ * lam))) := by
  let u : ℝ → ℝ := fun ρt ↦ -((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam))
  have h_eq : ∀ᶠ ρt : ℝ in atTop,
      u ρt = -((p₀ * y + n₀ / ρt) / ((c₀ * y * ρt + a₀) * lam)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
    dsimp only [u]
    field_simp [hρ.ne']
  have hu_num : Tendsto (fun ρt : ℝ ↦ p₀ * y + n₀ / ρt) atTop (𝓝 (p₀ * y)) := by
    simpa using (tendsto_const_nhds (x := p₀ * y)).add
      ((tendsto_const_nhds (x := n₀)).div_atTop (tendsto_id : Tendsto id atTop atTop))
  have hu_den : Tendsto (fun ρt : ℝ ↦ (c₀ * y * ρt + a₀) * lam) atTop atTop :=
    ((tendsto_id.const_mul_atTop (mul_pos hc₀ hy)).atTop_add tendsto_const_nhds).atTop_mul_const
      hlam
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    simpa using (hu_num.div_atTop hu_den).neg
  have hu_ne : ∀ᶠ ρt : ℝ in atTop, u ρt ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
    have hnum_pos : 0 < p₀ * y * ρt + n₀ := by positivity
    have hden_pos : 0 < (c₀ * y * ρt ^ 2 + a₀ * ρt) * lam := by positivity
    exact neg_ne_zero.2 (div_pos hnum_pos hden_pos).ne'
  have hslope : Tendsto (fun ρt : ℝ ↦ (u ρt)⁻¹ * (Real.exp (u ρt) - 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [smul_eq_mul, zero_add, Real.exp_zero] using
        (Real.hasDerivAt_exp 0).tendsto_slope_zero
    exact h0.comp (tendsto_nhdsWithin_iff.2 ⟨hu_lim, hu_ne⟩)
  have hscale : Tendsto (fun ρt : ℝ ↦ ρt * (-u ρt)) atTop (𝓝 (p₀ / (c₀ * lam))) := by
    have h_eq2 : ∀ᶠ ρt : ℝ in atTop,
        ρt * (-u ρt) = (p₀ * y + n₀ / ρt) / ((c₀ * y + a₀ / ρt) * lam) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      dsimp only [u]
      field_simp [hρ.ne']
    have hden2 : Tendsto (fun ρt : ℝ ↦ (c₀ * y + a₀ / ρt) * lam) atTop (𝓝 (c₀ * y * lam)) := by
      simpa using ((tendsto_const_nhds (x := c₀ * y)).add
        ((tendsto_const_nhds (x := a₀)).div_atTop
          (tendsto_id : Tendsto id atTop atTop))).mul_const lam
    have hdiv := hu_num.div hden2 (by positivity : c₀ * y * lam ≠ 0)
    have hlim_eq : (p₀ * y) / (c₀ * y * lam) = p₀ / (c₀ * lam) := by
      field_simp [hy.ne']
    rw [hlim_eq] at hdiv
    exact hdiv.congr' (EventuallyEq.symm h_eq2)
  have hprod := hscale.mul hslope
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hu_ne] with ρt hne
  rw [mul_assoc ρt (-u ρt), neg_mul, ← mul_assoc (u ρt), mul_inv_cancel₀ hne, one_mul]
  dsimp only [u]
  ring

private lemma tendsto_mul_sop_integral_atTop (p₀ n₀ c₀ a₀ lam₁ lam₂ : ℝ)
    (hp₀ : 0 < p₀) (hn₀ : 0 ≤ n₀) (hc₀ : 0 < c₀) (ha₀ : 0 < a₀)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    Tendsto (fun ρt : ℝ ↦ ρt * (1 - (1 / lam₂) * ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂)))
      atTop (𝓝 (p₀ / (c₀ * lam₁))) := by
  let C : ℝ := (p₀ / (c₀ * lam₁) + n₀ / (a₀ * lam₁)) / lam₂
  let bound : ℝ → ℝ := fun y ↦ C * Real.exp (-(y / lam₂))
  let F : ℝ → ℝ → ℝ := fun ρt y ↦
    (1 / lam₂) * (ρt * (1 - Real.exp (-((p₀ * y * ρt + n₀) /
      ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁))))) * Real.exp (-(y / lam₂))
  have hint1 := exp_tail_integrableOn hlam₂
  have h_tail := exp_tail_unit_integral hlam₂
  have h_tail_in : ∫ y in Set.Ioi (0 : ℝ), (1 / lam₂) * Real.exp (-(y / lam₂)) = 1 := by
    rw [integral_const_mul, h_tail]
  have h_rewrite : ∀ᶠ ρt : ℝ in atTop,
      ρt * (1 - (1 / lam₂) * ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂)) =
      ∫ y in Set.Ioi (0 : ℝ), F ρt y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
    have hint2 : IntegrableOn (fun y : ℝ ↦ (1 / lam₂) * Real.exp (-((p₀ * y * ρt + n₀) /
        ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂)) (Set.Ioi 0) := by
      have h_eq : (fun y : ℝ ↦ (1 / lam₂) * Real.exp (-((p₀ * y * ρt + n₀) /
          ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂)) =
          fun y : ℝ ↦ Real.exp (-((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁))) *
            ((1 / lam₂) * Real.exp (-(y / lam₂))) := by
        funext y
        have hexp : -((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂ =
            -((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) + -(y / lam₂) := by
          ring
        rw [hexp, Real.exp_add]
        ring
      rw [h_eq]
      have hmeas_exp : Measurable (fun y : ℝ ↦
          Real.exp (-((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)))) := by
        fun_prop
      refine hint1.bdd_mul (c := (1 : ℝ)) hmeas_exp.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
      have hy0 : 0 < y := hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (by positivity) (by positivity)
    calc
      ρt * (1 - (1 / lam₂) * ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂))
        = ρt * (1 - ∫ y in Set.Ioi (0 : ℝ), (1 / lam₂) * Real.exp (-((p₀ * y * ρt + n₀) /
            ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂)) := by
          rw [← integral_const_mul]
      _ = ρt * ((∫ y in Set.Ioi (0 : ℝ), (1 / lam₂) * Real.exp (-(y / lam₂))) -
            ∫ y in Set.Ioi (0 : ℝ), (1 / lam₂) * Real.exp (-((p₀ * y * ρt + n₀) /
              ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂)) := by
          congr 2
          exact h_tail_in.symm
      _ = ρt * ∫ y in Set.Ioi (0 : ℝ), ((1 / lam₂) * Real.exp (-(y / lam₂)) -
            (1 / lam₂) * Real.exp (-((p₀ * y * ρt + n₀) /
              ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂)) := by
          rw [← integral_sub hint1 hint2]
      _ = ∫ y in Set.Ioi (0 : ℝ), F ρt y := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          dsimp only [F]
          have hexp : -((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) - y / lam₂ =
              -((p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)) + -(y / lam₂) := by
            ring
          rw [hexp, Real.exp_add]
          ring
  refine Tendsto.congr' (EventuallyEq.symm h_rewrite) ?_
  have h_lim_int : ∫ y in Set.Ioi (0 : ℝ),
      (1 / lam₂) * (p₀ / (c₀ * lam₁)) * Real.exp (-(y / lam₂)) = p₀ / (c₀ * lam₁) := by
    have h_eq : (fun y : ℝ ↦ (1 / lam₂) * (p₀ / (c₀ * lam₁)) * Real.exp (-(y / lam₂))) =
        fun y : ℝ ↦ (p₀ / (c₀ * lam₁)) * ((1 / lam₂) * Real.exp (-(y / lam₂))) := by
      funext y
      ring
    rw [h_eq, integral_const_mul, integral_const_mul, h_tail, mul_one]
  rw [← h_lim_int]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun ρt ↦
      (by fun_prop : Measurable (F ρt)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
    have hy0 : 0 < y := hy
    dsimp only [F, bound]
    set u : ℝ := (p₀ * y * ρt + n₀) / ((c₀ * y * ρt ^ 2 + a₀ * ρt) * lam₁)
    have hu_nonneg : 0 ≤ u := div_nonneg (by positivity) (by positivity)
    have h1_exp : 0 ≤ 1 - Real.exp (-u) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hu_nonneg))
    have hexp_le : 1 - Real.exp (-u) ≤ u := by
      linarith [Real.add_one_le_exp (-u)]
    have hF_nonneg : 0 ≤ (1 / lam₂) * (ρt * (1 - Real.exp (-u))) * Real.exp (-(y / lam₂)) := by
      positivity
    rw [Real.norm_of_nonneg hF_nonneg]
    have hρu_le : ρt * u ≤ p₀ / (c₀ * lam₁) + n₀ / (a₀ * lam₁) := by
      have h_eq : ρt * u = (p₀ * y * ρt) / ((c₀ * y * ρt + a₀) * lam₁) +
          n₀ / ((c₀ * y * ρt + a₀) * lam₁) := by
        dsimp only [u]
        field_simp [hρ.ne']
      rw [h_eq]
      have hden1 : 0 < c₀ * y * ρt * lam₁ := by positivity
      have hden2 : 0 < a₀ * lam₁ := by positivity
      have hle1 : (p₀ * y * ρt) / ((c₀ * y * ρt + a₀) * lam₁) ≤ p₀ / (c₀ * lam₁) := by
        have h1 : (p₀ * y * ρt) / ((c₀ * y * ρt + a₀) * lam₁) ≤
            (p₀ * y * ρt) / (c₀ * y * ρt * lam₁) :=
          div_le_div_of_nonneg_left (by positivity) hden1 (by nlinarith)
        have h2 : (p₀ * y * ρt) / (c₀ * y * ρt * lam₁) = p₀ / (c₀ * lam₁) := by
          field_simp [hy0.ne', hρ.ne']
        linarith
      have hle2 : n₀ / ((c₀ * y * ρt + a₀) * lam₁) ≤ n₀ / (a₀ * lam₁) :=
        div_le_div_of_nonneg_left hn₀ hden2 (by nlinarith)
      linarith
    have hmul_le : (1 / lam₂) * (ρt * (1 - Real.exp (-u))) ≤ C := by
      dsimp only [C]
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (le_trans (mul_le_mul_of_nonneg_left hexp_le hρ.le) hρu_le) hlam₂.le
    exact mul_le_mul_of_nonneg_right hmul_le (Real.exp_pos _).le
  · have h := (integrableOn_exp_sub_mul_Ioi (0 : ℝ) (inv_pos.2 hlam₂)).const_mul C
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [bound]
    ring_nf
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
    dsimp only [F]
    have hlim := tendsto_sop_scaled_ratio_atTop p₀ n₀ c₀ a₀ lam₁ y hp₀ hn₀ hc₀ ha₀ hlam₁ hy
    simpa [mul_assoc] using (tendsto_const_nhds.mul (hlim.mul_const (Real.exp (-(y / lam₂)))))

private lemma tendsto_sop_small_branch_atTop (p₀ n₀ b₀ a₀ lam₁ lam₂ : ℝ)
    (hp₀ : 0 < p₀) (hn₀ : 0 ≤ n₀) (hb₀ : 0 < b₀) (ha₀ : 0 < a₀)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    Tendsto (fun ρt : ℝ ↦ 1 - (1 / lam₂) * ∫ y in (0 : ℝ)..(a₀ / (b₀ * ρt)),
        Real.exp (-((p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁)) - y / lam₂))
      atTop (𝓝 1) := by
  have hT_nonneg : ∀ ρt : ℝ, 0 < ρt → 0 ≤ a₀ / (b₀ * ρt) := fun ρt hρ ↦ by positivity
  have h_nonneg : ∀ ρt : ℝ, 0 < ρt →
      0 ≤ ∫ y in (0 : ℝ)..(a₀ / (b₀ * ρt)),
        Real.exp (-((p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁)) - y / lam₂) :=
    fun ρt hρ ↦ intervalIntegral.integral_nonneg (hT_nonneg ρt hρ) fun y _ ↦ (Real.exp_pos _).le
  have h_le : ∀ ρt : ℝ, 0 < ρt →
      ∫ y in (0 : ℝ)..(a₀ / (b₀ * ρt)),
        Real.exp (-((p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁)) - y / lam₂) ≤
      a₀ / (b₀ * ρt) := by
    intro ρt hρ
    have h_le_one : ∀ y ∈ Set.Icc (0 : ℝ) (a₀ / (b₀ * ρt)),
        Real.exp (-((p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁)) - y / lam₂) ≤ 1 := by
      rintro y ⟨hy₀, hyT⟩
      rw [Real.exp_le_one_iff]
      have hden : 0 ≤ a₀ * ρt - b₀ * ρt ^ 2 * y := by
        have h_id : a₀ * ρt - b₀ * ρt ^ 2 * y = ρt * (a₀ - y * (b₀ * ρt)) := by ring
        rw [h_id]
        exact mul_nonneg hρ.le (sub_nonneg.2 ((le_div_iff₀ (mul_pos hb₀ hρ)).1 hyT))
      have hnum : 0 ≤ p₀ * y * ρt + n₀ := by positivity
      have h1 : 0 ≤ (p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁) :=
        div_nonneg hnum (mul_nonneg hden hlam₁.le)
      have h2 : 0 ≤ y / lam₂ := div_nonneg hy₀ hlam₂.le
      linarith
    have hT0 : 0 ≤ a₀ / (b₀ * ρt) := hT_nonneg ρt hρ
    have hint : IntervalIntegrable (fun y : ℝ ↦
        Real.exp (-((p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁)) - y / lam₂))
        volume 0 (a₀ / (b₀ * ρt)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0]
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (a₀ / (b₀ * ρt)))) :=
        isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
      have hmeas_f : Measurable (fun y : ℝ ↦
          Real.exp (-((p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁)) -
            y / lam₂)) := by
        fun_prop
      refine Integrable.mono'
        (integrable_const (μ := volume.restrict (Set.Ioc (0 : ℝ) (a₀ / (b₀ * ρt)))) (1 : ℝ))
        hmeas_f.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact h_le_one y ⟨hy.1.le, hy.2⟩
    simpa using intervalIntegral.integral_mono_on hT0 hint intervalIntegrable_const h_le_one
  have hT_lim : Tendsto (fun ρt : ℝ ↦ a₀ / (b₀ * ρt)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := a₀)).div_atTop
      ((tendsto_id : Tendsto id atTop atTop).const_mul_atTop hb₀)
  have h_int_lim : Tendsto (fun ρt : ℝ ↦ ∫ y in (0 : ℝ)..(a₀ / (b₀ * ρt)),
      Real.exp (-((p₀ * y * ρt + n₀) / ((a₀ * ρt - b₀ * ρt ^ 2 * y) * lam₁)) - y / lam₂))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      exact h_nonneg ρt hρ
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      exact h_le ρt hρ
  simpa using tendsto_const_nhds.sub (h_int_lim.const_mul (1 / lam₂))

private lemma tendsto_asymp_small_branch_atTop (cT cE : ℝ) :
    Tendsto (fun ρt : ℝ ↦ 1 - (1 - Real.exp (-(cT / ρt))) * Real.exp (cE / ρt))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun ρt : ℝ ↦ 1 - Real.exp (-(cT / ρt))) atTop (𝓝 0) :=
    tendsto_one_sub_exp_div_atTop cT
  have h2 : Tendsto (fun ρt : ℝ ↦ Real.exp (cE / ρt)) atTop (𝓝 1) := by
    have hu : Tendsto (fun ρt : ℝ ↦ cE / ρt) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := cE)).div_atTop (tendsto_id : Tendsto id atTop atTop)
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hu
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.mul h2)

/-! ### High-SNR Convergence & Diversity Scaling Theorems (`ρt → atTop`) -/

/-- Scaled high-SNR limit $\lim_{\rho_t \to \infty} \rho_t \widehat{s}_1(\rho_t)$ for near user
$U_1$ when $\alpha > \alpha_{1b}$. -/
theorem tendsto_mul_asympSop₁_atTop {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hgt : alpha1b β rth₁ < α) :
    Tendsto (fun ρt : ℝ ↦ ρt * asympSop₁ α β ρt lam₁ lam₂ rth₁)
      atTop (𝓝 (asympCoeff₁ α β lam₁ rth₁)) := by
  have hnot1 : ¬ (alpha1a β rth₁ < α ∧ α < alpha1b β rth₁) := fun h ↦ not_lt.2 hgt.le h.2
  have hge : alpha1b β rth₁ ≤ α := hgt.le
  have hden_ne : (α * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β -
      (2 : ℝ) ^ rth₁ * β * α * (1 - α)) * lam₁ ≠ 0 :=
    (mul_pos (coeff₁_den_pos hα₁ hβ₁ hgt) hlam₁).ne'
  have hlim := tendsto_mul_one_sub_exp_div_atTop (asympCoeff₁ α β lam₁ rth₁)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
  rw [asympSop₁_def, ite_eq_right hnot1, ite_eq_left hge]
  congr 2
  rw [asympSop₁Numerator_def, asympSop₁Denominator_def, asympCoeff₁_def]
  field_simp [hρ.ne', hden_ne]

/-- Scaled high-SNR limit $\lim_{\rho_t \to \infty} \rho_t s_1(\rho_t)$ for near user $U_1$ when
$\alpha > \alpha_{1b}$ (unit diversity order). -/
theorem tendsto_mul_exactSop₁_atTop {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₁) (hgt : alpha1b β rth₁ < α) :
    Tendsto (fun ρt : ℝ ↦ ρt * exactSop₁ α β ρt lam₁ lam₂ rth₁)
      atTop (𝓝 (asympCoeff₁ α β lam₁ rth₁)) := by
  have hnot1 : ¬ (alpha1a β rth₁ < α ∧ α < alpha1b β rth₁) := fun h ↦ not_lt.2 hgt.le h.2
  have hge : alpha1b β rth₁ ≤ α := hgt.le
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hα_nonneg : 0 ≤ alpha1b β rth₁ := by
    rw [alpha1b_def]
    positivity
  have hα₀ : 0 < α := lt_of_le_of_lt hα_nonneg hgt
  let p₀ : ℝ := ((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁
  let n₀ : ℝ := (2 : ℝ) ^ rth₁ - 1
  let c₀ : ℝ := α * (1 - α) - ((2 : ℝ) ^ rth₁ - 1) * (1 - α) ^ 2 * β -
    (2 : ℝ) ^ rth₁ * β * α * (1 - α)
  let a₀ : ℝ := α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)
  have hp₀ : 0 < p₀ := by positivity
  have hn₀ : 0 ≤ n₀ := sub_nonneg.2 hpi
  have hc₀ : 0 < c₀ := coeff₁_den_pos hα₁ hβ₁ hgt
  have ha₀ : 0 < a₀ := by
    have hlt_ab : alpha1a β rth₁ ≤ alpha1b β rth₁ := by
      by_cases hz : β * ((2 : ℝ) ^ rth₁ - 1) = 0
      · simp [alpha1a_def, alpha1b_def, hz]
      · exact (alpha1a_lt_alpha1b
          (pos_of_mul_pos_left (lt_of_le_of_ne (by positivity) (Ne.symm hz)) hn₀)
          hβ₁ (lt_of_le_of_ne hrth fun h ↦ hz (by simp [← h]))).le
    have h1a := lt_of_le_of_lt hlt_ab hgt
    have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₁ - 1) := by positivity
    rw [alpha1a_def, div_lt_iff₀ hden] at h1a
    have h_id : a₀ = α * (1 + β * ((2 : ℝ) ^ rth₁ - 1)) - β * ((2 : ℝ) ^ rth₁ - 1) := by
      dsimp only [a₀]
      ring
    linarith
  have hlim := tendsto_mul_sop_integral_atTop p₀ n₀ c₀ a₀ lam₁ lam₂ hp₀ hn₀ hc₀ ha₀ hlam₁ hlam₂
  have hcoeff : p₀ / (c₀ * lam₁) = asympCoeff₁ α β lam₁ rth₁ := rfl
  rw [hcoeff] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt _
  rw [exactSop₁_def, ite_eq_right hnot1, ite_eq_left hge]
  congr 1
  congr 1
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  dsimp only [p₀, n₀, c₀, a₀]
  rw [sop₁Numerator_def, sop₁Denominator_def]
  congr 2
  ring

private lemma exactSop₁_and_asympSop₁_small_tendsto {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₁) (hlt : α < alpha1b β rth₁) :
    Tendsto (fun ρt : ℝ ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁) atTop (𝓝 1) ∧
      Tendsto (fun ρt : ℝ ↦ asympSop₁ α β ρt lam₁ lam₂ rth₁) atTop (𝓝 1) := by
  by_cases hgt_a : alpha1a β rth₁ < α
  · have hc1 : alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ := ⟨hgt_a, hlt⟩
    have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
    have h1α : 0 < 1 - α := sub_pos.2 hα₁
    have h1β : 0 < 1 - β := sub_pos.2 hβ₁
    let p₀ : ℝ := ((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁
    let n₀ : ℝ := (2 : ℝ) ^ rth₁ - 1
    let b₀ : ℝ := (1 - α) * (β * ((2 : ℝ) ^ rth₁ - 1) - α * (1 - β))
    let a₀ : ℝ := α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)
    have hp₀ : 0 < p₀ := by
      have hα_nonneg : 0 ≤ alpha1a β rth₁ := by
        rw [alpha1a_def]
        positivity
      have hα₀ : 0 < α := lt_of_le_of_lt hα_nonneg hgt_a
      positivity
    have hn₀ : 0 ≤ n₀ := sub_nonneg.2 hpi
    have hb₀ : 0 < b₀ := by
      rw [alpha1b_def, lt_div_iff₀ h1β] at hlt
      exact mul_pos h1α (sub_pos.2 hlt)
    have ha₀ : 0 < a₀ := by
      have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₁ - 1) := by positivity
      rw [alpha1a_def, div_lt_iff₀ hden] at hgt_a
      dsimp only [a₀]
      linarith
    refine ⟨?_, ?_⟩
    · refine (tendsto_sop_small_branch_atTop p₀ n₀ b₀ a₀ lam₁ lam₂ hp₀ hn₀ hb₀ ha₀
        hlam₁ hlam₂).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      rw [exactSop₁_def, ite_eq_left hc1]
      have hT : thresholdT₁ α β ρt rth₁ = a₀ / (b₀ * ρt) := by
        rw [thresholdT₁_def]
        dsimp only [a₀, b₀]
        field_simp [h1α.ne', hρ.ne']
        ring
      rw [hT]
      congr 2
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [p₀, n₀, b₀, a₀]
      rw [sop₁Numerator_def, sop₁Denominator_def]
      congr 2
      ring
    · refine (tendsto_asymp_small_branch_atTop (a₀ / (b₀ * lam₂)) (p₀ / (b₀ * lam₁))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      rw [asympSop₁_def, ite_eq_left hc1]
      have hT : -thresholdT₁ α β ρt rth₁ / lam₂ = -((a₀ / (b₀ * lam₂)) / ρt) := by
        rw [thresholdT₁_def]
        dsimp only [a₀, b₀]
        field_simp [h1α.ne', hρ.ne', hlam₂.ne']
        ring
      have hnum_eq : asympSop₁Numerator α ρt rth₁ = p₀ * ρt := by
        rw [asympSop₁Numerator_def]
        dsimp only [p₀]
        ring
      have hden_eq : asympSop₁Denominator α β ρt rth₁ * lam₁ = -(b₀ * lam₁ * ρt ^ 2) := by
        rw [asympSop₁Denominator_def]
        dsimp only [b₀]
        ring
      have hE : -(asympSop₁Numerator α ρt rth₁) / (asympSop₁Denominator α β ρt rth₁ * lam₁) =
          (p₀ / (b₀ * lam₁)) / ρt := by
        rw [hnum_eq, hden_eq, neg_div_neg_eq]
        field_simp [hρ.ne', hlam₁.ne', hb₀.ne']
      rw [hT, hE]
  · have hnot1 : ¬ (alpha1a β rth₁ < α ∧ α < alpha1b β rth₁) := fun h ↦ hgt_a h.1
    have hnot2 : ¬ (alpha1b β rth₁ ≤ α) := not_le.2 hlt
    simp_rw [exactSop₁_def, asympSop₁_def, ite_eq_right hnot1, ite_eq_right hnot2]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- High-SNR convergence of exact near-user SOP $s_1$ and its asymptotic approximation
$\widehat{s}_1$: $\lim_{\rho_t \to \infty} (s_1(\rho_t) - \widehat{s}_1(\rho_t)) = 0$. -/
theorem tendsto_exactSop₁_sub_asympSop₁_atTop {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₁) (hα_ne : α ≠ alpha1b β rth₁) :
    Tendsto (fun ρt : ℝ ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁ - asympSop₁ α β ρt lam₁ lam₂ rth₁)
      atTop (𝓝 0) := by
  rcases lt_trichotomy α (alpha1b β rth₁) with hlt | heq | hgt
  · obtain ⟨h1, h2⟩ :=
      exactSop₁_and_asympSop₁_small_tendsto hα₁ hβ₀ hβ₁ hlam₁ hlam₂ hrth hlt
    simpa using h1.sub h2
  · exact absurd heq hα_ne
  · have h1 := tendsto_mul_exactSop₁_atTop hα₁ hβ₀ hβ₁ hlam₁ hlam₂ hrth hgt
    have h2 := tendsto_mul_asympSop₁_atTop hα₁ hβ₁ hlam₁ (lam₂ := lam₂) hgt
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    have hprod := (tendsto_inv_atTop_zero : Tendsto (fun ρt : ℝ ↦ ρt⁻¹) atTop (𝓝 0)).mul hsub
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
    field_simp [hρ.ne']

/-- High-SNR relative convergence $\lim_{\rho_t \to \infty} s_1(\rho_t) / \widehat{s}_1(\rho_t) = 1$
for near user $U_1$. -/
theorem tendsto_exactSop₁_div_asympSop₁_atTop {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₁) (hα_ne : α ≠ alpha1b β rth₁) :
    Tendsto (fun ρt : ℝ ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁ / asympSop₁ α β ρt lam₁ lam₂ rth₁)
      atTop (𝓝 1) := by
  rcases lt_trichotomy α (alpha1b β rth₁) with hlt | heq | hgt
  · obtain ⟨h1, h2⟩ :=
      exactSop₁_and_asympSop₁_small_tendsto hα₁ hβ₀ hβ₁ hlam₁ hlam₂ hrth hlt
    simpa only [Pi.div_def, div_one] using h1.div h2 one_ne_zero
  · exact absurd heq hα_ne
  · have h1 := tendsto_mul_exactSop₁_atTop hα₁ hβ₀ hβ₁ hlam₁ hlam₂ hrth hgt
    have h2 := tendsto_mul_asympSop₁_atTop hα₁ hβ₁ hlam₁ (lam₂ := lam₂) hgt
    have hpos := asympCoeff₁_pos hα₁ hβ₀ hβ₁ hlam₁ hrth hgt
    have hdiv := h1.div h2 hpos.ne'
    rw [div_self hpos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
    dsimp only [Pi.div_apply]
    field_simp [hρ.ne']

/-- Scaled high-SNR limit $\lim_{\rho_t \to \infty} \rho_t \widehat{s}_2(\rho_t)$ for far user
$U_2$ when $\alpha < \alpha_{2a}$. -/
theorem tendsto_mul_asympSop₂_atTop {α β lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₂) (hlt : α < alpha2a β rth₂) :
    Tendsto (fun ρt : ℝ ↦ ρt * asympSop₂ α β ρt lam₁ lam₂ rth₂)
      atTop (𝓝 (asympCoeff₂ α β lam₂ rth₂)) := by
  simp_rw [asympSop₂_eq_asympSop₁ hβ₀ hβ₁ hrth, asympCoeff₂_eq_asympCoeff₁]
  refine tendsto_mul_asympSop₁_atTop (by linarith) hβ₁ hlam₂ ?_
  rw [← one_sub_alpha2a_eq hβ₁]
  linarith

/-- Scaled high-SNR limit $\lim_{\rho_t \to \infty} \rho_t s_2(\rho_t)$ for far user $U_2$ when
$\alpha < \alpha_{2a}$ (unit diversity order). -/
theorem tendsto_mul_exactSop₂_atTop {α β lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₂) (hlt : α < alpha2a β rth₂) :
    Tendsto (fun ρt : ℝ ↦ ρt * exactSop₂ α β ρt lam₁ lam₂ rth₂)
      atTop (𝓝 (asympCoeff₂ α β lam₂ rth₂)) := by
  simp_rw [exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hrth, asympCoeff₂_eq_asympCoeff₁]
  refine tendsto_mul_exactSop₁_atTop (by linarith) hβ₀ hβ₁ hlam₂ hlam₁ hrth ?_
  rw [← one_sub_alpha2a_eq hβ₁]
  linarith

/-- High-SNR convergence of exact far-user SOP $s_2$ and its asymptotic approximation
$\widehat{s}_2$: $\lim_{\rho_t \to \infty} (s_2(\rho_t) - \widehat{s}_2(\rho_t)) = 0$. -/
theorem tendsto_exactSop₂_sub_asympSop₂_atTop {α β lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₂) (hα_ne : α ≠ alpha2a β rth₂) :
    Tendsto (fun ρt : ℝ ↦ exactSop₂ α β ρt lam₁ lam₂ rth₂ - asympSop₂ α β ρt lam₁ lam₂ rth₂)
      atTop (𝓝 0) := by
  simp_rw [exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hrth, asympSop₂_eq_asympSop₁ hβ₀ hβ₁ hrth]
  refine tendsto_exactSop₁_sub_asympSop₁_atTop (by linarith) hβ₀ hβ₁ hlam₂ hlam₁ hrth ?_
  rw [← one_sub_alpha2a_eq hβ₁]
  intro h
  exact hα_ne (by linarith)

/-- High-SNR relative convergence $\lim_{\rho_t \to \infty} s_2(\rho_t) / \widehat{s}_2(\rho_t) = 1$
for far user $U_2$. -/
theorem tendsto_exactSop₂_div_asympSop₂_atTop {α β lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 ≤ rth₂) (hα_ne : α ≠ alpha2a β rth₂) :
    Tendsto (fun ρt : ℝ ↦ exactSop₂ α β ρt lam₁ lam₂ rth₂ / asympSop₂ α β ρt lam₁ lam₂ rth₂)
      atTop (𝓝 1) := by
  simp_rw [exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hrth, asympSop₂_eq_asympSop₁ hβ₀ hβ₁ hrth]
  refine tendsto_exactSop₁_div_asympSop₁_atTop (by linarith) hβ₀ hβ₁ hlam₂ hlam₁ hrth ?_
  rw [← one_sub_alpha2a_eq hβ₁]
  intro h
  exact hα_ne (by linarith)

/-! ### High-SNR Convergence for Conventional Decoding Order $\mathbf{D}_1$ -/

private lemma exactSop₁C_and_asympSop₁C_tendsto {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 < rth₁) :
    Tendsto (fun ρt : ℝ ↦ exactSop₁C α β ρt lam₁ lam₂ rth₁) atTop (𝓝 1) ∧
      Tendsto (fun ρt : ℝ ↦ asympSop₁C α β ρt lam₁ lam₂ rth₁) atTop (𝓝 1) := by
  by_cases hgt : alpha1C β rth₁ < α
  · have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₁ := Real.one_lt_rpow (by norm_num) hrth
    have hpi1 : 0 < (2 : ℝ) ^ rth₁ - 1 := sub_pos.2 hpi
    have h1α : 0 < 1 - α := sub_pos.2 hα₁
    let p₀ : ℝ := ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁
    let n₀ : ℝ := (2 : ℝ) ^ rth₁ - 1
    let b₀ : ℝ := (1 - α) * β * (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * ((2 : ℝ) ^ rth₁ - 1))
    let a₀ : ℝ := α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)
    have hp₀ : 0 < p₀ := by positivity
    have hn₀ : 0 ≤ n₀ := hpi1.le
    have hb₀ : 0 < b₀ := by
      have hsum : 0 < ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * ((2 : ℝ) ^ rth₁ - 1) := by
        positivity
      positivity
    have ha₀ : 0 < a₀ := by
      have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₁ - 1) := by positivity
      rw [alpha1C_def, div_lt_iff₀ hden] at hgt
      dsimp only [a₀]
      linarith
    refine ⟨?_, ?_⟩
    · refine (tendsto_sop_small_branch_atTop p₀ n₀ b₀ a₀ lam₁ lam₂ hp₀ hn₀ hb₀ ha₀
        hlam₁ hlam₂).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      rw [exactSop₁C_def, ite_eq_left hgt]
      have hT : thresholdT₁C α β ρt rth₁ = a₀ / (b₀ * ρt) := by
        rw [thresholdT₁C_def]
        dsimp only [a₀, b₀]
        field_simp [h1α.ne', hρ.ne', hβ₀.ne']
      rw [hT]
      congr 2
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [p₀, n₀, b₀, a₀]
      rw [sop₁CNumerator_def, sop₁CDenominator_def]
      congr 2
      ring
    · refine (tendsto_asymp_small_branch_atTop (a₀ / (b₀ * lam₂)) (p₀ / (b₀ * lam₁))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      rw [asympSop₁C_def, ite_eq_left hgt]
      have hT : -thresholdT₁C α β ρt rth₁ / lam₂ = -((a₀ / (b₀ * lam₂)) / ρt) := by
        rw [thresholdT₁C_def]
        dsimp only [a₀, b₀]
        field_simp [h1α.ne', hρ.ne', hβ₀.ne', hlam₂.ne']
      have hnum_eq : asympSop₁CNumerator α β ρt rth₁ = p₀ * ρt := by
        rw [asympSop₁CNumerator_def]
        dsimp only [p₀]
        ring
      have hden_eq : asympSop₁CDenominator α β ρt rth₁ * lam₁ = -(b₀ * lam₁ * ρt ^ 2) := by
        rw [asympSop₁CDenominator_def]
        dsimp only [b₀]
        ring
      have hE : -(asympSop₁CNumerator α β ρt rth₁) /
          (asympSop₁CDenominator α β ρt rth₁ * lam₁) = (p₀ / (b₀ * lam₁)) / ρt := by
        rw [hnum_eq, hden_eq, neg_div_neg_eq]
        field_simp [hρ.ne', hlam₁.ne', hb₀.ne']
      rw [hT, hE]
  · simp_rw [exactSop₁C_def, asympSop₁C_def, ite_eq_right hgt]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- High-SNR difference convergence for conventional decoding order $\mathbf{D}_1$ near user
$U_1$: $\lim_{\rho_t \to \infty} (s_{1[C]}(\rho_t) - \widehat{s}_{1[C]}(\rho_t)) = 0$. -/
theorem tendsto_exactSop₁C_sub_asympSop₁C_atTop {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 < rth₁) :
    Tendsto (fun ρt : ℝ ↦ exactSop₁C α β ρt lam₁ lam₂ rth₁ - asympSop₁C α β ρt lam₁ lam₂ rth₁)
      atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := exactSop₁C_and_asympSop₁C_tendsto hα₀ hα₁ hβ₀ hlam₁ hlam₂ hrth
  simpa using h1.sub h2

/-- High-SNR relative convergence for conventional decoding order $\mathbf{D}_1$ near user
$U_1$: $\lim_{\rho_t \to \infty} s_{1[C]}(\rho_t) / \widehat{s}_{1[C]}(\rho_t) = 1$. -/
theorem tendsto_exactSop₁C_div_asympSop₁C_atTop {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 < rth₁) :
    Tendsto (fun ρt : ℝ ↦ exactSop₁C α β ρt lam₁ lam₂ rth₁ / asympSop₁C α β ρt lam₁ lam₂ rth₁)
      atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := exactSop₁C_and_asympSop₁C_tendsto hα₀ hα₁ hβ₀ hlam₁ hlam₂ hrth
  simpa only [Pi.div_def, div_one] using h1.div h2 one_ne_zero

private lemma exactSop₂C_and_asympSop₂C_tendsto {α lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 < rth₂) :
    Tendsto (fun ρt : ℝ ↦ exactSop₂C α ρt lam₁ lam₂ rth₂) atTop (𝓝 1) ∧
      Tendsto (fun ρt : ℝ ↦ asympSop₂C α ρt lam₁ lam₂ rth₂) atTop (𝓝 1) := by
  by_cases hlt : α < alpha2C rth₂
  · have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₂ := Real.one_lt_rpow (by norm_num) hrth
    have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₂ := by positivity
    have hpi1 : 0 < (2 : ℝ) ^ rth₂ - 1 := sub_pos.2 hpi
    have h1α : 0 < 1 - α := sub_pos.2 hα₁
    let p₀ : ℝ := ((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * (2 : ℝ) ^ rth₂
    let n₀ : ℝ := (2 : ℝ) ^ rth₂ - 1
    let b₀ : ℝ := α * (((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * ((2 : ℝ) ^ rth₂ - 1))
    let a₀ : ℝ := (1 - α) - ((2 : ℝ) ^ rth₂ - 1) * α
    have hp₀ : 0 < p₀ := by positivity
    have hn₀ : 0 ≤ n₀ := hpi1.le
    have hb₀ : 0 < b₀ := by
      have hsum : 0 < ((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * ((2 : ℝ) ^ rth₂ - 1) := by positivity
      positivity
    have ha₀ : 0 < a₀ := by
      rw [alpha2C_def, lt_div_iff₀ hpi0] at hlt
      dsimp only [a₀]
      linarith
    refine ⟨?_, ?_⟩
    · refine (tendsto_sop_small_branch_atTop p₀ n₀ b₀ a₀ lam₂ lam₁ hp₀ hn₀ hb₀ ha₀
        hlam₂ hlam₁).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      rw [exactSop₂C_def, ite_eq_left hlt]
      have hT : thresholdT₂C α ρt rth₂ = a₀ / (b₀ * ρt) := by
        rw [thresholdT₂C_def]
        dsimp only [a₀, b₀]
        field_simp [hα₀.ne', hρ.ne']
      rw [hT]
      congr 2
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [p₀, n₀, b₀, a₀]
      rw [sop₂CNumerator_def, sop₂CDenominator_def]
      congr 2
      ring
    · refine (tendsto_asymp_small_branch_atTop (a₀ / (b₀ * lam₁)) (p₀ / (b₀ * lam₂))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      rw [asympSop₂C_def, ite_eq_left hlt]
      have hT : -thresholdT₂C α ρt rth₂ / lam₁ = -((a₀ / (b₀ * lam₁)) / ρt) := by
        rw [thresholdT₂C_def]
        dsimp only [a₀, b₀]
        field_simp [hα₀.ne', hρ.ne', hlam₁.ne']
      have hnum_eq : asympSop₂CNumerator α ρt rth₂ = p₀ * ρt := by
        rw [asympSop₂CNumerator_def]
        dsimp only [p₀]
        ring
      have hden_eq : asympSop₂CDenominator α ρt rth₂ * lam₂ = -(b₀ * lam₂ * ρt ^ 2) := by
        rw [asympSop₂CDenominator_def]
        dsimp only [b₀]
        ring
      have hE : -(asympSop₂CNumerator α ρt rth₂) / (asympSop₂CDenominator α ρt rth₂ * lam₂) =
          (p₀ / (b₀ * lam₂)) / ρt := by
        rw [hnum_eq, hden_eq, neg_div_neg_eq]
        field_simp [hρ.ne', hlam₂.ne', hb₀.ne']
      rw [hT, hE]
  · simp_rw [exactSop₂C_def, asympSop₂C_def, ite_eq_right hlt]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- High-SNR difference convergence for conventional decoding order $\mathbf{D}_1$ far user
$U_2$: $\lim_{\rho_t \to \infty} (s_{2[C]}(\rho_t) - \widehat{s}_{2[C]}(\rho_t)) = 0$. -/
theorem tendsto_exactSop₂C_sub_asympSop₂C_atTop {α lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 < rth₂) :
    Tendsto (fun ρt : ℝ ↦ exactSop₂C α ρt lam₁ lam₂ rth₂ - asympSop₂C α ρt lam₁ lam₂ rth₂)
      atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := exactSop₂C_and_asympSop₂C_tendsto hα₀ hα₁ hlam₁ hlam₂ hrth
  simpa using h1.sub h2

/-- High-SNR relative convergence for conventional decoding order $\mathbf{D}_1$ far user
$U_2$: $\lim_{\rho_t \to \infty} s_{2[C]}(\rho_t) / \widehat{s}_{2[C]}(\rho_t) = 1$. -/
theorem tendsto_exactSop₂C_div_asympSop₂C_atTop {α lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 < rth₂) :
    Tendsto (fun ρt : ℝ ↦ exactSop₂C α ρt lam₁ lam₂ rth₂ / asympSop₂C α ρt lam₁ lam₂ rth₂)
      atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := exactSop₂C_and_asympSop₂C_tendsto hα₀ hα₁ hlam₁ hlam₂ hrth
  simpa only [Pi.div_def, div_one] using h1.div h2 one_ne_zero

/-! ### Boundary Behavior at the Cutoff $\alpha = \alpha_{1b}$ -/

private lemma sop₁Denominator_at_alpha1b {β ρt rth₁ y : ℝ} (hβ₁ : β < 1) :
    sop₁Denominator (alpha1b β rth₁) β ρt rth₁ y =
      (alpha1b β rth₁ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - alpha1b β rth₁)) * ρt := by
  set α := alpha1b β rth₁
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have h_eq : ((2 : ℝ) ^ rth₁ - 1) * β = α * (1 - β) := by
    dsimp only [α]
    rw [alpha1b_def]
    field_simp [h1β.ne']
  rw [sop₁Denominator_def]
  calc
    α * ρt * ((1 - α) * y * ρt + 1) -
        ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y * ρt + 1) * β * (1 - α) * ρt -
        (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 * y
      = α * ρt * ((1 - α) * y * ρt + 1) -
        (((2 : ℝ) ^ rth₁ - 1) * β) * ((1 - α) * y * ρt + 1) * (1 - α) * ρt -
        ((((2 : ℝ) ^ rth₁ - 1) * β) + β) * α * (1 - α) * ρt ^ 2 * y := by
        ring
    _ = α * ρt * ((1 - α) * y * ρt + 1) -
        (α * (1 - β)) * ((1 - α) * y * ρt + 1) * (1 - α) * ρt -
        (α * (1 - β) + β) * α * (1 - α) * ρt ^ 2 * y := by
        rw [h_eq]
    _ = (α - α * (1 - β) * (1 - α)) * ρt := by ring
    _ = (α - (((2 : ℝ) ^ rth₁ - 1) * β) * (1 - α)) * ρt := by rw [h_eq]
    _ = (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) * ρt := by ring

/-- At the boundary power allocation $\alpha = \alpha_{1b}$ (`0 < β < 1`, `0 < rth₁`,
$\alpha_{1b} < 1$), the $\rho_t^2$ coefficient in $D_1$ vanishes and the exact near-user SOP
$s_1(\rho_t)$ converges as $\rho_t \to \infty$ to a positive ceiling strictly less than `1`. -/
theorem tendsto_exactSop₁_at_alpha1b_atTop {β lam₁ lam₂ rth₁ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 < rth₁) (hα₁ : alpha1b β rth₁ < 1) :
    Tendsto (fun ρt : ℝ ↦ exactSop₁ (alpha1b β rth₁) β ρt lam₁ lam₂ rth₁)
      atTop
      (𝓝 (1 - (1 / lam₂) / ((((2 : ℝ) ^ rth₁ - 1) * (1 - alpha1b β rth₁) +
          alpha1b β rth₁ * (2 : ℝ) ^ rth₁) /
        ((alpha1b β rth₁ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - alpha1b β rth₁)) * lam₁) +
        1 / lam₂))) := by
  set α := alpha1b β rth₁
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₁ := Real.one_lt_rpow (by norm_num) hrth
  have hpi1 : 0 < (2 : ℝ) ^ rth₁ - 1 := sub_pos.2 hpi
  have hα₀ : 0 < α := by
    dsimp only [α]
    rw [alpha1b_def]
    positivity
  have hnot1 : ¬ (alpha1a β rth₁ < α ∧ α < α) := fun h ↦ lt_irrefl α h.2
  let p₀ : ℝ := ((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁
  let n₀ : ℝ := (2 : ℝ) ^ rth₁ - 1
  let a₀ : ℝ := α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)
  have hp₀ : 0 < p₀ := by positivity
  have hn₀ : 0 < n₀ := hpi1
  have ha₀ : 0 < a₀ := by
    have h_eq : ((2 : ℝ) ^ rth₁ - 1) * β = α * (1 - β) := by
      dsimp only [α]
      rw [alpha1b_def]
      field_simp [h1β.ne']
    have ha_id : a₀ = α * (α + β * (1 - α)) := by
      dsimp only [a₀]
      rw [h_eq]
      ring
    rw [ha_id]
    positivity
  let r : ℝ := p₀ / (a₀ * lam₁) + 1 / lam₂
  have hr : 0 < r := by positivity
  have hint_tail : IntegrableOn (fun y : ℝ ↦ Real.exp (-(y / lam₂))) (Set.Ioi 0) := by
    have h := integrableOn_exp_sub_mul_Ioi (0 : ℝ) (inv_pos.2 hlam₂)
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    ring_nf
  have h_lim_int : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y)) = r⁻¹ := by
    have h1 : r * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y)) = 1 := by
      simpa using integral_exp_sub_mul_Ioi (0 : ℝ) hr
    calc
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y))
        = r⁻¹ * (r * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y))) := by field_simp [hr.ne']
      _ = r⁻¹ := by rw [h1, mul_one]
  have h_int_tendsto : Tendsto (fun ρt : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
      Real.exp (-(sop₁Numerator α ρt rth₁ y) / (sop₁Denominator α β ρt rth₁ y * lam₁) -
        y / lam₂))
      atTop (𝓝 r⁻¹) := by
    rw [← h_lim_int]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ Real.exp (-(y / lam₂))) ?_ ?_ hint_tail ?_
    · refine Eventually.of_forall fun ρt ↦ ?_
      have hmeas_f : Measurable (fun y : ℝ ↦ Real.exp (-(sop₁Numerator α ρt rth₁ y) /
          (sop₁Denominator α β ρt rth₁ y * lam₁) - y / lam₂)) := by
        simp_rw [sop₁Numerator_def, sop₁Denominator_def]
        fun_prop
      exact hmeas_f.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
      have hy0 : 0 < y := hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
        sop₁Denominator_at_alpha1b hβ₁]
      have hN_nonneg : 0 ≤ sop₁Numerator α ρt rth₁ y := by
        rw [sop₁Numerator_def]
        positivity
      have hdiv_nonneg : 0 ≤ sop₁Numerator α ρt rth₁ y / (a₀ * ρt * lam₁) :=
        div_nonneg hN_nonneg (by positivity)
      rw [neg_div]
      linarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y _ ↦ ?_)
      have hden_eq : ∀ ρt : ℝ, sop₁Denominator α β ρt rth₁ y = a₀ * ρt :=
        fun ρt ↦ sop₁Denominator_at_alpha1b hβ₁
      simp_rw [hden_eq]
      have h_arg_eq : ∀ᶠ ρt : ℝ in atTop,
          -(sop₁Numerator α ρt rth₁ y) / (a₀ * ρt * lam₁) - y / lam₂ =
          -((p₀ * y + n₀ / ρt) / (a₀ * lam₁) + y / lam₂) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
        rw [sop₁Numerator_def]
        dsimp only [p₀, n₀, a₀]
        field_simp [hρ.ne', ha₀.ne', hlam₁.ne', hlam₂.ne']
        ring
      have h_arg_lim : Tendsto (fun ρt : ℝ ↦
          -((p₀ * y + n₀ / ρt) / (a₀ * lam₁) + y / lam₂)) atTop (𝓝 (-(r * y))) := by
        have h1 : Tendsto (fun ρt : ℝ ↦ -((p₀ * y + n₀ / ρt) / (a₀ * lam₁) + y / lam₂))
            atTop (𝓝 (-((p₀ * y + 0) / (a₀ * lam₁) + y / lam₂))) := by
          refine Tendsto.neg (Tendsto.add (Tendsto.div_const
            ((tendsto_const_nhds (x := p₀ * y)).add
              ((tendsto_const_nhds (x := n₀)).div_atTop
                (tendsto_id : Tendsto id atTop atTop))) _) tendsto_const_nhds)
        convert h1 using 2
        dsimp only [r]
        ring
      exact (Real.continuous_exp.tendsto _ |>.comp h_arg_lim).congr'
        (EventuallyEq.symm (EventuallyEq.fun_comp h_arg_eq Real.exp))
  have h_sop_tendsto :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (h_int_tendsto.const_mul (1 / lam₂))
  have h_lim_eq : 1 - (1 / lam₂) * r⁻¹ = 1 - (1 / lam₂) / r := by
    rw [div_eq_mul_inv (1 / lam₂) r]
  rw [h_lim_eq] at h_sop_tendsto
  have h_target : 1 - (1 / lam₂) / r =
      1 - (1 / lam₂) / ((((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁) /
        ((α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) * lam₁) + 1 / lam₂) := rfl
  rw [h_target] at h_sop_tendsto
  refine h_sop_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt _
  rw [exactSop₁_def, ite_eq_right hnot1, ite_eq_left le_rfl]

/-- At the boundary power allocation $\alpha = \alpha_{2a}$ (`0 < β < 1`, `0 < rth₂`,
$0 < \alpha_{2a}$), the $\rho_t^2$ coefficient in $D_2$ vanishes and the exact far-user SOP
$s_2(\rho_t)$ converges as $\rho_t \to \infty$ to a positive ceiling strictly less than `1`. -/
theorem tendsto_exactSop₂_at_alpha2a_atTop {β lam₁ lam₂ rth₂ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 < rth₂) (hα₂ : 0 < alpha2a β rth₂) :
    Tendsto (fun ρt : ℝ ↦ exactSop₂ (alpha2a β rth₂) β ρt lam₁ lam₂ rth₂)
      atTop
      (𝓝 (1 - (1 / lam₁) / ((((2 : ℝ) ^ rth₂ - 1) * alpha2a β rth₂ +
          (1 - alpha2a β rth₂) * (2 : ℝ) ^ rth₂) /
        (((1 - alpha2a β rth₂) - ((2 : ℝ) ^ rth₂ - 1) * β * alpha2a β rth₂) * lam₂) +
        1 / lam₁))) := by
  have hsym : 1 - alpha2a β rth₂ = alpha1b β rth₂ := one_sub_alpha2a_eq hβ₁
  have hα₁ : alpha1b β rth₂ < 1 := by linarith
  have hlim := tendsto_exactSop₁_at_alpha1b_atTop hβ₀ hβ₁ hlam₂ hlam₁ hrth hα₁
  simp_rw [exactSop₂_eq_exactSop₁ hβ₀.le hβ₁ hrth.le, hsym]
  convert hlim using 2
  have hα2 : alpha2a β rth₂ = 1 - alpha1b β rth₂ := by linarith
  rw [hα2]

end Papers.arxiv_2308_08811
