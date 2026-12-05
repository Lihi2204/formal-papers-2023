module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini, "Secrecy Outage Probability
Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users", arXiv:2308.08811 (v1),
https://arxiv.org/abs/2308.08811v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08811/README.md. -/

public import Papers.arxiv_2308_08811.ChannelModel
public import PaperLib.Probability.Distributions.ExponentialThreshold

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact Secrecy Outage Probability Analysis for Downlink Untrusted NOMA

Formalization of Section IV.A of Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini,
*Secrecy Outage Probability Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users*,
`arXiv:2308.08811v1`:

- **Secrecy outage probability (SOP) and optimality of decoding order $\mathbf{D}_2$**:
  `Papers.arxiv_2308_08811.secrecyOutageProb₁`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₂`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₁_D₂_le`, and
  `Papers.arxiv_2308_08811.secrecyOutageProb₂_D₂_le`.
- **Threshold power allocation and channel cutoffs**:
  `Papers.arxiv_2308_08811.alpha1a`, `Papers.arxiv_2308_08811.alpha1b`,
  `Papers.arxiv_2308_08811.thresholdT₁`, `Papers.arxiv_2308_08811.alpha1a_lt_alpha1b`,
  `Papers.arxiv_2308_08811.alpha2a`, `Papers.arxiv_2308_08811.alpha2b`,
  `Papers.arxiv_2308_08811.thresholdT₂`, `Papers.arxiv_2308_08811.alpha2a_lt_alpha2b`,
  `Papers.arxiv_2308_08811.alpha1C`, `Papers.arxiv_2308_08811.thresholdT₁C`,
  `Papers.arxiv_2308_08811.alpha2C`, and `Papers.arxiv_2308_08811.thresholdT₂C`.
- **Closed-form analytical SOP expressions and PDF integral forms**:
  `Papers.arxiv_2308_08811.exactSop₁`, `Papers.arxiv_2308_08811.exactSop₁_def`,
  `Papers.arxiv_2308_08811.exactSop₁Pdf`, `Papers.arxiv_2308_08811.exactSop₁Pdf_def`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₁_D₂_eq`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₁_D₂_eq_pdf`,
  `Papers.arxiv_2308_08811.exactSop₂`, `Papers.arxiv_2308_08811.exactSop₂_def`,
  `Papers.arxiv_2308_08811.exactSop₂Pdf`, `Papers.arxiv_2308_08811.exactSop₂Pdf_def`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₂_D₂_eq`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₂_D₂_eq_pdf`,
  `Papers.arxiv_2308_08811.exactSop₁C`, `Papers.arxiv_2308_08811.exactSop₁C_def`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₁_D₁_eq`,
  `Papers.arxiv_2308_08811.exactSop₂C`, `Papers.arxiv_2308_08811.exactSop₂C_def`,
  `Papers.arxiv_2308_08811.secrecyOutageProb₂_D₁_eq`,
  `Papers.arxiv_2308_08811.one_sub_alpha2a_eq`, `Papers.arxiv_2308_08811.one_sub_alpha2b_eq`,
  and `Papers.arxiv_2308_08811.exactSop₂_eq_exactSop₁`.

## Source correspondence

- `R1.tex`: Section IV.A (`\label{sectionIV}`, `\eqref{so1}`,
  `\eqref{so2}`, `\eqref{so1_C}`, `\eqref{so2_C}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder

namespace Papers.arxiv_2308_08811

/-! ### Secrecy Outage Probability and Optimality of $\mathbf{D}_2$ -/

/-- Secrecy outage probability $s_1 = \Pr\{R_{s1} < R_{s1}^{th}\}$ for near user $U_1$ under
decoding matrix `D`, power allocation `α`, RI factor `β`, transmit SNR `ρt`, threshold rate
`rth₁`, and instantaneous channel power gains `g₁, g₂ : Ω → ℝ`. -/
def secrecyOutageProb₁ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt rth₁ : ℝ) (g₁ g₂ : Ω → ℝ) : ℝ :=
  P.real {ω | secrecyRate₁ D α β ρt (g₁ ω) (g₂ ω) < rth₁}

@[simp]
theorem secrecyOutageProb₁_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt rth₁ : ℝ) (g₁ g₂ : Ω → ℝ) :
    secrecyOutageProb₁ P D α β ρt rth₁ g₁ g₂ =
      P.real {ω | secrecyRate₁ D α β ρt (g₁ ω) (g₂ ω) < rth₁} :=
  rfl

/-- Secrecy outage probability $s_2 = \Pr\{R_{s2} < R_{s2}^{th}\}$ for far user $U_2$ under
decoding matrix `D`, power allocation `α`, RI factor `β`, transmit SNR `ρt`, threshold rate
`rth₂`, and instantaneous channel power gains `g₁, g₂ : Ω → ℝ`. -/
def secrecyOutageProb₂ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt rth₂ : ℝ) (g₁ g₂ : Ω → ℝ) : ℝ :=
  P.real {ω | secrecyRate₂ D α β ρt (g₁ ω) (g₂ ω) < rth₂}

@[simp]
theorem secrecyOutageProb₂_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt rth₂ : ℝ) (g₁ g₂ : Ω → ℝ) :
    secrecyOutageProb₂ P D α β ρt rth₂ g₁ g₂ =
      P.real {ω | secrecyRate₂ D α β ρt (g₁ ω) (g₂ ω) < rth₂} :=
  rfl

/-- Decoding order $\mathbf{D}_2$ minimizes near-user SOP $s_1$ among all $2 \times 2$ decoding
matrices `D` whenever `0 ≤ α ≤ 1`, `0 ≤ β ≤ 1`, `0 < ρt`, and `0 ≤ g₁ ω, g₂ ω`. -/
theorem secrecyOutageProb₁_D₂_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : Matrix (Fin 2) (Fin 2) (Fin 2)) {α β ρt rth₁ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hρ : 0 < ρt)
    {g₁ g₂ : Ω → ℝ} (hg₁ : ∀ ω, 0 ≤ g₁ ω) (hg₂ : ∀ ω, 0 ≤ g₂ ω) :
    secrecyOutageProb₁ P DecodingOrder.D₂.toMatrix α β ρt rth₁ g₁ g₂ ≤
      secrecyOutageProb₁ P D α β ρt rth₁ g₁ g₂ := by
  rw [secrecyOutageProb₁_def, secrecyOutageProb₁_def]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt
    (secrecyRate₁_le_D₂ D hα₀ hα₁ hβ₀ hβ₁ hρ (hg₁ ω) (hg₂ ω)) hω

/-- Decoding order $\mathbf{D}_2$ minimizes far-user SOP $s_2$ among all $2 \times 2$ decoding
matrices `D` whenever `0 ≤ α ≤ 1`, `0 ≤ β ≤ 1`, `0 < ρt`, and `0 ≤ g₁ ω, g₂ ω`. -/
theorem secrecyOutageProb₂_D₂_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : Matrix (Fin 2) (Fin 2) (Fin 2)) {α β ρt rth₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hρ : 0 < ρt)
    {g₁ g₂ : Ω → ℝ} (hg₁ : ∀ ω, 0 ≤ g₁ ω) (hg₂ : ∀ ω, 0 ≤ g₂ ω) :
    secrecyOutageProb₂ P DecodingOrder.D₂.toMatrix α β ρt rth₂ g₁ g₂ ≤
      secrecyOutageProb₂ P D α β ρt rth₂ g₁ g₂ := by
  rw [secrecyOutageProb₂_def, secrecyOutageProb₂_def]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt
    (secrecyRate₂_le_D₂ D hα₀ hα₁ hβ₀ hβ₁ hρ (hg₁ ω) (hg₂ ω)) hω

/-! ### Power Allocation Cutoffs and Channel Integration Thresholds -/

/-- Near-user lower PA cutoff $\alpha_{1a} = \frac{\beta(\Pi_1 - 1)}{1 + \beta(\Pi_1 - 1)}$
with $\Pi_1 = 2^{R_{s1}^{th}}$. -/
def alpha1a (β rth₁ : ℝ) : ℝ :=
  (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 + β * ((2 : ℝ) ^ rth₁ - 1))

@[simp]
theorem alpha1a_def (β rth₁ : ℝ) :
    alpha1a β rth₁ = (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 + β * ((2 : ℝ) ^ rth₁ - 1)) := rfl

/-- Near-user upper PA cutoff $\alpha_{1b} = \frac{\beta(\Pi_1 - 1)}{1 - \beta}$
with $\Pi_1 = 2^{R_{s1}^{th}}$. -/
def alpha1b (β rth₁ : ℝ) : ℝ :=
  (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 - β)

@[simp]
theorem alpha1b_def (β rth₁ : ℝ) :
    alpha1b β rth₁ = (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 - β) := rfl

/-- Strict ordering $\alpha_{1a} < \alpha_{1b}$ whenever `0 < β < 1` and `0 < rth₁`. -/
theorem alpha1a_lt_alpha1b {β rth₁ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hrth : 0 < rth₁) :
    alpha1a β rth₁ < alpha1b β rth₁ := by
  rw [alpha1a_def, alpha1b_def, ← sub_pos]
  have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₁ := Real.one_lt_rpow (by norm_num) hrth
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₁ - 1) := by positivity
  have h_eq : (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 - β) -
      (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 + β * ((2 : ℝ) ^ rth₁ - 1)) =
      (β ^ 2 * (2 : ℝ) ^ rth₁ * ((2 : ℝ) ^ rth₁ - 1)) /
        ((1 - β) * (1 + β * ((2 : ℝ) ^ rth₁ - 1))) := by
    field_simp [h1β.ne', hden.ne']
    ring
  rw [h_eq]
  have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₁ := by positivity
  have hpi1 : 0 < (2 : ℝ) ^ rth₁ - 1 := sub_pos.2 hpi
  positivity

/-- Far-user lower PA cutoff $\alpha_{2a} = \frac{1 - \Pi_2 \beta}{1 - \beta}$
with $\Pi_2 = 2^{R_{s2}^{th}}$. -/
def alpha2a (β rth₂ : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ rth₂ * β) / (1 - β)

@[simp]
theorem alpha2a_def (β rth₂ : ℝ) :
    alpha2a β rth₂ = (1 - (2 : ℝ) ^ rth₂ * β) / (1 - β) := rfl

/-- Far-user upper PA cutoff $\alpha_{2b} = \frac{1}{1 + \beta(\Pi_2 - 1)}$
with $\Pi_2 = 2^{R_{s2}^{th}}$. -/
def alpha2b (β rth₂ : ℝ) : ℝ :=
  1 / (1 + β * ((2 : ℝ) ^ rth₂ - 1))

@[simp]
theorem alpha2b_def (β rth₂ : ℝ) :
    alpha2b β rth₂ = 1 / (1 + β * ((2 : ℝ) ^ rth₂ - 1)) := rfl

/-- Strict ordering $\alpha_{2a} < \alpha_{2b}$ whenever `0 < β < 1` and `0 < rth₂`. -/
theorem alpha2a_lt_alpha2b {β rth₂ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hrth : 0 < rth₂) :
    alpha2a β rth₂ < alpha2b β rth₂ := by
  rw [alpha2a_def, alpha2b_def, ← sub_pos]
  have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₂ := Real.one_lt_rpow (by norm_num) hrth
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₂ - 1) := by positivity
  have h_eq : 1 / (1 + β * ((2 : ℝ) ^ rth₂ - 1)) - (1 - (2 : ℝ) ^ rth₂ * β) / (1 - β) =
      (β ^ 2 * (2 : ℝ) ^ rth₂ * ((2 : ℝ) ^ rth₂ - 1)) /
        ((1 - β) * (1 + β * ((2 : ℝ) ^ rth₂ - 1))) := by
    field_simp [h1β.ne', hden.ne']
    ring
  rw [h_eq]
  have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₂ := by positivity
  have hpi1 : 0 < (2 : ℝ) ^ rth₂ - 1 := sub_pos.2 hpi
  positivity

/-- Near-user upper integration limit $T_1$ in \eqref{so1}. -/
def thresholdT₁ (α β ρt rth₁ : ℝ) : ℝ :=
  (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) /
    ((1 - α) * ρt * (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α))

@[simp]
theorem thresholdT₁_def (α β ρt rth₁ : ℝ) :
    thresholdT₁ α β ρt rth₁ =
      (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) /
        ((1 - α) * ρt * (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α)) :=
  rfl

/-- Far-user upper integration limit $T_2$ in \eqref{so2}. -/
def thresholdT₂ (α β ρt rth₂ : ℝ) : ℝ :=
  ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α) /
    (α * ρt * (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α)))

@[simp]
theorem thresholdT₂_def (α β ρt rth₂ : ℝ) :
    thresholdT₂ α β ρt rth₂ =
      ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α) /
        (α * ρt * (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α))) :=
  rfl

/-- Conventional decoding order $\mathbf{D}_1$ near-user PA cutoff $\alpha_{1[C]}$. -/
def alpha1C (β rth₁ : ℝ) : ℝ :=
  (((2 : ℝ) ^ rth₁ - 1) * β) / (1 + β * ((2 : ℝ) ^ rth₁ - 1))

@[simp]
theorem alpha1C_def (β rth₁ : ℝ) :
    alpha1C β rth₁ = (((2 : ℝ) ^ rth₁ - 1) * β) / (1 + β * ((2 : ℝ) ^ rth₁ - 1)) := rfl

/-- Conventional decoding order $\mathbf{D}_1$ near-user upper integration limit $T_{1[C]}$. -/
def thresholdT₁C (α β ρt rth₁ : ℝ) : ℝ :=
  (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) /
    ((1 - α) * ρt * β * (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * ((2 : ℝ) ^ rth₁ - 1)))

@[simp]
theorem thresholdT₁C_def (α β ρt rth₁ : ℝ) :
    thresholdT₁C α β ρt rth₁ =
      (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) /
        ((1 - α) * ρt * β *
          (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * ((2 : ℝ) ^ rth₁ - 1))) :=
  rfl

/-- Conventional decoding order $\mathbf{D}_1$ far-user PA cutoff $\alpha_{2[C]} = 1 / \Pi_2$. -/
def alpha2C (rth₂ : ℝ) : ℝ :=
  1 / (2 : ℝ) ^ rth₂

@[simp]
theorem alpha2C_def (rth₂ : ℝ) :
    alpha2C rth₂ = 1 / (2 : ℝ) ^ rth₂ := rfl

/-- Conventional decoding order $\mathbf{D}_1$ far-user upper integration limit $T_{2[C]}$. -/
def thresholdT₂C (α ρt rth₂ : ℝ) : ℝ :=
  ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * α) /
    (α * ρt * (((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * ((2 : ℝ) ^ rth₂ - 1)))

@[simp]
theorem thresholdT₂C_def (α ρt rth₂ : ℝ) :
    thresholdT₂C α ρt rth₂ =
      ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * α) /
        (α * ρt * (((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * ((2 : ℝ) ^ rth₂ - 1))) :=
  rfl

/-! ### Exact Closed-Form SOP Expressions (\eqref{so1}–\eqref{so2_C}) -/

/-- Numerator $N_1(y_1)$ in \eqref{so1}. -/
def sop₁Numerator (α ρt rth₁ y₁ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y₁ * ρt + 1) + α * y₁ * ρt * (2 : ℝ) ^ rth₁

@[simp]
theorem sop₁Numerator_def (α ρt rth₁ y₁ : ℝ) :
    sop₁Numerator α ρt rth₁ y₁ =
      ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y₁ * ρt + 1) + α * y₁ * ρt * (2 : ℝ) ^ rth₁ :=
  rfl

/-- Denominator factor $D_1(y_1)$ in \eqref{so1}. -/
def sop₁Denominator (α β ρt rth₁ y₁ : ℝ) : ℝ :=
  α * ρt * ((1 - α) * y₁ * ρt + 1) -
    ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y₁ * ρt + 1) * β * (1 - α) * ρt -
    (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 * y₁

@[simp]
theorem sop₁Denominator_def (α β ρt rth₁ y₁ : ℝ) :
    sop₁Denominator α β ρt rth₁ y₁ =
      α * ρt * ((1 - α) * y₁ * ρt + 1) -
        ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y₁ * ρt + 1) * β * (1 - α) * ρt -
        (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 * y₁ :=
  rfl

/-- Closed-form near-user SOP $s_1$ under decoding order $\mathbf{D}_2$ in \eqref{so1}. -/
def exactSop₁ (α β ρt lam₁ lam₂ rth₁ : ℝ) : ℝ :=
  if alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ then
    1 - (1 / lam₂) * ∫ y₁ in (0 : ℝ)..(thresholdT₁ α β ρt rth₁),
      Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
        y₁ / lam₂)
  else if alpha1b β rth₁ ≤ α then
    1 - (1 / lam₂) * ∫ y₁ in Set.Ioi (0 : ℝ),
      Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
        y₁ / lam₂)
  else 1

theorem exactSop₁_def (α β ρt lam₁ lam₂ rth₁ : ℝ) :
    exactSop₁ α β ρt lam₁ lam₂ rth₁ =
      if alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ then
        1 - (1 / lam₂) * ∫ y₁ in (0 : ℝ)..(thresholdT₁ α β ρt rth₁),
          Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
            y₁ / lam₂)
      else if alpha1b β rth₁ ≤ α then
        1 - (1 / lam₂) * ∫ y₁ in Set.Ioi (0 : ℝ),
          Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
            y₁ / lam₂)
      else 1 :=
  rfl

/-- Two-integral PDF form of near-user SOP $s_1$ under $\mathbf{D}_2$ in \eqref{so1}. -/
def exactSop₁Pdf (α β ρt lam₁ lam₂ rth₁ : ℝ) : ℝ :=
  if alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ then
    (∫ y₁ in (0 : ℝ)..(thresholdT₁ α β ρt rth₁),
      (1 - Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁))) *
        ((1 / lam₂) * Real.exp (-(y₁ / lam₂)))) +
    ∫ y₁ in Set.Ioi (thresholdT₁ α β ρt rth₁), (1 / lam₂) * Real.exp (-(y₁ / lam₂))
  else if alpha1b β rth₁ ≤ α then
    ∫ y₁ in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁))) *
        ((1 / lam₂) * Real.exp (-(y₁ / lam₂)))
  else
    ∫ y₁ in Set.Ioi (0 : ℝ), (1 / lam₂) * Real.exp (-(y₁ / lam₂))

theorem exactSop₁Pdf_def (α β ρt lam₁ lam₂ rth₁ : ℝ) :
    exactSop₁Pdf α β ρt lam₁ lam₂ rth₁ =
      if alpha1a β rth₁ < α ∧ α < alpha1b β rth₁ then
        (∫ y₁ in (0 : ℝ)..(thresholdT₁ α β ρt rth₁),
          (1 - Real.exp (-(sop₁Numerator α ρt rth₁ y₁) /
            (sop₁Denominator α β ρt rth₁ y₁ * lam₁))) *
            ((1 / lam₂) * Real.exp (-(y₁ / lam₂)))) +
        ∫ y₁ in Set.Ioi (thresholdT₁ α β ρt rth₁), (1 / lam₂) * Real.exp (-(y₁ / lam₂))
      else if alpha1b β rth₁ ≤ α then
        ∫ y₁ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(sop₁Numerator α ρt rth₁ y₁) /
            (sop₁Denominator α β ρt rth₁ y₁ * lam₁))) *
            ((1 / lam₂) * Real.exp (-(y₁ / lam₂)))
      else
        ∫ y₁ in Set.Ioi (0 : ℝ), (1 / lam₂) * Real.exp (-(y₁ / lam₂)) :=
  rfl

/-- Numerator $N_2(y_2)$ in \eqref{so2}. -/
def sop₂Numerator (α ρt rth₂ y₂ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) + (1 - α) * y₂ * ρt * (2 : ℝ) ^ rth₂

@[simp]
theorem sop₂Numerator_def (α ρt rth₂ y₂ : ℝ) :
    sop₂Numerator α ρt rth₂ y₂ =
      ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) + (1 - α) * y₂ * ρt * (2 : ℝ) ^ rth₂ :=
  rfl

/-- Denominator factor $D_2(y_2)$ in \eqref{so2}. -/
def sop₂Denominator (α β ρt rth₂ y₂ : ℝ) : ℝ :=
  (1 - α) * ρt * (α * y₂ * ρt + 1) -
    ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) * β * α * ρt -
    (2 : ℝ) ^ rth₂ * β * α * (1 - α) * ρt ^ 2 * y₂

@[simp]
theorem sop₂Denominator_def (α β ρt rth₂ y₂ : ℝ) :
    sop₂Denominator α β ρt rth₂ y₂ =
      (1 - α) * ρt * (α * y₂ * ρt + 1) -
        ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) * β * α * ρt -
        (2 : ℝ) ^ rth₂ * β * α * (1 - α) * ρt ^ 2 * y₂ :=
  rfl

/-- Closed-form far-user SOP $s_2$ under decoding order $\mathbf{D}_2$ in \eqref{so2}. -/
def exactSop₂ (α β ρt lam₁ lam₂ rth₂ : ℝ) : ℝ :=
  if alpha2a β rth₂ < α ∧ α < alpha2b β rth₂ then
    1 - (1 / lam₁) * ∫ y₂ in (0 : ℝ)..(thresholdT₂ α β ρt rth₂),
      Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂) -
        y₂ / lam₁)
  else if α ≤ alpha2a β rth₂ then
    1 - (1 / lam₁) * ∫ y₂ in Set.Ioi (0 : ℝ),
      Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂) -
        y₂ / lam₁)
  else 1

theorem exactSop₂_def (α β ρt lam₁ lam₂ rth₂ : ℝ) :
    exactSop₂ α β ρt lam₁ lam₂ rth₂ =
      if alpha2a β rth₂ < α ∧ α < alpha2b β rth₂ then
        1 - (1 / lam₁) * ∫ y₂ in (0 : ℝ)..(thresholdT₂ α β ρt rth₂),
          Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂) -
            y₂ / lam₁)
      else if α ≤ alpha2a β rth₂ then
        1 - (1 / lam₁) * ∫ y₂ in Set.Ioi (0 : ℝ),
          Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂) -
            y₂ / lam₁)
      else 1 :=
  rfl

/-- Two-integral PDF form of far-user SOP $s_2$ under $\mathbf{D}_2$ in \eqref{so2}. -/
def exactSop₂Pdf (α β ρt lam₁ lam₂ rth₂ : ℝ) : ℝ :=
  if alpha2a β rth₂ < α ∧ α < alpha2b β rth₂ then
    (∫ y₂ in (0 : ℝ)..(thresholdT₂ α β ρt rth₂),
      (1 - Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂))) *
        ((1 / lam₁) * Real.exp (-(y₂ / lam₁)))) +
    ∫ y₂ in Set.Ioi (thresholdT₂ α β ρt rth₂), (1 / lam₁) * Real.exp (-(y₂ / lam₁))
  else if α ≤ alpha2a β rth₂ then
    ∫ y₂ in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂))) *
        ((1 / lam₁) * Real.exp (-(y₂ / lam₁)))
  else
    ∫ y₂ in Set.Ioi (0 : ℝ), (1 / lam₁) * Real.exp (-(y₂ / lam₁))

theorem exactSop₂Pdf_def (α β ρt lam₁ lam₂ rth₂ : ℝ) :
    exactSop₂Pdf α β ρt lam₁ lam₂ rth₂ =
      if alpha2a β rth₂ < α ∧ α < alpha2b β rth₂ then
        (∫ y₂ in (0 : ℝ)..(thresholdT₂ α β ρt rth₂),
          (1 - Real.exp (-(sop₂Numerator α ρt rth₂ y₂) /
            (sop₂Denominator α β ρt rth₂ y₂ * lam₂))) *
            ((1 / lam₁) * Real.exp (-(y₂ / lam₁)))) +
        ∫ y₂ in Set.Ioi (thresholdT₂ α β ρt rth₂), (1 / lam₁) * Real.exp (-(y₂ / lam₁))
      else if α ≤ alpha2a β rth₂ then
        ∫ y₂ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(sop₂Numerator α ρt rth₂ y₂) /
            (sop₂Denominator α β ρt rth₂ y₂ * lam₂))) *
            ((1 / lam₁) * Real.exp (-(y₂ / lam₁)))
      else
        ∫ y₂ in Set.Ioi (0 : ℝ), (1 / lam₁) * Real.exp (-(y₂ / lam₁)) :=
  rfl

/-- Numerator $N_{1[C]}(y_1)$ in \eqref{so1_C}. -/
def sop₁CNumerator (α β ρt rth₁ y₁ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * y₁ * ρt + 1) + α * y₁ * ρt * (2 : ℝ) ^ rth₁

@[simp]
theorem sop₁CNumerator_def (α β ρt rth₁ y₁ : ℝ) :
    sop₁CNumerator α β ρt rth₁ y₁ =
      ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * y₁ * ρt + 1) + α * y₁ * ρt * (2 : ℝ) ^ rth₁ :=
  rfl

/-- Denominator factor $D_{1[C]}(y_1)$ in \eqref{so1_C}. -/
def sop₁CDenominator (α β ρt rth₁ y₁ : ℝ) : ℝ :=
  α * ρt * (β * (1 - α) * y₁ * ρt + 1) -
    ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * y₁ * ρt + 1) * β * (1 - α) * ρt -
    (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 * y₁

@[simp]
theorem sop₁CDenominator_def (α β ρt rth₁ y₁ : ℝ) :
    sop₁CDenominator α β ρt rth₁ y₁ =
      α * ρt * (β * (1 - α) * y₁ * ρt + 1) -
        ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * y₁ * ρt + 1) * β * (1 - α) * ρt -
        (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 * y₁ :=
  rfl

/-- Closed-form near-user SOP $s_{1[C]}$ under conventional decoding order $\mathbf{D}_1$ in
\eqref{so1_C}. -/
def exactSop₁C (α β ρt lam₁ lam₂ rth₁ : ℝ) : ℝ :=
  if alpha1C β rth₁ < α then
    1 - (1 / lam₂) * ∫ y₁ in (0 : ℝ)..(thresholdT₁C α β ρt rth₁),
      Real.exp (-(sop₁CNumerator α β ρt rth₁ y₁) / (sop₁CDenominator α β ρt rth₁ y₁ * lam₁) -
        y₁ / lam₂)
  else 1

theorem exactSop₁C_def (α β ρt lam₁ lam₂ rth₁ : ℝ) :
    exactSop₁C α β ρt lam₁ lam₂ rth₁ =
      if alpha1C β rth₁ < α then
        1 - (1 / lam₂) * ∫ y₁ in (0 : ℝ)..(thresholdT₁C α β ρt rth₁),
          Real.exp (-(sop₁CNumerator α β ρt rth₁ y₁) / (sop₁CDenominator α β ρt rth₁ y₁ * lam₁) -
            y₁ / lam₂)
      else 1 :=
  rfl

/-- Numerator $N_{2[C]}(y_2)$ in \eqref{so2_C}. -/
def sop₂CNumerator (α ρt rth₂ y₂ : ℝ) : ℝ :=
  ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) + (1 - α) * y₂ * ρt * (2 : ℝ) ^ rth₂

@[simp]
theorem sop₂CNumerator_def (α ρt rth₂ y₂ : ℝ) :
    sop₂CNumerator α ρt rth₂ y₂ =
      ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) + (1 - α) * y₂ * ρt * (2 : ℝ) ^ rth₂ :=
  rfl

/-- Denominator factor $D_{2[C]}(y_2)$ in \eqref{so2_C}. -/
def sop₂CDenominator (α ρt rth₂ y₂ : ℝ) : ℝ :=
  (1 - α) * ρt * (α * y₂ * ρt + 1) -
    ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) * α * ρt -
    (2 : ℝ) ^ rth₂ * α * (1 - α) * ρt ^ 2 * y₂

@[simp]
theorem sop₂CDenominator_def (α ρt rth₂ y₂ : ℝ) :
    sop₂CDenominator α ρt rth₂ y₂ =
      (1 - α) * ρt * (α * y₂ * ρt + 1) -
        ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) * α * ρt -
        (2 : ℝ) ^ rth₂ * α * (1 - α) * ρt ^ 2 * y₂ :=
  rfl

/-- Closed-form far-user SOP $s_{2[C]}$ under conventional decoding order $\mathbf{D}_1$ in
\eqref{so2_C}. -/
def exactSop₂C (α ρt lam₁ lam₂ rth₂ : ℝ) : ℝ :=
  if α < alpha2C rth₂ then
    1 - (1 / lam₁) * ∫ y₂ in (0 : ℝ)..(thresholdT₂C α ρt rth₂),
      Real.exp (-(sop₂CNumerator α ρt rth₂ y₂) / (sop₂CDenominator α ρt rth₂ y₂ * lam₂) -
        y₂ / lam₁)
  else 1

theorem exactSop₂C_def (α ρt lam₁ lam₂ rth₂ : ℝ) :
    exactSop₂C α ρt lam₁ lam₂ rth₂ =
      if α < alpha2C rth₂ then
        1 - (1 / lam₁) * ∫ y₂ in (0 : ℝ)..(thresholdT₂C α ρt rth₂),
          Real.exp (-(sop₂CNumerator α ρt rth₂ y₂) / (sop₂CDenominator α ρt rth₂ y₂ * lam₂) -
            y₂ / lam₁)
      else 1 :=
  rfl

/-! ### Private Algebraic and Measure-Reduction Helpers -/

private lemma indepFun_normSq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₁ h₂ : Ω → ℂ} (hind : IndepFun h₁ h₂ P) :
    IndepFun (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) P :=
  hind.comp (continuous_norm.measurable.pow_const 2) (continuous_norm.measurable.pow_const 2)

private lemma exp_arg_eq {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (N D y : ℝ) :
    -(lam₁⁻¹ * (N / D)) - lam₂⁻¹ * y = -N / (D * lam₁) - y / lam₂ := by
  field_simp [hlam₁.ne', hlam₂.ne']

private lemma exp_tail_eq (lam y : ℝ) :
    lam⁻¹ * Real.exp (-(lam⁻¹ * y)) = (1 / lam) * Real.exp (-(y / lam)) := by
  rw [one_div, mul_comm lam⁻¹ y, div_eq_mul_inv y lam]

private lemma one_mul_exp_tail_eq (lam y : ℝ) :
    1 * (lam⁻¹ * Real.exp (-(lam⁻¹ * y))) = (1 / lam) * Real.exp (-(y / lam)) := by
  rw [one_mul, exp_tail_eq lam y]

private lemma pdf_factor_eq (lam₁ lam₂ N D y : ℝ) :
    (1 - Real.exp (-(lam₁⁻¹ * (N / D)))) * (lam₂⁻¹ * Real.exp (-(lam₂⁻¹ * y))) =
      (1 - Real.exp (-N / (D * lam₁))) * ((1 / lam₂) * Real.exp (-(y / lam₂))) := by
  rw [exp_tail_eq lam₂ y]
  congr 3
  ring

private lemma sop₁_pos_numerator {α ρt rth₁ y₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρt) (hrth : 0 ≤ rth₁) (hy : 0 < y₁) :
    0 < sop₁Numerator α ρt rth₁ y₁ := by
  rw [sop₁Numerator_def]
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
  have h1 : 0 ≤ ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y₁ * ρt + 1) := by positivity
  have h2 : 0 < α * y₁ * ρt * (2 : ℝ) ^ rth₁ := by positivity
  linarith

private lemma sop₂_pos_numerator {α ρt rth₂ y₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρt) (hrth : 0 ≤ rth₂) (hy : 0 < y₂) :
    0 < sop₂Numerator α ρt rth₂ y₂ := by
  rw [sop₂Numerator_def]
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₂ := Real.one_le_rpow (by norm_num) hrth
  have h1 : 0 ≤ ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) := by positivity
  have h2 : 0 < (1 - α) * y₂ * ρt * (2 : ℝ) ^ rth₂ := by positivity
  linarith

private lemma sop₁C_pos_numerator {α β ρt rth₁ y₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hρ : 0 < ρt) (hrth : 0 ≤ rth₁) (hy : 0 < y₁) :
    0 < sop₁CNumerator α β ρt rth₁ y₁ := by
  rw [sop₁CNumerator_def]
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
  have h1 : 0 ≤ ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * y₁ * ρt + 1) := by positivity
  have h2 : 0 < α * y₁ * ρt * (2 : ℝ) ^ rth₁ := by positivity
  linarith

private lemma sop₁_a_pos_iff {α β ρt rth₁ : ℝ}
    (hβ₀ : 0 ≤ β) (hρ : 0 < ρt) (hrth : 0 ≤ rth₁) :
    0 < ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) ↔ alpha1a β rth₁ < α := by
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
  have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₁ - 1) := by positivity
  rw [alpha1a_def, div_lt_iff₀ hden]
  have h_id : ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) =
      ρt * (α * (1 + β * ((2 : ℝ) ^ rth₁ - 1)) - β * ((2 : ℝ) ^ rth₁ - 1)) := by
    ring
  rw [h_id, mul_pos_iff_of_pos_left hρ, sub_pos]

private lemma sop₁_b_pos_iff {α β ρt rth₁ : ℝ}
    (hα₁ : α < 1) (hβ₁ : β < 1) (hρ : 0 < ρt) :
    0 < (1 - α) * ρt ^ 2 * (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α) ↔
      α < alpha1b β rth₁ := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hpos : 0 < (1 - α) * ρt ^ 2 := by positivity
  rw [alpha1b_def, lt_div_iff₀ h1β]
  have h_id : (1 - α) * ρt ^ 2 *
      (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α) =
      ((1 - α) * ρt ^ 2) * (β * ((2 : ℝ) ^ rth₁ - 1) - α * (1 - β)) := by
    ring
  rw [h_id, mul_pos_iff_of_pos_left hpos, sub_pos]

private lemma sop₂_a_pos_iff {α β ρt rth₂ : ℝ}
    (hβ₀ : 0 ≤ β) (hρ : 0 < ρt) (hrth : 0 ≤ rth₂) :
    0 < ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α) ↔ α < alpha2b β rth₂ := by
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₂ := Real.one_le_rpow (by norm_num) hrth
  have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₂ - 1) := by positivity
  rw [alpha2b_def, lt_div_iff₀ hden]
  have h_id : ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α) =
      ρt * (1 - α * (1 + β * ((2 : ℝ) ^ rth₂ - 1))) := by
    ring
  rw [h_id, mul_pos_iff_of_pos_left hρ, sub_pos]

private lemma sop₂_b_pos_iff {α β ρt rth₂ : ℝ}
    (hα₀ : 0 < α) (hβ₁ : β < 1) (hρ : 0 < ρt) :
    0 < α * ρt ^ 2 * (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α)) ↔
      alpha2a β rth₂ < α := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hpos : 0 < α * ρt ^ 2 := by positivity
  rw [alpha2a_def, div_lt_iff₀ h1β]
  have h_id : α * ρt ^ 2 *
      (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α)) =
      (α * ρt ^ 2) * (α * (1 - β) - (1 - (2 : ℝ) ^ rth₂ * β)) := by
    ring
  rw [h_id, mul_pos_iff_of_pos_left hpos, sub_pos]

@[fun_prop]
private lemma measurable_sop₁Numerator (α ρt rth₁ : ℝ) :
    Measurable (sop₁Numerator α ρt rth₁) := by
  change Measurable (fun y₁ ↦
    ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y₁ * ρt + 1) + α * y₁ * ρt * (2 : ℝ) ^ rth₁)
  fun_prop

@[fun_prop]
private lemma measurable_sop₂Numerator (α ρt rth₂ : ℝ) :
    Measurable (sop₂Numerator α ρt rth₂) := by
  change Measurable (fun y₂ ↦
    ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) + (1 - α) * y₂ * ρt * (2 : ℝ) ^ rth₂)
  fun_prop

@[fun_prop]
private lemma measurable_sop₁CNumerator (α β ρt rth₁ : ℝ) :
    Measurable (sop₁CNumerator α β ρt rth₁) := by
  change Measurable (fun y₁ ↦
    ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * y₁ * ρt + 1) + α * y₁ * ρt * (2 : ℝ) ^ rth₁)
  fun_prop

@[fun_prop]
private lemma measurable_sop₂CNumerator (α ρt rth₂ : ℝ) :
    Measurable (sop₂CNumerator α ρt rth₂) := by
  change Measurable (fun y₂ ↦
    ((2 : ℝ) ^ rth₂ - 1) * (α * y₂ * ρt + 1) + (1 - α) * y₂ * ρt * (2 : ℝ) ^ rth₂)
  fun_prop

private lemma sop₁_branch_signs {α β ρt rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hrth : 0 ≤ rth₁) (h2 : alpha1b β rth₁ ≤ α) :
    0 < ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) ∧
      (1 - α) * ρt ^ 2 *
        (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α) ≤ 0 := by
  refine ⟨?_, not_lt.1 (fun h ↦ not_le.2 ((sop₁_b_pos_iff hα₁ hβ₁ hρ).1 h) h2)⟩
  rw [sop₁_a_pos_iff hβ₀ hρ hrth]
  by_cases hzero : β * ((2 : ℝ) ^ rth₁ - 1) = 0
  · rw [alpha1a_def, hzero, zero_div]
    exact hα₀
  · have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
    have hpos : 0 < β * ((2 : ℝ) ^ rth₁ - 1) :=
      lt_of_le_of_ne (mul_nonneg hβ₀ (sub_nonneg.2 hpi)) (Ne.symm hzero)
    have h1β : 0 < 1 - β := sub_pos.2 hβ₁
    have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₁ - 1) := by positivity
    have halt : alpha1a β rth₁ < alpha1b β rth₁ := by
      rw [alpha1a_def, alpha1b_def, ← sub_pos]
      have h_eq : (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 - β) -
          (β * ((2 : ℝ) ^ rth₁ - 1)) / (1 + β * ((2 : ℝ) ^ rth₁ - 1)) =
          ((β * ((2 : ℝ) ^ rth₁ - 1)) * (β * (2 : ℝ) ^ rth₁)) /
            ((1 - β) * (1 + β * ((2 : ℝ) ^ rth₁ - 1))) := by
        field_simp [h1β.ne', hden.ne']
        ring
      rw [h_eq]
      have hβpos : 0 < β := pos_of_mul_pos_left hpos (sub_nonneg.2 hpi)
      have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₁ := by positivity
      positivity
    exact lt_of_lt_of_le halt h2

private lemma sop₂_branch_signs {α β ρt rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hrth : 0 ≤ rth₂) (h2 : α ≤ alpha2a β rth₂) :
    0 < ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α) ∧
      α * ρt ^ 2 *
        (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α)) ≤ 0 := by
  refine ⟨?_, not_lt.1 (fun h ↦ not_lt.2 h2 ((sop₂_b_pos_iff hα₀ hβ₁ hρ).1 h))⟩
  rw [sop₂_a_pos_iff hβ₀ hρ hrth]
  by_cases hzero : β * ((2 : ℝ) ^ rth₂ - 1) = 0
  · rw [alpha2b_def, hzero, add_zero, div_one]
    exact hα₁
  · have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₂ := Real.one_le_rpow (by norm_num) hrth
    have hpos : 0 < β * ((2 : ℝ) ^ rth₂ - 1) :=
      lt_of_le_of_ne (mul_nonneg hβ₀ (sub_nonneg.2 hpi)) (Ne.symm hzero)
    have h1β : 0 < 1 - β := sub_pos.2 hβ₁
    have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₂ - 1) := by positivity
    have halt : alpha2a β rth₂ < alpha2b β rth₂ := by
      rw [alpha2a_def, alpha2b_def, ← sub_pos]
      have h_eq : 1 / (1 + β * ((2 : ℝ) ^ rth₂ - 1)) - (1 - (2 : ℝ) ^ rth₂ * β) / (1 - β) =
          ((β * ((2 : ℝ) ^ rth₂ - 1)) * (β * (2 : ℝ) ^ rth₂)) /
            ((1 - β) * (1 + β * ((2 : ℝ) ^ rth₂ - 1))) := by
        field_simp [h1β.ne', hden.ne']
        ring
      rw [h_eq]
      have hβpos : 0 < β := pos_of_mul_pos_left hpos (sub_nonneg.2 hpi)
      have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₂ := by positivity
      positivity
    exact lt_of_le_of_lt h2 halt

private lemma sop₁Denominator_eq_sub (α β ρt rth₁ y : ℝ) :
    ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) -
      ((1 - α) * ρt ^ 2 *
        (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α)) * y =
      sop₁Denominator α β ρt rth₁ y := by
  rw [sop₁Denominator_def]
  ring

private lemma sop₂Denominator_eq_sub (α β ρt rth₂ y : ℝ) :
    ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α) -
      (α * ρt ^ 2 *
        (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α))) * y =
      sop₂Denominator α β ρt rth₂ y := by
  rw [sop₂Denominator_def]
  ring

private lemma sop₁CDenominator_eq_sub (α β ρt rth₁ y : ℝ) :
    ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) -
      ((1 - α) * ρt ^ 2 * β *
        (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * ((2 : ℝ) ^ rth₁ - 1))) * y =
      sop₁CDenominator α β ρt rth₁ y := by
  rw [sop₁CDenominator_def]
  ring

private lemma sop₂CDenominator_eq_sub (α ρt rth₂ y : ℝ) :
    ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * α) -
      (α * ρt ^ 2 *
        (((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * ((2 : ℝ) ^ rth₂ - 1))) * y =
      sop₂CDenominator α ρt rth₂ y := by
  rw [sop₂CDenominator_def]
  ring

private lemma event_sop₁_D₂_eq {Ω : Type*} {h₁ h₂ : Ω → ℂ} {α β ρt rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hρ : 0 < ρt) :
    {ω : Ω | secrecyRate₁ DecodingOrder.D₂.toMatrix α β ρt (‖h₁ ω‖ ^ 2) (‖h₂ ω‖ ^ 2) < rth₁} =
      {ω : Ω | ‖h₁ ω‖ ^ 2 *
        (ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α)) -
          ((1 - α) * ρt ^ 2 *
            (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α)) * ‖h₂ ω‖ ^ 2) <
        sop₁Numerator α ρt rth₁ (‖h₂ ω‖ ^ 2)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, sop₁Numerator_def]
  rw [secrecyRate₁_D₂_lt_iff hα₀.le hα₁.le hβ₀ hρ (sq_nonneg _) (sq_nonneg _)]
  have h_ab := sop₁Denominator_eq_sub α β ρt rth₁ (‖h₂ ω‖ ^ 2)
  rw [sop₁Denominator_def] at h_ab
  rw [h_ab]

private lemma event_sop₂_D₂_eq {Ω : Type*} {h₁ h₂ : Ω → ℂ} {α β ρt rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hρ : 0 < ρt) :
    {ω : Ω | secrecyRate₂ DecodingOrder.D₂.toMatrix α β ρt (‖h₁ ω‖ ^ 2) (‖h₂ ω‖ ^ 2) < rth₂} =
      {ω : Ω | ‖h₂ ω‖ ^ 2 *
        (ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α) -
          (α * ρt ^ 2 *
            (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α))) *
            ‖h₁ ω‖ ^ 2) <
        sop₂Numerator α ρt rth₂ (‖h₁ ω‖ ^ 2)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, sop₂Numerator_def]
  rw [secrecyRate₂_D₂_lt_iff hα₀.le hα₁.le hβ₀ hρ (sq_nonneg _) (sq_nonneg _)]
  have h_ab := sop₂Denominator_eq_sub α β ρt rth₂ (‖h₁ ω‖ ^ 2)
  rw [sop₂Denominator_def] at h_ab
  rw [h_ab]

/-! ### Exact Closed-Form SOP Theorems for $\mathbf{D}_2$ (\eqref{so1} and \eqref{so2}) -/

/-- Exact closed-form near-user SOP $s_1$ under decoding order $\mathbf{D}_2$ (\eqref{so1}) for
independent Rayleigh fading channels $h_1, h_2$. -/
theorem secrecyOutageProb₁_D₂_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₁ h₂ : Ω → ℂ} {Lp d₁ d₂ e α β ρt rth₁ : ℝ}
    (hind : IndepFun h₁ h₂ P)
    (hh₁ : IsRayleighFading P h₁ Lp d₁ e) (hh₂ : IsRayleighFading P h₂ Lp d₂ e)
    (hLp : 0 < Lp) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hrth : 0 ≤ rth₁) :
    secrecyOutageProb₁ P DecodingOrder.D₂.toMatrix α β ρt rth₁
        (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
      exactSop₁ α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₁ := by
  obtain ⟨hlam₁, hlam₂, hindSq⟩ :
      0 < pathLossMean Lp d₁ e ∧ 0 < pathLossMean Lp d₂ e ∧
        IndepFun (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) P :=
    ⟨pathLossMean_pos hLp hd₁ e, pathLossMean_pos hLp hd₂ e, indepFun_normSq_of_indepFun hind⟩
  set lam₁ := pathLossMean Lp d₁ e
  set lam₂ := pathLossMean Lp d₂ e
  set a₁ : ℝ := ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α))
  set b₁ : ℝ := (1 - α) * ρt ^ 2 *
    (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α)
  have hN₁_pos : ∀ y, 0 < y → 0 < sop₁Numerator α ρt rth₁ y :=
    fun y hy ↦ sop₁_pos_numerator hα₀ hα₁ hρ hrth hy
  rw [secrecyOutageProb₁_def, event_sop₁_D₂_eq hα₀ hα₁ hβ₀ hρ, exactSop₁_def]
  have ha_iff : 0 < a₁ ↔ alpha1a β rth₁ < α := sop₁_a_pos_iff hβ₀ hρ hrth
  have hb_iff : 0 < b₁ ↔ α < alpha1b β rth₁ := sop₁_b_pos_iff hα₁ hβ₁ hρ
  by_cases h1 : alpha1a β rth₁ < α ∧ α < alpha1b β rth₁
  · rw [ite_eq_left h1]
    have ha : 0 < a₁ := ha_iff.2 h1.1
    have hb : 0 < b₁ := hb_iff.2 h1.2
    rw [measureReal_mul_sub_lt_of_pos_of_pos hindSq hh₁ hh₂ ha hb
      (measurable_sop₁Numerator α ρt rth₁) hN₁_pos]
    have hT : a₁ / b₁ = thresholdT₁ α β ρt rth₁ := by
      rw [thresholdT₁_def]
      dsimp only [a₁, b₁]
      field_simp [(sub_pos.2 hα₁).ne', hρ.ne']
    rw [hT, one_div]
    congr 2
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [a₁, b₁]
    rw [sop₁Denominator_eq_sub α β ρt rth₁ y, exp_arg_eq hlam₁ hlam₂]
  · rw [ite_eq_right h1]
    by_cases h2 : alpha1b β rth₁ ≤ α
    · rw [ite_eq_left h2]
      obtain ⟨ha, hb⟩ := sop₁_branch_signs hα₀ hα₁ hβ₀ hβ₁ hρ hrth h2
      rw [measureReal_mul_sub_lt_of_pos_of_nonpos hindSq hh₁ hh₂ ha hb
        (measurable_sop₁Numerator α ρt rth₁) hN₁_pos, one_div]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [sop₁Denominator_eq_sub α β ρt rth₁ y, exp_arg_eq hlam₁ hlam₂]
    · rw [ite_eq_right h2]
      have hltb : α < alpha1b β rth₁ := lt_of_not_ge h2
      have ha : a₁ ≤ 0 := not_lt.1 (fun h ↦ h1 ⟨ha_iff.1 h, hltb⟩)
      have hb : 0 ≤ b₁ := (hb_iff.2 hltb).le
      exact measureReal_mul_sub_lt_of_nonpos_of_nonneg hindSq hh₁ hh₂ ha hb
        (measurable_sop₁Numerator α ρt rth₁) hN₁_pos

/-- Two-integral PDF form of near-user SOP $s_1$ under decoding order $\mathbf{D}_2$
(\eqref{so1}). -/
theorem secrecyOutageProb₁_D₂_eq_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₁ h₂ : Ω → ℂ} {Lp d₁ d₂ e α β ρt rth₁ : ℝ}
    (hind : IndepFun h₁ h₂ P)
    (hh₁ : IsRayleighFading P h₁ Lp d₁ e) (hh₂ : IsRayleighFading P h₂ Lp d₂ e)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hrth : 0 ≤ rth₁) :
    secrecyOutageProb₁ P DecodingOrder.D₂.toMatrix α β ρt rth₁
        (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
      exactSop₁Pdf α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₁ := by
  have hindSq := indepFun_normSq_of_indepFun hind
  let a₁ : ℝ := ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α))
  let b₁ : ℝ := (1 - α) * ρt ^ 2 *
    (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * (2 : ℝ) ^ rth₁ * β - α)
  have hN₁_pos : ∀ y, 0 < y → 0 < sop₁Numerator α ρt rth₁ y :=
    fun y hy ↦ sop₁_pos_numerator hα₀ hα₁ hρ hrth hy
  rw [secrecyOutageProb₁_def, event_sop₁_D₂_eq hα₀ hα₁ hβ₀ hρ, exactSop₁Pdf_def]
  by_cases h1 : alpha1a β rth₁ < α ∧ α < alpha1b β rth₁
  · rw [ite_eq_left h1]
    have ha : 0 < a₁ := (sop₁_a_pos_iff hβ₀ hρ hrth).2 h1.1
    have hb : 0 < b₁ := (sop₁_b_pos_iff hα₁ hβ₁ hρ).2 h1.2
    rw [measureReal_mul_sub_lt_eq_add_of_pos_of_pos hindSq hh₁ hh₂ ha hb
      (measurable_sop₁Numerator α ρt rth₁) hN₁_pos]
    have hT : a₁ / b₁ = thresholdT₁ α β ρt rth₁ := by
      rw [thresholdT₁_def]
      dsimp only [a₁, b₁]
      field_simp [(sub_pos.2 hα₁).ne', hρ.ne']
    rw [hT]
    congr 1
    · refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [a₁, b₁]
      rw [sop₁Denominator_eq_sub α β ρt rth₁ y, pdf_factor_eq]
    · exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ exp_tail_eq _ y
  · rw [ite_eq_right h1]
    by_cases h2 : alpha1b β rth₁ ≤ α
    · rw [ite_eq_left h2]
      obtain ⟨ha, hb⟩ := sop₁_branch_signs hα₀ hα₁ hβ₀ hβ₁ hρ hrth h2
      rw [measureReal_mul_sub_lt_eq_of_pos_of_nonpos hindSq hh₁ hh₂ ha hb
        (measurable_sop₁Numerator α ρt rth₁) hN₁_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [sop₁Denominator_eq_sub α β ρt rth₁ y, pdf_factor_eq]
    · rw [ite_eq_right h2]
      have hltb : α < alpha1b β rth₁ := lt_of_not_ge h2
      have ha : a₁ ≤ 0 := not_lt.1 (fun h ↦ h1 ⟨(sop₁_a_pos_iff hβ₀ hρ hrth).1 h, hltb⟩)
      have hb : 0 ≤ b₁ := ((sop₁_b_pos_iff hα₁ hβ₁ hρ).2 hltb).le
      rw [measureReal_mul_sub_lt_eq_of_nonpos_of_nonneg hindSq hh₁ hh₂ ha hb
        (measurable_sop₁Numerator α ρt rth₁) hN₁_pos]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ one_mul_exp_tail_eq _ y

/-- Exact closed-form far-user SOP $s_2$ under decoding order $\mathbf{D}_2$ (\eqref{so2}) for
independent Rayleigh fading channels $h_1, h_2$. -/
theorem secrecyOutageProb₂_D₂_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₁ h₂ : Ω → ℂ} {Lp d₁ d₂ e α β ρt rth₂ : ℝ}
    (hind : IndepFun h₁ h₂ P)
    (hh₁ : IsRayleighFading P h₁ Lp d₁ e) (hh₂ : IsRayleighFading P h₂ Lp d₂ e)
    (hLp : 0 < Lp) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hrth : 0 ≤ rth₂) :
    secrecyOutageProb₂ P DecodingOrder.D₂.toMatrix α β ρt rth₂
        (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
      exactSop₂ α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₂ := by
  obtain ⟨hlam₁, hlam₂, hindSq⟩ :
      0 < pathLossMean Lp d₁ e ∧ 0 < pathLossMean Lp d₂ e ∧
        IndepFun (fun ω ↦ ‖h₂ ω‖ ^ 2) (fun ω ↦ ‖h₁ ω‖ ^ 2) P :=
    ⟨pathLossMean_pos hLp hd₁ e, pathLossMean_pos hLp hd₂ e,
      (indepFun_normSq_of_indepFun hind).symm⟩
  set lam₁ := pathLossMean Lp d₁ e
  set lam₂ := pathLossMean Lp d₂ e
  set a₂ : ℝ := ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α)
  set b₂ : ℝ := α * ρt ^ 2 *
    (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α))
  have hN₂_pos : ∀ y, 0 < y → 0 < sop₂Numerator α ρt rth₂ y :=
    fun y hy ↦ sop₂_pos_numerator hα₀ hα₁ hρ hrth hy
  rw [secrecyOutageProb₂_def, event_sop₂_D₂_eq hα₀ hα₁ hβ₀ hρ, exactSop₂_def]
  have ha_iff : 0 < a₂ ↔ α < alpha2b β rth₂ := sop₂_a_pos_iff hβ₀ hρ hrth
  have hb_iff : 0 < b₂ ↔ alpha2a β rth₂ < α := sop₂_b_pos_iff hα₀ hβ₁ hρ
  by_cases h1 : alpha2a β rth₂ < α ∧ α < alpha2b β rth₂
  · rw [ite_eq_left h1]
    have ha : 0 < a₂ := ha_iff.2 h1.2
    have hb : 0 < b₂ := hb_iff.2 h1.1
    rw [measureReal_mul_sub_lt_of_pos_of_pos hindSq hh₂ hh₁ ha hb
      (measurable_sop₂Numerator α ρt rth₂) hN₂_pos]
    have hT : a₂ / b₂ = thresholdT₂ α β ρt rth₂ := by
      rw [thresholdT₂_def]
      dsimp only [a₂, b₂]
      field_simp [hα₀.ne', hρ.ne']
    rw [hT, one_div]
    congr 2
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [a₂, b₂]
    rw [sop₂Denominator_eq_sub α β ρt rth₂ y, exp_arg_eq hlam₂ hlam₁]
  · rw [ite_eq_right h1]
    by_cases h2 : α ≤ alpha2a β rth₂
    · rw [ite_eq_left h2]
      obtain ⟨ha, hb⟩ := sop₂_branch_signs hα₀ hα₁ hβ₀ hβ₁ hρ hrth h2
      rw [measureReal_mul_sub_lt_of_pos_of_nonpos hindSq hh₂ hh₁ ha hb
        (measurable_sop₂Numerator α ρt rth₂) hN₂_pos, one_div]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [sop₂Denominator_eq_sub α β ρt rth₂ y, exp_arg_eq hlam₂ hlam₁]
    · rw [ite_eq_right h2]
      have hlta : alpha2a β rth₂ < α := lt_of_not_ge h2
      have ha : a₂ ≤ 0 := not_lt.1 (fun h ↦ h1 ⟨hlta, ha_iff.1 h⟩)
      have hb : 0 ≤ b₂ := (hb_iff.2 hlta).le
      exact measureReal_mul_sub_lt_of_nonpos_of_nonneg hindSq hh₂ hh₁ ha hb
        (measurable_sop₂Numerator α ρt rth₂) hN₂_pos

/-- Two-integral PDF form of far-user SOP $s_2$ under decoding order $\mathbf{D}_2$
(\eqref{so2}). -/
theorem secrecyOutageProb₂_D₂_eq_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₁ h₂ : Ω → ℂ} {Lp d₁ d₂ e α β ρt rth₂ : ℝ}
    (hind : IndepFun h₁ h₂ P)
    (hh₁ : IsRayleighFading P h₁ Lp d₁ e) (hh₂ : IsRayleighFading P h₂ Lp d₂ e)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hrth : 0 ≤ rth₂) :
    secrecyOutageProb₂ P DecodingOrder.D₂.toMatrix α β ρt rth₂
        (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
      exactSop₂Pdf α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₂ := by
  have hindSq := (indepFun_normSq_of_indepFun hind).symm
  let a₂ : ℝ := ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * β * α)
  let b₂ : ℝ := α * ρt ^ 2 *
    (((2 : ℝ) ^ rth₂ - 1) * β * α + (1 - α) * (2 : ℝ) ^ rth₂ * β - (1 - α))
  have hN₂_pos : ∀ y, 0 < y → 0 < sop₂Numerator α ρt rth₂ y :=
    fun y hy ↦ sop₂_pos_numerator hα₀ hα₁ hρ hrth hy
  rw [secrecyOutageProb₂_def, event_sop₂_D₂_eq hα₀ hα₁ hβ₀ hρ, exactSop₂Pdf_def]
  by_cases h1 : alpha2a β rth₂ < α ∧ α < alpha2b β rth₂
  · rw [ite_eq_left h1]
    have ha : 0 < a₂ := (sop₂_a_pos_iff hβ₀ hρ hrth).2 h1.2
    have hb : 0 < b₂ := (sop₂_b_pos_iff hα₀ hβ₁ hρ).2 h1.1
    rw [measureReal_mul_sub_lt_eq_add_of_pos_of_pos hindSq hh₂ hh₁ ha hb
      (measurable_sop₂Numerator α ρt rth₂) hN₂_pos]
    have hT : a₂ / b₂ = thresholdT₂ α β ρt rth₂ := by
      rw [thresholdT₂_def]
      dsimp only [a₂, b₂]
      field_simp [hα₀.ne', hρ.ne']
    rw [hT]
    congr 1
    · refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [a₂, b₂]
      rw [sop₂Denominator_eq_sub α β ρt rth₂ y, pdf_factor_eq]
    · exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ exp_tail_eq _ y
  · rw [ite_eq_right h1]
    by_cases h2 : α ≤ alpha2a β rth₂
    · rw [ite_eq_left h2]
      obtain ⟨ha, hb⟩ := sop₂_branch_signs hα₀ hα₁ hβ₀ hβ₁ hρ hrth h2
      rw [measureReal_mul_sub_lt_eq_of_pos_of_nonpos hindSq hh₂ hh₁ ha hb
        (measurable_sop₂Numerator α ρt rth₂) hN₂_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [sop₂Denominator_eq_sub α β ρt rth₂ y, pdf_factor_eq]
    · rw [ite_eq_right h2]
      have hlta : alpha2a β rth₂ < α := lt_of_not_ge h2
      have ha : a₂ ≤ 0 := not_lt.1 (fun h ↦ h1 ⟨hlta, (sop₂_a_pos_iff hβ₀ hρ hrth).1 h⟩)
      have hb : 0 ≤ b₂ := ((sop₂_b_pos_iff hα₀ hβ₁ hρ).2 hlta).le
      rw [measureReal_mul_sub_lt_eq_of_nonpos_of_nonneg hindSq hh₂ hh₁ ha hb
        (measurable_sop₂Numerator α ρt rth₂) hN₂_pos]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ one_mul_exp_tail_eq _ y

/-! ### Exact Closed-Form SOP Theorems for Conventional Order $\mathbf{D}_1$
(\eqref{so1_C} and \eqref{so2_C}) -/

/-- Exact closed-form near-user SOP $s_{1[C]}$ under conventional decoding order $\mathbf{D}_1$
(\eqref{so1_C}). -/
theorem secrecyOutageProb₁_D₁_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₁ h₂ : Ω → ℂ} {Lp d₁ d₂ e α β ρt rth₁ : ℝ}
    (hind : IndepFun h₁ h₂ P)
    (hh₁ : IsRayleighFading P h₁ Lp d₁ e) (hh₂ : IsRayleighFading P h₂ Lp d₂ e)
    (hLp : 0 < Lp) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hρ : 0 < ρt) (hrth : 0 < rth₁) :
    secrecyOutageProb₁ P DecodingOrder.D₁.toMatrix α β ρt rth₁
        (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
      exactSop₁C α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₁ := by
  have hlam₁ := pathLossMean_pos hLp hd₁ e
  have hlam₂ := pathLossMean_pos hLp hd₂ e
  have hindSq := indepFun_normSq_of_indepFun hind
  let a₁C : ℝ := ρt * (α - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α))
  let b₁C : ℝ := (1 - α) * ρt ^ 2 * β *
    (((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * ((2 : ℝ) ^ rth₁ - 1))
  have hN₁C_pos : ∀ y, 0 < y → 0 < sop₁CNumerator α β ρt rth₁ y :=
    fun y hy ↦ sop₁C_pos_numerator hα₀ hα₁ hβ₀.le hρ hrth.le hy
  have h_event :
      {ω | secrecyRate₁ DecodingOrder.D₁.toMatrix α β ρt (‖h₁ ω‖ ^ 2) (‖h₂ ω‖ ^ 2) < rth₁} =
      {ω | ‖h₁ ω‖ ^ 2 * (a₁C - b₁C * ‖h₂ ω‖ ^ 2) < sop₁CNumerator α β ρt rth₁ (‖h₂ ω‖ ^ 2)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sop₁CNumerator_def]
    rw [secrecyRate₁_D₁_lt_iff hα₀.le hα₁.le hβ₀.le hρ (sq_nonneg _) (sq_nonneg _)]
    have h_ab := sop₁CDenominator_eq_sub α β ρt rth₁ (‖h₂ ω‖ ^ 2)
    rw [sop₁CDenominator_def] at h_ab
    rw [h_ab]
  rw [secrecyOutageProb₁_def, h_event, exactSop₁C_def]
  have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₁ := Real.one_lt_rpow (by norm_num) hrth
  have hpi1 : 0 < (2 : ℝ) ^ rth₁ - 1 := sub_pos.2 hpi
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hb : 0 < b₁C := by
    dsimp only [b₁C]
    have hsum : 0 < ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α) + α * ((2 : ℝ) ^ rth₁ - 1) := by
      positivity
    positivity
  have ha_iff : 0 < a₁C ↔ alpha1C β rth₁ < α := by
    have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₁ - 1) := by positivity
    rw [alpha1C_def, div_lt_iff₀ hden]
    have h_id : a₁C = ρt * (α * (1 + β * ((2 : ℝ) ^ rth₁ - 1)) - ((2 : ℝ) ^ rth₁ - 1) * β) := by
      dsimp only [a₁C]
      ring
    rw [h_id, mul_pos_iff_of_pos_left hρ, sub_pos]
  by_cases h1 : alpha1C β rth₁ < α
  · rw [ite_eq_left h1]
    have ha : 0 < a₁C := ha_iff.2 h1
    rw [measureReal_mul_sub_lt_of_pos_of_pos hindSq hh₁ hh₂ ha hb
      (measurable_sop₁CNumerator α β ρt rth₁) hN₁C_pos]
    have hT : a₁C / b₁C = thresholdT₁C α β ρt rth₁ := by
      rw [thresholdT₁C_def]
      dsimp only [a₁C, b₁C]
      field_simp [h1α.ne', hρ.ne', hβ₀.ne']
    rw [hT, one_div]
    congr 2
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [a₁C, b₁C]
    rw [sop₁CDenominator_eq_sub α β ρt rth₁ y, exp_arg_eq hlam₁ hlam₂]
  · rw [ite_eq_right h1]
    have ha : a₁C ≤ 0 := not_lt.1 (fun h ↦ h1 (ha_iff.1 h))
    exact measureReal_mul_sub_lt_of_nonpos_of_nonneg hindSq hh₁ hh₂ ha hb.le
      (measurable_sop₁CNumerator α β ρt rth₁) hN₁C_pos

/-- Exact closed-form far-user SOP $s_{2[C]}$ under conventional decoding order $\mathbf{D}_1$
(\eqref{so2_C}). -/
theorem secrecyOutageProb₂_D₁_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₁ h₂ : Ω → ℂ} {Lp d₁ d₂ e α β ρt rth₂ : ℝ}
    (hind : IndepFun h₁ h₂ P)
    (hh₁ : IsRayleighFading P h₁ Lp d₁ e) (hh₂ : IsRayleighFading P h₂ Lp d₂ e)
    (hLp : 0 < Lp) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hρ : 0 < ρt) (hrth : 0 < rth₂) :
    secrecyOutageProb₂ P DecodingOrder.D₁.toMatrix α β ρt rth₂
        (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
      exactSop₂C α ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₂ := by
  have hlam₁ := pathLossMean_pos hLp hd₁ e
  have hlam₂ := pathLossMean_pos hLp hd₂ e
  have hindSq := (indepFun_normSq_of_indepFun hind).symm
  let a₂C : ℝ := ρt * ((1 - α) - ((2 : ℝ) ^ rth₂ - 1) * α)
  let b₂C : ℝ := α * ρt ^ 2 *
    (((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * ((2 : ℝ) ^ rth₂ - 1))
  have hN₂C_pos : ∀ y, 0 < y → 0 < sop₂CNumerator α ρt rth₂ y :=
    fun y hy ↦ sop₂_pos_numerator hα₀ hα₁ hρ hrth.le hy
  have h_event :
      {ω | secrecyRate₂ DecodingOrder.D₁.toMatrix α β ρt (‖h₁ ω‖ ^ 2) (‖h₂ ω‖ ^ 2) < rth₂} =
      {ω | ‖h₂ ω‖ ^ 2 * (a₂C - b₂C * ‖h₁ ω‖ ^ 2) < sop₂CNumerator α ρt rth₂ (‖h₁ ω‖ ^ 2)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sop₂CNumerator_def]
    rw [secrecyRate₂_D₁_lt_iff hα₀.le hα₁.le hβ₀ hρ (sq_nonneg _) (sq_nonneg _)]
    have h_ab := sop₂CDenominator_eq_sub α ρt rth₂ (‖h₁ ω‖ ^ 2)
    rw [sop₂CDenominator_def] at h_ab
    rw [h_ab]
  rw [secrecyOutageProb₂_def, h_event, exactSop₂C_def]
  have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₂ := Real.one_lt_rpow (by norm_num) hrth
  have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₂ := by positivity
  have hpi1 : 0 < (2 : ℝ) ^ rth₂ - 1 := sub_pos.2 hpi
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hb : 0 < b₂C := by
    dsimp only [b₂C]
    have hsum : 0 < ((2 : ℝ) ^ rth₂ - 1) * α + (1 - α) * ((2 : ℝ) ^ rth₂ - 1) := by positivity
    positivity
  have ha_iff : 0 < a₂C ↔ α < alpha2C rth₂ := by
    rw [alpha2C_def, lt_div_iff₀ hpi0]
    have h_id : a₂C = ρt * (1 - α * (2 : ℝ) ^ rth₂) := by
      dsimp only [a₂C]
      ring
    rw [h_id, mul_pos_iff_of_pos_left hρ, sub_pos]
  by_cases h1 : α < alpha2C rth₂
  · rw [ite_eq_left h1]
    have ha : 0 < a₂C := ha_iff.2 h1
    rw [measureReal_mul_sub_lt_of_pos_of_pos hindSq hh₂ hh₁ ha hb
      (measurable_sop₂CNumerator α ρt rth₂) hN₂C_pos]
    have hT : a₂C / b₂C = thresholdT₂C α ρt rth₂ := by
      rw [thresholdT₂C_def]
      dsimp only [a₂C, b₂C]
      field_simp [hα₀.ne', hρ.ne']
    rw [hT, one_div]
    congr 2
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [a₂C, b₂C]
    rw [sop₂CDenominator_eq_sub α ρt rth₂ y, exp_arg_eq hlam₂ hlam₁]
  · rw [ite_eq_right h1]
    have ha : a₂C ≤ 0 := not_lt.1 (fun h ↦ h1 (ha_iff.1 h))
    exact measureReal_mul_sub_lt_of_nonpos_of_nonneg hindSq hh₂ hh₁ ha hb.le
      (measurable_sop₂CNumerator α ρt rth₂) hN₂C_pos

/-! ### User-Symmetry Identities between $U_1$ and $U_2$ under $\mathbf{D}_2$ -/

/-- Complementary-allocation symmetry $1 - \alpha_{2b} = \alpha_{1a}$ for `0 ≤ β` and
`0 ≤ rth₂`. -/
theorem one_sub_alpha2b_eq {β rth₂ : ℝ} (hβ₀ : 0 ≤ β) (hrth : 0 ≤ rth₂) :
    1 - alpha2b β rth₂ = alpha1a β rth₂ := by
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₂ := Real.one_le_rpow (by norm_num) hrth
  have hden : 0 < 1 + β * ((2 : ℝ) ^ rth₂ - 1) := by positivity
  rw [alpha2b_def, alpha1a_def]
  field_simp [hden.ne']
  ring

/-- Complementary-allocation symmetry $1 - \alpha_{2a} = \alpha_{1b}$ for `β < 1`. -/
theorem one_sub_alpha2a_eq {β rth₂ : ℝ} (hβ₁ : β < 1) :
    1 - alpha2a β rth₂ = alpha1b β rth₂ := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  rw [alpha2a_def, alpha1b_def]
  field_simp [h1β.ne']
  ring

private lemma sop₂_num_eq_sop₁ (α ρt rth₂ y : ℝ) :
    sop₂Numerator α ρt rth₂ y = sop₁Numerator (1 - α) ρt rth₂ y := by
  rw [sop₂Numerator_def, sop₁Numerator_def]
  ring

private lemma sop₂_den_eq_sop₁ (α β ρt rth₂ y : ℝ) :
    sop₂Denominator α β ρt rth₂ y = sop₁Denominator (1 - α) β ρt rth₂ y := by
  rw [sop₂Denominator_def, sop₁Denominator_def]
  ring

/-- Exact user-symmetry identity: far-user SOP $s_2$ at power allocation $\alpha$ and path-loss
means $(\lambda_1, \lambda_2)$ equals near-user SOP $s_1$ at power allocation $1 - \alpha$ and
swapped path-loss means $(\lambda_2, \lambda_1)$. -/
theorem exactSop₂_eq_exactSop₁ {α β ρt lam₁ lam₂ rth₂ : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hrth : 0 ≤ rth₂) :
    exactSop₂ α β ρt lam₁ lam₂ rth₂ = exactSop₁ (1 - α) β ρt lam₂ lam₁ rth₂ := by
  rw [exactSop₂_def, exactSop₁_def]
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
  have h_int1 : (∫ y₂ in (0 : ℝ)..(thresholdT₂ α β ρt rth₂),
      Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂) -
        y₂ / lam₁)) =
      ∫ y₁ in (0 : ℝ)..(thresholdT₁ (1 - α) β ρt rth₂),
        Real.exp (-(sop₁Numerator (1 - α) ρt rth₂ y₁) /
          (sop₁Denominator (1 - α) β ρt rth₂ y₁ * lam₂) - y₁ / lam₁) := by
    rw [hT]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [sop₂_num_eq_sop₁, sop₂_den_eq_sop₁]
  have h_int2 : (∫ y₂ in Set.Ioi (0 : ℝ),
      Real.exp (-(sop₂Numerator α ρt rth₂ y₂) / (sop₂Denominator α β ρt rth₂ y₂ * lam₂) -
        y₂ / lam₁)) =
      ∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator (1 - α) ρt rth₂ y₁) /
          (sop₁Denominator (1 - α) β ρt rth₂ y₁ * lam₂) - y₁ / lam₁) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [sop₂_num_eq_sop₁, sop₂_den_eq_sop₁]
  by_cases hc1 : alpha2a β rth₂ < α ∧ α < alpha2b β rth₂
  · rw [ite_eq_left hc1, ite_eq_left (h1.1 hc1), h_int1]
  · rw [ite_eq_right hc1, ite_eq_right (mt h1.2 hc1)]
    by_cases hc2 : α ≤ alpha2a β rth₂
    · rw [ite_eq_left hc2, ite_eq_left (h2.1 hc2), h_int2]
    · rw [ite_eq_right hc2, ite_eq_right (mt h2.2 hc2)]

end Papers.arxiv_2308_08811
