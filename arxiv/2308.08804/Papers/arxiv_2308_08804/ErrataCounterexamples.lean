module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sapna Thapar, Deepak Mishra, Derrick Wing
   Kwan Ng, Ravikant Saini, "Secrecy Outage Probability Analysis for Downlink Untrusted NOMA
   Under Practical SIC Error", arXiv:2308.08804 (v1), https://arxiv.org/abs/2308.08804. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08804.WeightedVsExactSOP

/-!
# Genuine-Carrier Counterexamples for Equations `\label{SOP_1}`–`\label{SOP_2i}`

Formalizes general discrepancy theorems and concrete `rayleighChannelLaw` witnesses for the two
mathematical discrepancies in `arXiv:2308.08804v1`, Section `\label{section5}`, verifying all
standing assumptions ($0 < \alpha < 1$, $0 < \rho_t$, $0 < \gamma_{\mathrm{th}}$, $0 < \zeta$,
$0 \le R_{sn}^{\mathrm{th}}$, $0 < \lambda_2 < \lambda_1$):

1. **Marginal-weighted vs. exact SOP and $Z_n = 0$ boundary (`\label{SOP_1}`, `\label{SOP_2}`)**:
   `sop1Weighted` and `sop2Weighted` strictly underestimate `exactSOP1` and `exactSOP2` whenever
   $Z_n > 0$ and $\zeta > 0$ (including Section `\label{section7}` parameters), and including
   $\alpha = 1 / (1 + \gamma_{\mathrm{th}})$ (resp. $\alpha = \gamma_{\mathrm{th}} /
   (1 + \gamma_{\mathrm{th}})$) in the exponential branch puts $Z_n = 0$ into a zero denominator
   where the true first-stage SIC failure probability equals $1$.
2. **Unclipped denominator sign reversal and pole tail (`\label{SOP_1i}`, `\label{SOP_2i}`)**:
   when $Z_1 \zeta > \alpha$ (resp. $Z_2 \zeta > 1 - \alpha$), the cleared imperfect-SIC
   denominator changes sign above `imperfectPole1` (resp. `imperfectPole2`), so
   `imperfectIntegralSOP1 < imperfectRatioSOP1` (resp. `imperfectIntegralSOP2 <
   imperfectRatioSOP2`) by the exact missing exponential pole tail.

All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.08804».sicFailProb1_eq_one_and_expFormula_eq_zero_of_Z1_eq_zero`,
  `Papers.«arxiv-2308.08804».sicFailProb2_eq_one_and_expFormula_eq_zero_of_Z2_eq_zero`: general
  $Z_n = 0$ boundary discrepancies for Equations `\label{SOP_1}` and `\label{SOP_2}`.
* `Papers.«arxiv-2308.08804».sop1Weighted_lt_exactSOP1_witness`,
  `Papers.«arxiv-2308.08804».sop1Weighted_lt_exactSOP1_section5`,
  `Papers.«arxiv-2308.08804».sop2Weighted_lt_exactSOP2_witness`,
  `Papers.«arxiv-2308.08804».sop1_Z1_zero_boundary_witness`,
  `Papers.«arxiv-2308.08804».sop2_Z2_zero_boundary_witness`: concrete `rayleighChannelLaw`
  counterexamples for Equations `\label{SOP_1}` and `\label{SOP_2}`.
* `Papers.«arxiv-2308.08804».imperfectIntegralSOP1_lt_imperfectRatioSOP1`,
  `Papers.«arxiv-2308.08804».imperfectIntegralSOP2_lt_imperfectRatioSOP2`: general strict
  pole-tail discrepancy theorems for Equations `\label{SOP_1i}` and `\label{SOP_2i}`.
* `Papers.«arxiv-2308.08804».imperfectRatioSOP1_pole_witness`,
  `Papers.«arxiv-2308.08804».imperfectRatioSOP2_pole_witness`,
  `Papers.«arxiv-2308.08804».imperfectRatioSOP1_pole_section5_compatible`: concrete
  `rayleighChannelLaw` counterexamples for Equations `\label{SOP_1i}` and `\label{SOP_2i}`.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Sections `\label{section5}` and `\label{section7}`):

* Equations `\label{SOP_1}`, `\label{SOP_2}`: marginal-weighted vs. exact SOP and $Z_n = 0$
  boundary.
* Equations `\label{SOP_1i}`, `\label{SOP_2i}`: global denominator clearing and pole tail when
  $Z_1 \zeta > \alpha$ or $Z_2 \zeta > 1 - \alpha$.
-/

public section

namespace Papers.arxiv_2308_08804

section DiscrepancyOneGeneral

/-- Boundary discrepancy for Equation `\label{SOP_1}`: at
$\alpha = 1 / (1 + \gamma_{\mathrm{th}})$, we have $Z_1 = 0$ and `sicFailProb1 = 1`, whereas the
exponential branch expression $1 - \exp(-\gamma_{\mathrm{th}} / (Z_1 \lambda_1))$ has vanishing
denominator $Z_1 \lambda_1 = 0$ (evaluating to $0 \ne 1$ under totalized division). -/
theorem sicFailProb1_eq_one_and_expFormula_eq_zero_of_Z1_eq_zero {α ρ_t γ_th lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂)
    (hbd : α = 1 / (1 + γ_th)) :
    Z1 α γ_th ρ_t = 0 ∧
      sicFailProb1 α ρ_t γ_th lam₁ lam₂ = 1 ∧
      Z1 α γ_th ρ_t * lam₁ = 0 ∧
      1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)) = 0 ∧
      sicFailProb1 α ρ_t γ_th lam₁ lam₂ ≠ 1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)) := by
  have hZ : Z1 α γ_th ρ_t = 0 := by
    rw [Z1_def, hbd]
    have hpos : 1 + γ_th ≠ 0 := by linarith
    field_simp [hpos]
    ring
  have hsic : sicFailProb1 α ρ_t γ_th lam₁ lam₂ = 1 := by
    rw [sicFailProb1_eq hα₀ hρ hγ h₁ h₂]
    have hnot : ¬ α < 1 / (1 + γ_th) := not_lt.mpr hbd.ge
    simp only [hnot, ↓reduceIte]
  have hden : Z1 α γ_th ρ_t * lam₁ = 0 := by rw [hZ, zero_mul]
  have hexp : 1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)) = 0 := by
    rw [hden, div_zero, Real.exp_zero, sub_self]
  refine ⟨hZ, hsic, hden, hexp, ?_⟩
  rw [hsic, hexp]
  exact one_ne_zero

/-- Boundary discrepancy for Equation `\label{SOP_2}`: at
$\alpha = \gamma_{\mathrm{th}} / (1 + \gamma_{\mathrm{th}})$, we have $Z_2 = 0$ and
`sicFailProb2 = 1`, whereas the exponential branch expression
$1 - \exp(-\gamma_{\mathrm{th}} / (Z_2 \lambda_2))$ has vanishing denominator $Z_2 \lambda_2 = 0$
(evaluating to $0 \ne 1$ under totalized division). -/
theorem sicFailProb2_eq_one_and_expFormula_eq_zero_of_Z2_eq_zero {α ρ_t γ_th lam₁ lam₂ : ℝ}
    (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hbd : α = γ_th / (1 + γ_th)) :
    Z2 α γ_th ρ_t = 0 ∧
      sicFailProb2 α ρ_t γ_th lam₁ lam₂ = 1 ∧
      Z2 α γ_th ρ_t * lam₂ = 0 ∧
      1 - Real.exp (-γ_th / (Z2 α γ_th ρ_t * lam₂)) = 0 ∧
      sicFailProb2 α ρ_t γ_th lam₁ lam₂ ≠ 1 - Real.exp (-γ_th / (Z2 α γ_th ρ_t * lam₂)) := by
  have hZ : Z2 α γ_th ρ_t = 0 := by
    rw [Z2_def, hbd]
    have hpos : 1 + γ_th ≠ 0 := by linarith
    field_simp [hpos]
    ring
  have hsic : sicFailProb2 α ρ_t γ_th lam₁ lam₂ = 1 := by
    rw [sicFailProb2_eq hα₁ hρ hγ h₁ h₂]
    have hnot : ¬ γ_th / (1 + γ_th) < α := not_lt.mpr hbd.le
    simp only [hnot, ↓reduceIte]
  have hden : Z2 α γ_th ρ_t * lam₂ = 0 := by rw [hZ, zero_mul]
  have hexp : 1 - Real.exp (-γ_th / (Z2 α γ_th ρ_t * lam₂)) = 0 := by
    rw [hden, div_zero, Real.exp_zero, sub_self]
  refine ⟨hZ, hsic, hden, hexp, ?_⟩
  rw [hsic, hexp]
  exact one_ne_zero

end DiscrepancyOneGeneral

section DiscrepancyOneWitnesses

/-- Concrete rational parameter counterexample on `rayleighChannelLaw` for Equation
`\label{SOP_1}`: all standing assumptions hold ($0 < \alpha < 1$, $0 < \lambda_2 < \lambda_1$,
$Z_1 > 0$, $Z_1 \zeta \le \alpha$), and both `sop1Weighted` and `sop1RatioWeighted` are strictly
less than `exactSOP1`. -/
theorem sop1Weighted_lt_exactSOP1_witness :
    let α : ℝ := 1 / 4
    let ρ_t : ℝ := 2
    let γ_th : ℝ := 1
    let ζ : ℝ := 1 / 8
    let Rth1 : ℝ := 0
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) ∧ 0 < Z1 α γ_th ρ_t ∧ Z1 α γ_th ρ_t * ζ ≤ α ∧
      sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
        exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      sop1RatioWeighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
        exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  intro α ρ_t γ_th ζ Rth1 lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) := by norm_num [α, ρ_t, γ_th, ζ, Rth1, lam₁, lam₂]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩⟩
  have h₁ : 0 < lam₁ := h₂.trans h₂₁
  have hZ : 0 < Z1 α γ_th ρ_t := by rw [Z1_def]; norm_num [α, γ_th, ρ_t]
  have hZle : Z1 α γ_th ρ_t * ζ ≤ α := by rw [Z1_def]; norm_num [α, γ_th, ρ_t, ζ]
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩, hZ, hZle,
    sop1Weighted_lt_exactSOP1 hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂,
    sop1RatioWeighted_lt_exactSOP1 hα₀ hα₁ hρ hγ hζ hR hZ hZle h₁ h₂⟩

/-- Counterexample on `rayleighChannelLaw` using the Section `\label{section7}` numerical
parameters ($\alpha = 0.33$, $d_1 = 50$, $d_2 = 100$, $L_c = 1$, $e = 3$, $\rho_t = 10^7$,
$\gamma_{\mathrm{th}} = 1$, $\zeta = 10^{-10}$, $R_{s1}^{\mathrm{th}} = 0.1$): all standing
assumptions hold and `sop1Weighted` (as well as `sop1RatioWeighted`) strictly underestimates
`exactSOP1`. -/
theorem sop1Weighted_lt_exactSOP1_section5 :
    let α : ℝ := 33 / 100
    let d₁ : ℝ := 50
    let d₂ : ℝ := 100
    let Lc : ℝ := 1
    let e : ℝ := 3
    let ρ_t : ℝ := (10 : ℝ) ^ 7
    let γ_th : ℝ := 1
    let ζ : ℝ := (10 : ℝ)⁻¹ ^ 10
    let Rth1 : ℝ := 1 / 10
    let lam₁ : ℝ := pathLossMean Lc e d₁
    let lam₂ : ℝ := pathLossMean Lc e d₂
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) ∧ 0 < Z1 α γ_th ρ_t ∧ Z1 α γ_th ρ_t * ζ ≤ α ∧
      sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
        exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      sop1RatioWeighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
        exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  intro α d₁ d₂ Lc e ρ_t γ_th ζ Rth1 lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 := by
    norm_num [α, ρ_t, γ_th, ζ, Rth1]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR⟩
  have h₂ : 0 < lam₂ := pathLossMean_pos (by norm_num [Lc]) (by norm_num [d₂])
  have h₂₁ : lam₂ < lam₁ := pathLossMean_strictAnti_dist (by norm_num [Lc])
    (by norm_num [e]) (by norm_num [d₁]) (by norm_num [d₁, d₂])
  have h₁ : 0 < lam₁ := h₂.trans h₂₁
  have hZ : 0 < Z1 α γ_th ρ_t := by rw [Z1_def]; norm_num [α, γ_th, ρ_t]
  have hZle : Z1 α γ_th ρ_t * ζ ≤ α := by rw [Z1_def]; norm_num [α, γ_th, ρ_t, ζ]
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩, hZ, hZle,
    sop1Weighted_lt_exactSOP1 hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂,
    sop1RatioWeighted_lt_exactSOP1 hα₀ hα₁ hρ hγ hζ hR hZ hZle h₁ h₂⟩

/-- Concrete rational parameter counterexample on `rayleighChannelLaw` for Equation
`\label{SOP_2}`: all standing assumptions hold ($0 < \alpha < 1$, $0 < \lambda_2 < \lambda_1$,
$Z_2 > 0$, $Z_2 \zeta \le 1 - \alpha$), and both `sop2Weighted` and `sop2RatioWeighted` are
strictly less than `exactSOP2`. -/
theorem sop2Weighted_lt_exactSOP2_witness :
    let α : ℝ := 3 / 4
    let ρ_t : ℝ := 2
    let γ_th : ℝ := 1
    let ζ : ℝ := 1 / 8
    let Rth2 : ℝ := 0
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth2 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) ∧ 0 < Z2 α γ_th ρ_t ∧ Z2 α γ_th ρ_t * ζ ≤ 1 - α ∧
      sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ <
        exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ ∧
      sop2RatioWeighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ <
        exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  intro α ρ_t γ_th ζ Rth2 lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth2 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) := by norm_num [α, ρ_t, γ_th, ζ, Rth2, lam₁, lam₂]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩⟩
  have h₁ : 0 < lam₁ := h₂.trans h₂₁
  have hZ : 0 < Z2 α γ_th ρ_t := by rw [Z2_def]; norm_num [α, γ_th, ρ_t]
  have hZle : Z2 α γ_th ρ_t * ζ ≤ 1 - α := by rw [Z2_def]; norm_num [α, γ_th, ρ_t, ζ]
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩, hZ, hZle,
    sop2Weighted_lt_exactSOP2 hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂,
    sop2RatioWeighted_lt_exactSOP2 hα₀ hα₁ hρ hγ hζ hR hZ hZle h₁ h₂⟩

/-- Concrete `Z1 = 0` boundary witness on `rayleighChannelLaw` for Equation `\label{SOP_1}`:
at $\alpha = 1 / 2$, $\gamma_{\mathrm{th}} = 1$, $\rho_t = 2$, $\lambda_1 = 2$, $\lambda_2 = 1$,
we have $\alpha = 1 / (1 + \gamma_{\mathrm{th}})$, $Z_1 = 0$, and `sicFailProb1 = 1`, whereas the
first-branch expression $1 - \exp(-\gamma_{\mathrm{th}} / (Z_1 \lambda_1))$ has zero
denominator and evaluates to $0 \ne 1$. -/
theorem sop1_Z1_zero_boundary_witness :
    let α : ℝ := 1 / 2
    let γ_th : ℝ := 1
    let ρ_t : ℝ := 2
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ (0 < lam₂ ∧ lam₂ < lam₁) ∧
      α = 1 / (1 + γ_th) ∧ Z1 α γ_th ρ_t = 0 ∧
      sicFailProb1 α ρ_t γ_th lam₁ lam₂ = 1 ∧
      1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)) = 0 ∧
      sicFailProb1 α ρ_t γ_th lam₁ lam₂ ≠ 1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)) := by
  intro α γ_th ρ_t lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ (0 < lam₂ ∧ lam₂ < lam₁) ∧
      α = 1 / (1 + γ_th) := by norm_num [α, γ_th, ρ_t, lam₁, lam₂]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, ⟨h₂, h₂₁⟩, hbd⟩
  obtain ⟨hZ, hsic, _, hexp, hne⟩ := sicFailProb1_eq_one_and_expFormula_eq_zero_of_Z1_eq_zero
    hα₀.le hρ hγ (h₂.trans h₂₁) h₂.le hbd
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, ⟨h₂, h₂₁⟩, hbd, hZ, hsic, hexp, hne⟩

/-- Concrete `Z2 = 0` boundary witness on `rayleighChannelLaw` for Equation `\label{SOP_2}`:
at $\alpha = 1 / 2$, $\gamma_{\mathrm{th}} = 1$, $\rho_t = 2$, $\lambda_1 = 2$, $\lambda_2 = 1$,
we have $\alpha = \gamma_{\mathrm{th}} / (1 + \gamma_{\mathrm{th}})$, $Z_2 = 0$, and
`sicFailProb2 = 1`, whereas $1 - \exp(-\gamma_{\mathrm{th}} / (Z_2 \lambda_2)) = 0 \ne 1$. -/
theorem sop2_Z2_zero_boundary_witness :
    let α : ℝ := 1 / 2
    let γ_th : ℝ := 1
    let ρ_t : ℝ := 2
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ (0 < lam₂ ∧ lam₂ < lam₁) ∧
      α = γ_th / (1 + γ_th) ∧ Z2 α γ_th ρ_t = 0 ∧
      sicFailProb2 α ρ_t γ_th lam₁ lam₂ = 1 ∧
      1 - Real.exp (-γ_th / (Z2 α γ_th ρ_t * lam₂)) = 0 ∧
      sicFailProb2 α ρ_t γ_th lam₁ lam₂ ≠ 1 - Real.exp (-γ_th / (Z2 α γ_th ρ_t * lam₂)) := by
  intro α γ_th ρ_t lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ (0 < lam₂ ∧ lam₂ < lam₁) ∧
      α = γ_th / (1 + γ_th) := by norm_num [α, γ_th, ρ_t, lam₁, lam₂]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, ⟨h₂, h₂₁⟩, hbd⟩
  obtain ⟨hZ, hsic, _, hexp, hne⟩ := sicFailProb2_eq_one_and_expFormula_eq_zero_of_Z2_eq_zero
    hα₁.le hρ hγ (h₂.trans h₂₁) h₂ hbd
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, ⟨h₂, h₂₁⟩, hbd, hZ, hsic, hexp, hne⟩

end DiscrepancyOneWitnesses

section DiscrepancyTwoGeneral

/-- General strict pole-tail discrepancy for Equation `\label{SOP_1i}`: whenever
$Z_1 \zeta > \alpha$, the integral expression `imperfectIntegralSOP1` is strictly less than the
unclipped SINR-ratio probability `imperfectRatioSOP1` by the positive pole tail
$\exp(-x_{\mathrm{pole},1} / \lambda_1)$. -/
theorem imperfectIntegralSOP1_lt_imperfectRatioSOP1 {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (hZ : α < Z1 α γ_th ρ_t * ζ) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
      imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  rw [imperfectRatioSOP1_eq_integral_add_pole hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂]
  linarith [Real.exp_pos (-imperfectPole1 α ρ_t γ_th ζ / lam₁)]

/-- General strict pole-tail discrepancy for Equation `\label{SOP_2i}`: whenever
$Z_2 \zeta > 1 - \alpha$, the integral expression `imperfectIntegralSOP2` is strictly less than
the unclipped SINR-ratio probability `imperfectRatioSOP2` by the positive pole tail
$\exp(-x_{\mathrm{pole},2} / \lambda_2)$. -/
theorem imperfectIntegralSOP2_lt_imperfectRatioSOP2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (hZ : 1 - α < Z2 α γ_th ρ_t * ζ) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ <
      imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [imperfectRatioSOP2_eq_integral_add_pole hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂]
  linarith [Real.exp_pos (-imperfectPole2 α ρ_t γ_th ζ / lam₂)]

end DiscrepancyTwoGeneral

section DiscrepancyTwoWitnesses

/-- Concrete rational parameter pole witness on `rayleighChannelLaw` for Equation
`\label{SOP_1i}`: at $\alpha = 1 / 4$, $\rho_t = 10$, $\gamma_{\mathrm{th}} = 1$, $\zeta = 1$,
$R_{s1}^{\mathrm{th}} = 0$, $\lambda_1 = 2$, $\lambda_2 = 1$, all standing assumptions hold,
$Z_1 \zeta = 5 > 1 / 4 = \alpha$, $x_{\mathrm{pole},1} = 22 / 95 > 0$, and `imperfectRatioSOP1`
exceeds `imperfectIntegralSOP1` by the exact pole tail $\exp(-11 / 95)$. -/
theorem imperfectRatioSOP1_pole_witness :
    let α : ℝ := 1 / 4
    let ρ_t : ℝ := 10
    let γ_th : ℝ := 1
    let ζ : ℝ := 1
    let Rth1 : ℝ := 0
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) ∧ α < Z1 α γ_th ρ_t * ζ ∧
      imperfectPole1 α ρ_t γ_th ζ = 22 / 95 ∧ 0 < imperfectPole1 α ρ_t γ_th ζ ∧
      imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
        imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
          imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
        Real.exp (-11 / 95) := by
  intro α ρ_t γ_th ζ Rth1 lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) := by norm_num [α, ρ_t, γ_th, ζ, Rth1, lam₁, lam₂]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩⟩
  have h₁ : 0 < lam₁ := h₂.trans h₂₁
  have hZ : α < Z1 α γ_th ρ_t * ζ := by rw [Z1_def]; norm_num [α, γ_th, ρ_t, ζ]
  have hpole : imperfectPole1 α ρ_t γ_th ζ = 22 / 95 := by
    rw [imperfectPole1_def, Z1_def]; norm_num [α, ρ_t, γ_th, ζ]
  have hgap :
      imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
          imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
        Real.exp (-11 / 95) := by
    rw [imperfectRatioSOP1_eq_integral_add_pole hα₀ hα₁.le hρ hγ.le hζ.le hR hZ h₁ h₂, hpole]
    ring_nf; norm_num [lam₁]
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩, hZ, hpole,
    imperfectPole1_pos hρ hγ.le hζ.le hZ,
    imperfectIntegralSOP1_lt_imperfectRatioSOP1 hα₀ hα₁.le hρ hγ.le hζ.le hR hZ h₁ h₂, hgap⟩

/-- Concrete rational parameter pole witness on `rayleighChannelLaw` for Equation
`\label{SOP_2i}`: at $\alpha = 3 / 4$, $\rho_t = 10$, $\gamma_{\mathrm{th}} = 1$, $\zeta = 1$,
$R_{s2}^{\mathrm{th}} = 0$, $\lambda_1 = 2$, $\lambda_2 = 1$, all standing assumptions hold,
$Z_2 \zeta = 5 > 1 / 4 = 1 - \alpha$, $x_{\mathrm{pole},2} = 22 / 95 > 0$, and
`imperfectRatioSOP2` exceeds `imperfectIntegralSOP2` by the exact pole tail $\exp(-22 / 95)$. -/
theorem imperfectRatioSOP2_pole_witness :
    let α : ℝ := 3 / 4
    let ρ_t : ℝ := 10
    let γ_th : ℝ := 1
    let ζ : ℝ := 1
    let Rth2 : ℝ := 0
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth2 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) ∧ 1 - α < Z2 α γ_th ρ_t * ζ ∧
      imperfectPole2 α ρ_t γ_th ζ = 22 / 95 ∧ 0 < imperfectPole2 α ρ_t γ_th ζ ∧
      imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ <
        imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ ∧
      imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ -
          imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
        Real.exp (-22 / 95) := by
  intro α ρ_t γ_th ζ Rth2 lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth2 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) := by norm_num [α, ρ_t, γ_th, ζ, Rth2, lam₁, lam₂]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩⟩
  have h₁ : 0 < lam₁ := h₂.trans h₂₁
  have hZ : 1 - α < Z2 α γ_th ρ_t * ζ := by rw [Z2_def]; norm_num [α, γ_th, ρ_t, ζ]
  have hpole : imperfectPole2 α ρ_t γ_th ζ = 22 / 95 := by
    rw [imperfectPole2_def, Z2_def]; norm_num [α, ρ_t, γ_th, ζ]
  have hgap :
      imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ -
          imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
        Real.exp (-22 / 95) := by
    rw [imperfectRatioSOP2_eq_integral_add_pole hα₀.le hα₁ hρ hγ.le hζ.le hR hZ h₁ h₂, hpole]
    ring_nf; norm_num [lam₂]
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩, hZ, hpole,
    imperfectPole2_pos hρ hγ.le hζ.le hZ,
    imperfectIntegralSOP2_lt_imperfectRatioSOP2 hα₀.le hα₁ hρ hγ.le hζ.le hR hZ h₁ h₂, hgap⟩

/-- Section `\label{section7}`-compatible pole witness on `rayleighChannelLaw` for Equation
`\label{SOP_1i}`: retaining $d_1 = 50$, $d_2 = 100$, $L_c = 1$, $e = 3$,
$\gamma_{\mathrm{th}} = 1$, $R_{s1}^{\mathrm{th}} = 0.1$, and $\alpha = 0.33$ with moderate
$\rho_t = 100$ and $\zeta = 1$ yields $Z_1 \zeta = 34 > 0.33 = \alpha$, positive pole
$x_{\mathrm{pole},1} > 0$, and `imperfectIntegralSOP1 < imperfectRatioSOP1`. -/
theorem imperfectRatioSOP1_pole_section5_compatible :
    let α : ℝ := 33 / 100
    let d₁ : ℝ := 50
    let d₂ : ℝ := 100
    let Lc : ℝ := 1
    let e : ℝ := 3
    let ρ_t : ℝ := 100
    let γ_th : ℝ := 1
    let ζ : ℝ := 1
    let Rth1 : ℝ := 1 / 10
    let lam₁ : ℝ := pathLossMean Lc e d₁
    let lam₂ : ℝ := pathLossMean Lc e d₂
    (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 ∧
      (0 < lam₂ ∧ lam₂ < lam₁) ∧ α < Z1 α γ_th ρ_t * ζ ∧
      0 < imperfectPole1 α ρ_t γ_th ζ ∧
      imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
        imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
          imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
        Real.exp (-imperfectPole1 α ρ_t γ_th ζ / lam₁) := by
  intro α d₁ d₂ Lc e ρ_t γ_th ζ Rth1 lam₁ lam₂
  have hstd : (0 < α ∧ α < 1) ∧ 0 < ρ_t ∧ 0 < γ_th ∧ 0 < ζ ∧ 0 ≤ Rth1 := by
    norm_num [α, ρ_t, γ_th, ζ, Rth1]
  rcases hstd with ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR⟩
  have h₂ : 0 < lam₂ := pathLossMean_pos (by norm_num [Lc]) (by norm_num [d₂])
  have h₂₁ : lam₂ < lam₁ := pathLossMean_strictAnti_dist (by norm_num [Lc])
    (by norm_num [e]) (by norm_num [d₁]) (by norm_num [d₁, d₂])
  have h₁ : 0 < lam₁ := h₂.trans h₂₁
  have hZ : α < Z1 α γ_th ρ_t * ζ := by rw [Z1_def]; norm_num [α, γ_th, ρ_t, ζ]
  have hgap :
      imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
          imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
        Real.exp (-imperfectPole1 α ρ_t γ_th ζ / lam₁) := by
    rw [imperfectRatioSOP1_eq_integral_add_pole hα₀ hα₁.le hρ hγ.le hζ.le hR hZ h₁ h₂]
    ring
  exact ⟨⟨hα₀, hα₁⟩, hρ, hγ, hζ, hR, ⟨h₂, h₂₁⟩, hZ,
    imperfectPole1_pos hρ hγ.le hζ.le hZ,
    imperfectIntegralSOP1_lt_imperfectRatioSOP1 hα₀ hα₁.le hρ hγ.le hζ.le hR hZ h₁ h₂, hgap⟩

end DiscrepancyTwoWitnesses

end Papers.arxiv_2308_08804

end
