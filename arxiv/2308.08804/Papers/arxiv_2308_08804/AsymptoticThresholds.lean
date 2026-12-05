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

public import Papers.arxiv_2308_08804.WeakAndProposedThresholds

/-!
# High-SNR Asymptotic Outage Coefficients, Dominance Bounds, and Root Limits

Formalizes the Section 4.2 high-SNR asymptotic quadratic coefficients and roots of
`arXiv:2308.08804v1`, strict dominance bounds $W_n(y) < \widehat{W}_n$ and
$W_n^p(y) < \widehat{W}_n^p$, and pointwise high-SNR limits
$\lim_{\rho_t \to \infty} W_n(\rho_t, y) = \lim_{\rho_t \to \infty} \widehat{W}_n(\rho_t)$.

## Main declarations

* `Papers.«arxiv-2308.08804».quadA1Asy`, `Papers.«arxiv-2308.08804».quadB1Asy`,
  `Papers.«arxiv-2308.08804».quadC1Asy`, `Papers.«arxiv-2308.08804».quadW1Asy`,
  `Papers.«arxiv-2308.08804».quadA2Asy`, `Papers.«arxiv-2308.08804».quadB2Asy`,
  `Papers.«arxiv-2308.08804».quadC2Asy`, `Papers.«arxiv-2308.08804».quadW2Asy`: high-SNR
  asymptotic quadratic coefficients and positive roots.
* `Papers.«arxiv-2308.08804».perfectW1Asy`, `Papers.«arxiv-2308.08804».perfectW2Asy`: high-SNR
  perfect-SIC outage thresholds, with `quadW1_lt_quadW1Asy`, `quadW2_lt_quadW2Asy`,
  `perfectW1_lt_perfectW1Asy`, and `perfectW2_lt_perfectW2Asy`.
* `Papers.«arxiv-2308.08804».quadW1Limit`, `Papers.«arxiv-2308.08804».quadW2Limit`,
  `Papers.«arxiv-2308.08804».tendsto_quadW1Asy_atTop`,
  `Papers.«arxiv-2308.08804».tendsto_quadW1_atTop`,
  `Papers.«arxiv-2308.08804».tendsto_quadW2Asy_atTop`,
  `Papers.«arxiv-2308.08804».tendsto_quadW2_atTop`,
  `Papers.«arxiv-2308.08804».tendsto_perfectW1_atTop`,
  `Papers.«arxiv-2308.08804».tendsto_perfectW2_atTop`: high-SNR limits as $\rho_t \to \infty$.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Section `\label{section5}`):

* High-SNR asymptotic quadratic coefficients and roots (`\label{sop1_asy_i}`, `\label{A1B1C1_asy}`,
  `\label{sop2_asy_i}`, `\label{A2B2C2_asy}`): `quadA1Asy`–`quadW2Asy`, `perfectW1Asy`,
  `perfectW2Asy`, and high-SNR root convergence theorems.

## Formalization notes

In Equations `\label{A1B1C1_asy}` and `\label{A2B2C2_asy}`, the third lines write typographical
`C_1 = ...` and `C_2 = ...` for the asymptotic constant coefficients $\widehat{C}_1$ and
$\widehat{C}_2$ referenced on lines 303 and 334.
-/

public section

namespace Papers.arxiv_2308_08804

open Filter Topology

section AsymptoticCoefficients

private lemma quad_posRoot_pos' {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    0 < (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hsq : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hlt : |b| < Real.sqrt (b ^ 2 - 4 * a * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hsq
  exact div_pos (by linarith [le_abs_self b]) (by positivity)

private lemma quad_eq_mul_roots' {a b c x : ℝ} (ha : a ≠ 0) (hdisc : 0 ≤ b ^ 2 - 4 * a * c) :
    a * x ^ 2 + b * x + c =
      a * (x - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
        (x - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
  have h1 : x - (-b - s) / (2 * a) = (2 * a * x + b + s) / (2 * a) := by field_simp; ring
  have h2 : x - (-b + s) / (2 * a) = (2 * a * x + b - s) / (2 * a) := by field_simp; ring
  rw [h1, h2]
  calc a * x ^ 2 + b * x + c
      = ((2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by field_simp; ring
    _ = ((2 * a * x + b) ^ 2 - s ^ 2) / (4 * a) := by rw [hs]
    _ = a * ((2 * a * x + b + s) / (2 * a)) * ((2 * a * x + b - s) / (2 * a)) := by
          field_simp; ring

private lemma quad_lt_posRoot_of_lt_zero {a b c x : ℝ} (ha : 0 < a) (hc : c < 0)
    (hx : 0 ≤ x) (hlt : a * x ^ 2 + b * x + c < 0) :
    x < (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hdisc : 0 < b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  have hv_neg : (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) < 0 := by
    have hlt' : |b| < Real.sqrt (b ^ 2 - 4 * a * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
    exact div_neg_of_neg_of_pos (by linarith [neg_le_abs b]) (by positivity)
  have hvx : 0 < x - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) :=
    sub_pos.mpr (hv_neg.trans_le hx)
  rw [quad_eq_mul_roots' ha.ne' hdisc.le] at hlt
  have hneg : x - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) < 0 :=
    neg_of_mul_neg_right hlt (mul_pos ha hvx).le
  exact sub_neg.mp hneg

/-- High-SNR asymptotic leading coefficient $\widehat{A}_1 = \alpha^2 \rho_t^3 (1 - \alpha)$
for strong user $U_1$. -/
noncomputable def quadA1Asy (α ρ_t : ℝ) : ℝ := α ^ 2 * ρ_t ^ 3 * (1 - α)

theorem quadA1Asy_def (α ρ_t : ℝ) : quadA1Asy α ρ_t = α ^ 2 * ρ_t ^ 3 * (1 - α) := by rfl

/-- High-SNR asymptotic linear coefficient $\widehat{B}_1$ for strong user $U_1$. -/
noncomputable def quadB1Asy (α ρ_t γ_th ζ Pi₁ : ℝ) : ℝ :=
  (α + (Pi₁ - 1) * (1 - α) * ζ * ρ_t - (Pi₁ - 1) * γ_th * α * ζ * ρ_t - (Pi₁ - 1) * α) *
      (1 - α) * ρ_t ^ 2 +
    ((1 - α) * ζ * ρ_t - α * γ_th * ζ * ρ_t - α) * Pi₁ * α * ρ_t ^ 2

theorem quadB1Asy_def (α ρ_t γ_th ζ Pi₁ : ℝ) :
    quadB1Asy α ρ_t γ_th ζ Pi₁ =
      (α + (Pi₁ - 1) * (1 - α) * ζ * ρ_t - (Pi₁ - 1) * γ_th * α * ζ * ρ_t - (Pi₁ - 1) * α) *
          (1 - α) * ρ_t ^ 2 +
        ((1 - α) * ζ * ρ_t - α * γ_th * ζ * ρ_t - α) * Pi₁ * α * ρ_t ^ 2 := by rfl

/-- High-SNR asymptotic constant coefficient $\widehat{C}_1$ for strong user $U_1$. -/
noncomputable def quadC1Asy (α ρ_t γ_th ζ Pi₁ : ℝ) : ℝ :=
  (-(Pi₁ - 1) * γ_th * ζ * ρ_t - (Pi₁ - 1)) * (1 - α) * ρ_t -
    Pi₁ * α * γ_th * ζ * ρ_t ^ 2 - Pi₁ * α * ρ_t

theorem quadC1Asy_def (α ρ_t γ_th ζ Pi₁ : ℝ) :
    quadC1Asy α ρ_t γ_th ζ Pi₁ =
      (-(Pi₁ - 1) * γ_th * ζ * ρ_t - (Pi₁ - 1)) * (1 - α) * ρ_t -
        Pi₁ * α * γ_th * ζ * ρ_t ^ 2 - Pi₁ * α * ρ_t := by rfl

/-- High-SNR asymptotic positive root $\widehat{W}_1 =
\frac{-\widehat{B}_1 + \sqrt{\widehat{B}_1^2 - 4 \widehat{A}_1 \widehat{C}_1}}{2 \widehat{A}_1}$
for strong user $U_1$. -/
noncomputable def quadW1Asy (α ρ_t γ_th ζ Pi₁ : ℝ) : ℝ :=
  (-quadB1Asy α ρ_t γ_th ζ Pi₁ +
      Real.sqrt
        (quadB1Asy α ρ_t γ_th ζ Pi₁ ^ 2 - 4 * quadA1Asy α ρ_t * quadC1Asy α ρ_t γ_th ζ Pi₁)) /
    (2 * quadA1Asy α ρ_t)

theorem quadW1Asy_def (α ρ_t γ_th ζ Pi₁ : ℝ) :
    quadW1Asy α ρ_t γ_th ζ Pi₁ =
      (-quadB1Asy α ρ_t γ_th ζ Pi₁ +
          Real.sqrt
            (quadB1Asy α ρ_t γ_th ζ Pi₁ ^ 2 -
              4 * quadA1Asy α ρ_t * quadC1Asy α ρ_t γ_th ζ Pi₁)) /
        (2 * quadA1Asy α ρ_t) := by rfl

/-- High-SNR asymptotic leading coefficient $\widehat{A}_2 = (1 - \alpha)^2 \rho_t^3 \alpha$
for weak user $U_2$. -/
noncomputable def quadA2Asy (α ρ_t : ℝ) : ℝ := (1 - α) ^ 2 * ρ_t ^ 3 * α

theorem quadA2Asy_def (α ρ_t : ℝ) : quadA2Asy α ρ_t = (1 - α) ^ 2 * ρ_t ^ 3 * α := by rfl

/-- High-SNR asymptotic linear coefficient $\widehat{B}_2$ for weak user $U_2$. -/
noncomputable def quadB2Asy (α ρ_t γ_th ζ Pi₂ : ℝ) : ℝ :=
  ((1 - α) + (Pi₂ - 1) * α * ζ * ρ_t - (Pi₂ - 1) * γ_th * (1 - α) * ζ * ρ_t -
        (Pi₂ - 1) * (1 - α)) * α * ρ_t ^ 2 +
    (α * ζ * ρ_t - (1 - α) * γ_th * ζ * ρ_t - (1 - α)) * Pi₂ * (1 - α) * ρ_t ^ 2

theorem quadB2Asy_def (α ρ_t γ_th ζ Pi₂ : ℝ) :
    quadB2Asy α ρ_t γ_th ζ Pi₂ =
      ((1 - α) + (Pi₂ - 1) * α * ζ * ρ_t - (Pi₂ - 1) * γ_th * (1 - α) * ζ * ρ_t -
            (Pi₂ - 1) * (1 - α)) * α * ρ_t ^ 2 +
        (α * ζ * ρ_t - (1 - α) * γ_th * ζ * ρ_t - (1 - α)) * Pi₂ * (1 - α) * ρ_t ^ 2 := by rfl

/-- High-SNR asymptotic constant coefficient $\widehat{C}_2$ for weak user $U_2$. -/
noncomputable def quadC2Asy (α ρ_t γ_th ζ Pi₂ : ℝ) : ℝ :=
  (-(Pi₂ - 1) * γ_th * ζ * ρ_t - (Pi₂ - 1)) * α * ρ_t -
    Pi₂ * (1 - α) * γ_th * ζ * ρ_t ^ 2 - Pi₂ * (1 - α) * ρ_t

theorem quadC2Asy_def (α ρ_t γ_th ζ Pi₂ : ℝ) :
    quadC2Asy α ρ_t γ_th ζ Pi₂ =
      (-(Pi₂ - 1) * γ_th * ζ * ρ_t - (Pi₂ - 1)) * α * ρ_t -
        Pi₂ * (1 - α) * γ_th * ζ * ρ_t ^ 2 - Pi₂ * (1 - α) * ρ_t := by rfl

/-- High-SNR asymptotic positive root $\widehat{W}_2 =
\frac{-\widehat{B}_2 + \sqrt{\widehat{B}_2^2 - 4 \widehat{A}_2 \widehat{C}_2}}{2 \widehat{A}_2}$
for weak user $U_2$. -/
noncomputable def quadW2Asy (α ρ_t γ_th ζ Pi₂ : ℝ) : ℝ :=
  (-quadB2Asy α ρ_t γ_th ζ Pi₂ +
      Real.sqrt
        (quadB2Asy α ρ_t γ_th ζ Pi₂ ^ 2 - 4 * quadA2Asy α ρ_t * quadC2Asy α ρ_t γ_th ζ Pi₂)) /
    (2 * quadA2Asy α ρ_t)

theorem quadW2Asy_def (α ρ_t γ_th ζ Pi₂ : ℝ) :
    quadW2Asy α ρ_t γ_th ζ Pi₂ =
      (-quadB2Asy α ρ_t γ_th ζ Pi₂ +
          Real.sqrt
            (quadB2Asy α ρ_t γ_th ζ Pi₂ ^ 2 -
              4 * quadA2Asy α ρ_t * quadC2Asy α ρ_t γ_th ζ Pi₂)) /
        (2 * quadA2Asy α ρ_t) := by rfl

/-- High-SNR perfect-SIC outage threshold $\widehat{W}_1^p =
\frac{\Pi_1 - 1 + \alpha}{\alpha (1 - \alpha) \rho_t}$ for strong user $U_1$. -/
noncomputable def perfectW1Asy (α ρ_t Pi₁ : ℝ) : ℝ :=
  (Pi₁ - 1 + α) / (α * (1 - α) * ρ_t)

theorem perfectW1Asy_def (α ρ_t Pi₁ : ℝ) :
    perfectW1Asy α ρ_t Pi₁ = (Pi₁ - 1 + α) / (α * (1 - α) * ρ_t) := by rfl

/-- High-SNR perfect-SIC outage threshold $\widehat{W}_2^p =
\frac{\Pi_2 - \alpha}{\alpha (1 - \alpha) \rho_t}$ for weak user $U_2$. -/
noncomputable def perfectW2Asy (α ρ_t Pi₂ : ℝ) : ℝ :=
  (Pi₂ - α) / (α * (1 - α) * ρ_t)

theorem perfectW2Asy_def (α ρ_t Pi₂ : ℝ) :
    perfectW2Asy α ρ_t Pi₂ = (Pi₂ - α) / (α * (1 - α) * ρ_t) := by rfl

/-- Exchange symmetry $\widehat{A}_2(\alpha) = \widehat{A}_1(1 - \alpha)$. -/
theorem quadA2Asy_eq_quadA1Asy (α ρ_t : ℝ) :
    quadA2Asy α ρ_t = quadA1Asy (1 - α) ρ_t := by
  rw [quadA2Asy_def, quadA1Asy_def, sub_sub_cancel]

/-- Exchange symmetry $\widehat{B}_2(\alpha) = \widehat{B}_1(1 - \alpha)$. -/
theorem quadB2Asy_eq_quadB1Asy (α ρ_t γ_th ζ Pi₂ : ℝ) :
    quadB2Asy α ρ_t γ_th ζ Pi₂ = quadB1Asy (1 - α) ρ_t γ_th ζ Pi₂ := by
  rw [quadB2Asy_def, quadB1Asy_def, sub_sub_cancel]

/-- Exchange symmetry $\widehat{C}_2(\alpha) = \widehat{C}_1(1 - \alpha)$. -/
theorem quadC2Asy_eq_quadC1Asy (α ρ_t γ_th ζ Pi₂ : ℝ) :
    quadC2Asy α ρ_t γ_th ζ Pi₂ = quadC1Asy (1 - α) ρ_t γ_th ζ Pi₂ := by
  rw [quadC2Asy_def, quadC1Asy_def, sub_sub_cancel]

/-- Exchange symmetry $\widehat{W}_2(\alpha) = \widehat{W}_1(1 - \alpha)$. -/
theorem quadW2Asy_eq_quadW1Asy (α ρ_t γ_th ζ Pi₂ : ℝ) :
    quadW2Asy α ρ_t γ_th ζ Pi₂ = quadW1Asy (1 - α) ρ_t γ_th ζ Pi₂ := by
  rw [quadW2Asy_def, quadW1Asy_def, quadA2Asy_eq_quadA1Asy, quadB2Asy_eq_quadB1Asy,
    quadC2Asy_eq_quadC1Asy]

/-- Exchange symmetry $\widehat{W}_2^p(\alpha) = \widehat{W}_1^p(1 - \alpha)$. -/
theorem perfectW2Asy_eq_perfectW1Asy (α ρ_t Pi₂ : ℝ) :
    perfectW2Asy α ρ_t Pi₂ = perfectW1Asy (1 - α) ρ_t Pi₂ := by
  rw [perfectW2Asy_def, perfectW1Asy_def]
  ring

/-- Positivity of high-SNR asymptotic coefficient $\widehat{A}_1$ for $\alpha \in (0, 1)$
and $\rho_t > 0$. -/
theorem quadA1Asy_pos {α ρ_t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) :
    0 < quadA1Asy α ρ_t := by
  rw [quadA1Asy_def]
  exact mul_pos (mul_pos (sq_pos_of_pos hα₀) (pow_pos hρ 3)) (sub_pos.mpr hα₁)

/-- Positivity of high-SNR asymptotic coefficient $\widehat{A}_2$ for $\alpha \in (0, 1)$
and $\rho_t > 0$. -/
theorem quadA2Asy_pos {α ρ_t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) :
    0 < quadA2Asy α ρ_t := by
  rw [quadA2Asy_eq_quadA1Asy]
  exact quadA1Asy_pos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ

/-- Negativity of high-SNR asymptotic coefficient $\widehat{C}_1$ for $\alpha \in (0, 1]$,
$\rho_t > 0$, $\gamma_{\mathrm{th}} \ge 0$, $\zeta \ge 0$, and $\Pi_1 \ge 1$. -/
theorem quadC1Asy_neg {α ρ_t γ_th ζ Pi₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) :
    quadC1Asy α ρ_t γ_th ζ Pi₁ < 0 := by
  rw [quadC1Asy_def]
  have h1 : (-(Pi₁ - 1) * γ_th * ζ * ρ_t - (Pi₁ - 1)) * (1 - α) * ρ_t ≤ 0 := by
    have hm : 0 ≤ (Pi₁ - 1) * γ_th * ζ * ρ_t :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hPi) hγ) hζ) hρ.le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hα₁)) hρ.le
  have h2 : 0 ≤ Pi₁ * α * γ_th * ζ * ρ_t ^ 2 := by positivity
  have h3 : 0 < Pi₁ * α * ρ_t := by positivity
  linarith

/-- Negativity of high-SNR asymptotic coefficient $\widehat{C}_2$ for $\alpha \in [0, 1)$,
$\rho_t > 0$, $\gamma_{\mathrm{th}} \ge 0$, $\zeta \ge 0$, and $\Pi_2 \ge 1$. -/
theorem quadC2Asy_neg {α ρ_t γ_th ζ Pi₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) :
    quadC2Asy α ρ_t γ_th ζ Pi₂ < 0 := by
  rw [quadC2Asy_eq_quadC1Asy]
  exact quadC1Asy_neg (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi

/-- Positivity of high-SNR asymptotic root $\widehat{W}_1$ for $\alpha \in (0, 1)$, $\rho_t > 0$,
$\gamma_{\mathrm{th}} \ge 0$, $\zeta \ge 0$, and $\Pi_1 \ge 1$. -/
theorem quadW1Asy_pos {α ρ_t γ_th ζ Pi₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) :
    0 < quadW1Asy α ρ_t γ_th ζ Pi₁ := by
  rw [quadW1Asy_def]
  exact quad_posRoot_pos' (quadA1Asy_pos hα₀ hα₁ hρ) (quadC1Asy_neg hα₀ hα₁.le hρ hγ hζ hPi)

/-- Positivity of high-SNR asymptotic root $\widehat{W}_2$ for $\alpha \in (0, 1)$, $\rho_t > 0$,
$\gamma_{\mathrm{th}} \ge 0$, $\zeta \ge 0$, and $\Pi_2 \ge 1$. -/
theorem quadW2Asy_pos {α ρ_t γ_th ζ Pi₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) :
    0 < quadW2Asy α ρ_t γ_th ζ Pi₂ := by
  rw [quadW2Asy_eq_quadW1Asy]
  exact quadW1Asy_pos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi

/-- Positivity of high-SNR asymptotic perfect-SIC threshold $\widehat{W}_1^p$. -/
theorem perfectW1Asy_pos {α ρ_t Pi₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hPi : 1 ≤ Pi₁) :
    0 < perfectW1Asy α ρ_t Pi₁ := by
  rw [perfectW1Asy_def]
  exact div_pos (by linarith) (mul_pos (mul_pos hα₀ (sub_pos.mpr hα₁)) hρ)

/-- Positivity of high-SNR asymptotic perfect-SIC threshold $\widehat{W}_2^p$. -/
theorem perfectW2Asy_pos {α ρ_t Pi₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hPi : 1 ≤ Pi₂) :
    0 < perfectW2Asy α ρ_t Pi₂ := by
  rw [perfectW2Asy_eq_perfectW1Asy]
  exact perfectW1Asy_pos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hPi

/-- Asymptotic root equation $\widehat{A}_1 \widehat{W}_1^2 + \widehat{B}_1 \widehat{W}_1 +
\widehat{C}_1 = 0$ at $x = \widehat{W}_1$. -/
theorem quad1Asy_eq_zero_at_quadW1Asy {α ρ_t γ_th ζ Pi₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) :
    quadA1Asy α ρ_t * quadW1Asy α ρ_t γ_th ζ Pi₁ ^ 2 +
        quadB1Asy α ρ_t γ_th ζ Pi₁ * quadW1Asy α ρ_t γ_th ζ Pi₁ +
        quadC1Asy α ρ_t γ_th ζ Pi₁ = 0 := by
  have ha := quadA1Asy_pos hα₀ hα₁ hρ
  have hc := quadC1Asy_neg hα₀ hα₁.le hρ hγ hζ hPi
  have hdisc : 0 ≤ quadB1Asy α ρ_t γ_th ζ Pi₁ ^ 2 -
      4 * quadA1Asy α ρ_t * quadC1Asy α ρ_t γ_th ζ Pi₁ := by
    nlinarith [sq_nonneg (quadB1Asy α ρ_t γ_th ζ Pi₁)]
  rw [quad_eq_mul_roots' ha.ne' hdisc, ← quadW1Asy_def, sub_self, mul_zero]

/-- Asymptotic root equation $\widehat{A}_2 \widehat{W}_2^2 + \widehat{B}_2 \widehat{W}_2 +
\widehat{C}_2 = 0$ at $x = \widehat{W}_2$. -/
theorem quad2Asy_eq_zero_at_quadW2Asy {α ρ_t γ_th ζ Pi₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) :
    quadA2Asy α ρ_t * quadW2Asy α ρ_t γ_th ζ Pi₂ ^ 2 +
        quadB2Asy α ρ_t γ_th ζ Pi₂ * quadW2Asy α ρ_t γ_th ζ Pi₂ +
        quadC2Asy α ρ_t γ_th ζ Pi₂ = 0 := by
  rw [quadA2Asy_eq_quadA1Asy, quadB2Asy_eq_quadB1Asy, quadC2Asy_eq_quadC1Asy,
    quadW2Asy_eq_quadW1Asy]
  exact quad1Asy_eq_zero_at_quadW1Asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi

/-- Strict dominance $W_1(y) < \widehat{W}_1$ for all $y > 0$. -/
theorem quadW1_lt_quadW1Asy {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    quadW1 α ρ_t γ_th ζ Pi₁ y < quadW1Asy α ρ_t γ_th ζ Pi₁ := by
  set x := quadW1 α ρ_t γ_th ζ Pi₁ y
  have hx : 0 < x := quadW1_pos hα₀ hα₁.le hρ hγ hζ hPi hy
  have hd : 0 < denom1 α ρ_t γ_th ζ x := denom1_pos_at_quadW1 hα₀ hα₁.le hρ hγ hζ hPi hy
  have hK : 0 < K1 α ρ_t y := K1_pos hα₁.le hρ.le hy.le
  have hax : α * x * ρ_t + 1 ≠ 0 := by positivity
  have hid_ex : quadA1 α ρ_t y * x ^ 2 + quadB1 α ρ_t γ_th ζ Pi₁ y * x +
      quadC1 α ρ_t γ_th ζ Pi₁ y =
      K1 α ρ_t y * α * x * ρ_t * (α * x * ρ_t + 1) -
        ((Pi₁ - 1) * K1 α ρ_t y + Pi₁ * y * α * ρ_t) * denom1 α ρ_t γ_th ζ x := by
    rw [denom1_eq_linear hρ.ne' hax, Z1_def, quadA1_def, quadB1_def, quadC1_def, K1_def]
    ring
  have hzero := quad1_eq_zero_at_quadW1 hα₀ hα₁.le hρ hγ hζ hPi hy
  have hid_asy : quadA1Asy α ρ_t * x ^ 2 + quadB1Asy α ρ_t γ_th ζ Pi₁ * x +
      quadC1Asy α ρ_t γ_th ζ Pi₁ =
      ρ_t * ((1 - α) * α * ρ_t * x * (α * x * ρ_t + 1) -
        (Pi₁ - 1 + α) * denom1 α ρ_t γ_th ζ x) := by
    rw [denom1_eq_linear hρ.ne' hax, Z1_def, quadA1Asy_def, quadB1Asy_def, quadC1Asy_def]
    ring
  have hprod : K1 α ρ_t y * (quadA1Asy α ρ_t * x ^ 2 + quadB1Asy α ρ_t γ_th ζ Pi₁ * x +
      quadC1Asy α ρ_t γ_th ζ Pi₁) = -α * Pi₁ * ρ_t * denom1 α ρ_t γ_th ζ x := by
    have hmul : K1 α ρ_t y * α * x * ρ_t * (α * x * ρ_t + 1) =
        ((Pi₁ - 1) * K1 α ρ_t y + Pi₁ * y * α * ρ_t) * denom1 α ρ_t γ_th ζ x := by
      linarith
    calc K1 α ρ_t y * (quadA1Asy α ρ_t * x ^ 2 + quadB1Asy α ρ_t γ_th ζ Pi₁ * x +
            quadC1Asy α ρ_t γ_th ζ Pi₁)
        = ρ_t * ((1 - α) * (K1 α ρ_t y * α * x * ρ_t * (α * x * ρ_t + 1)) -
            K1 α ρ_t y * (Pi₁ - 1 + α) * denom1 α ρ_t γ_th ζ x) := by
            rw [hid_asy]; ring
      _ = ρ_t * ((1 - α) * (((Pi₁ - 1) * K1 α ρ_t y + Pi₁ * y * α * ρ_t) *
            denom1 α ρ_t γ_th ζ x) -
            K1 α ρ_t y * (Pi₁ - 1 + α) * denom1 α ρ_t γ_th ζ x) := by rw [hmul]
      _ = -α * Pi₁ * ρ_t * denom1 α ρ_t γ_th ζ x := by rw [K1_def]; ring
  have hneg : quadA1Asy α ρ_t * x ^ 2 + quadB1Asy α ρ_t γ_th ζ Pi₁ * x +
      quadC1Asy α ρ_t γ_th ζ Pi₁ < 0 := by
    have hrhs : -α * Pi₁ * ρ_t * denom1 α ρ_t γ_th ζ x < 0 := by
      have hp : 0 < α * Pi₁ * ρ_t * denom1 α ρ_t γ_th ζ x := by positivity
      linarith
    exact neg_of_mul_neg_right (hprod ▸ hrhs) hK.le
  rw [quadW1Asy_def]
  exact quad_lt_posRoot_of_lt_zero (quadA1Asy_pos hα₀ hα₁ hρ)
    (quadC1Asy_neg hα₀ hα₁.le hρ hγ hζ hPi) hx.le hneg

/-- Strict dominance $W_2(y) < \widehat{W}_2$ for all $y > 0$. -/
theorem quadW2_lt_quadW2Asy {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    quadW2 α ρ_t γ_th ζ Pi₂ y < quadW2Asy α ρ_t γ_th ζ Pi₂ := by
  rw [quadW2_eq_quadW1, quadW2Asy_eq_quadW1Asy]
  exact quadW1_lt_quadW1Asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi hy

/-- Strict dominance $W_1^p(y) < \widehat{W}_1^p$ for $\alpha \in (0, 1)$, $\rho_t > 0$,
$\Pi_1 \ge 1$, and $y \ge 0$. -/
theorem perfectW1_lt_perfectW1Asy {α ρ_t Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hPi : 1 ≤ Pi₁) (hy : 0 ≤ y) :
    perfectW1 α ρ_t Pi₁ y < perfectW1Asy α ρ_t Pi₁ := by
  rw [perfectW1_def, perfectW1Asy_def]
  have h12 : sinr12 α ρ_t y < α / (1 - α) := sinr12_lt_div hα₀ hα₁ hρ hy
  have h1 : 1 + sinr12 α ρ_t y < 1 / (1 - α) := by
    have heq : 1 + α / (1 - α) = 1 / (1 - α) := by field_simp [sub_ne_zero.mpr hα₁.ne']; ring
    linarith
  have hmul : Pi₁ * (1 + sinr12 α ρ_t y) - 1 < (Pi₁ - 1 + α) / (1 - α) := by
    have heq : Pi₁ * (1 / (1 - α)) - 1 = (Pi₁ - 1 + α) / (1 - α) := by
      field_simp [sub_ne_zero.mpr hα₁.ne']; ring
    nlinarith
  have hdiv : (Pi₁ * (1 + sinr12 α ρ_t y) - 1) / (α * ρ_t) <
      ((Pi₁ - 1 + α) / (1 - α)) / (α * ρ_t) :=
    div_lt_div_of_pos_right hmul (mul_pos hα₀ hρ)
  have hrhs : ((Pi₁ - 1 + α) / (1 - α)) / (α * ρ_t) = (Pi₁ - 1 + α) / (α * (1 - α) * ρ_t) := by
    rw [div_div]
    ring
  linarith

/-- Strict dominance $W_2^p(y) < \widehat{W}_2^p$ for $\alpha \in (0, 1)$, $\rho_t > 0$,
$\Pi_2 \ge 1$, and $y \ge 0$. -/
theorem perfectW2_lt_perfectW2Asy {α ρ_t Pi₂ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hPi : 1 ≤ Pi₂) (hy : 0 ≤ y) :
    perfectW2 α ρ_t Pi₂ y < perfectW2Asy α ρ_t Pi₂ := by
  rw [perfectW2_eq_perfectW1, perfectW2Asy_eq_perfectW1Asy]
  exact perfectW1_lt_perfectW1Asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hPi hy

end AsymptoticCoefficients

section HighSNRRootLimits

/-- High-SNR asymptotic limit $\lim_{\rho_t \to \infty} W_1(\rho_t, y) =
\lim_{\rho_t \to \infty} \widehat{W}_1(\rho_t)$ for strong user $U_1$. -/
noncomputable def quadW1Limit (α γ_th ζ Pi₁ : ℝ) : ℝ :=
  max 0 ((Pi₁ - 1 + α) * (α * γ_th - (1 - α)) * ζ / ((1 - α) * α ^ 2))

theorem quadW1Limit_def (α γ_th ζ Pi₁ : ℝ) :
    quadW1Limit α γ_th ζ Pi₁ =
      max 0 ((Pi₁ - 1 + α) * (α * γ_th - (1 - α)) * ζ / ((1 - α) * α ^ 2)) := by rfl

/-- High-SNR asymptotic limit $\lim_{\rho_t \to \infty} W_2(\rho_t, y) =
\lim_{\rho_t \to \infty} \widehat{W}_2(\rho_t)$ for weak user $U_2$. -/
noncomputable def quadW2Limit (α γ_th ζ Pi₂ : ℝ) : ℝ :=
  max 0 ((Pi₂ - α) * ((1 - α) * γ_th - α) * ζ / (α * (1 - α) ^ 2))

theorem quadW2Limit_def (α γ_th ζ Pi₂ : ℝ) :
    quadW2Limit α γ_th ζ Pi₂ =
      max 0 ((Pi₂ - α) * ((1 - α) * γ_th - α) * ζ / (α * (1 - α) ^ 2)) := by rfl

/-- Exchange symmetry $W_{2,\infty}(\alpha) = W_{1,\infty}(1 - \alpha)$. -/
theorem quadW2Limit_eq_quadW1Limit (α γ_th ζ Pi₂ : ℝ) :
    quadW2Limit α γ_th ζ Pi₂ = quadW1Limit (1 - α) γ_th ζ Pi₂ := by
  rw [quadW2Limit_def, quadW1Limit_def]
  congr 1
  ring

/-- Nonnegativity of `quadW1Limit`. -/
theorem quadW1Limit_nonneg (α γ_th ζ Pi₁ : ℝ) : 0 ≤ quadW1Limit α γ_th ζ Pi₁ :=
  le_max_left _ _

/-- Nonnegativity of `quadW2Limit`. -/
theorem quadW2Limit_nonneg (α γ_th ζ Pi₂ : ℝ) : 0 ≤ quadW2Limit α γ_th ζ Pi₂ :=
  le_max_left _ _

/-- When $\alpha \gamma_{\mathrm{th}} \le 1 - \alpha$, the high-SNR root limit `quadW1Limit`
vanishes. -/
theorem quadW1Limit_eq_zero_of_le {α γ_th ζ Pi₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (h : α * γ_th ≤ 1 - α) :
    quadW1Limit α γ_th ζ Pi₁ = 0 := by
  rw [quadW1Limit_def, max_eq_left_iff]
  have hnum : (Pi₁ - 1 + α) * (α * γ_th - (1 - α)) * ζ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr h)) hζ
  exact div_nonpos_of_nonpos_of_nonneg hnum (mul_pos (sub_pos.mpr hα₁) (sq_pos_of_pos hα₀)).le

/-- When $(1 - \alpha) \gamma_{\mathrm{th}} \le \alpha$, the high-SNR root limit `quadW2Limit`
vanishes. -/
theorem quadW2Limit_eq_zero_of_le {α γ_th ζ Pi₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (h : (1 - α) * γ_th ≤ α) :
    quadW2Limit α γ_th ζ Pi₂ = 0 := by
  rw [quadW2Limit_eq_quadW1Limit]
  exact quadW1Limit_eq_zero_of_le (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hζ hPi
    (by simpa [sub_sub_cancel] using h)

private lemma scale_posRoot {a b c s : ℝ} (hs : 0 < s) :
    (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) =
      (-(b / s) + Real.sqrt ((b / s) ^ 2 - 4 * (a / s) * (c / s))) / (2 * (a / s)) := by
  have hsq : (b / s) ^ 2 - 4 * (a / s) * (c / s) = (b ^ 2 - 4 * a * c) / s ^ 2 := by
    field_simp [hs.ne']
  rw [hsq, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]
  field_simp [hs.ne']

private lemma max_zero_div_eq {a b : ℝ} (ha : 0 < a) :
    (-b + Real.sqrt (b ^ 2 - 4 * a * 0)) / (2 * a) = max 0 (-b / a) := by
  rw [mul_zero, sub_zero, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb, neg_add_cancel, zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ha.le)]
  · rw [abs_of_neg hb]
    have h1 : (-b + -b) / (2 * a) = -b / a := by field_simp [ha.ne']; ring
    rw [h1, max_eq_right (div_nonneg (neg_nonneg.mpr hb.le) ha.le)]

/-- Pointwise high-SNR limit of $\widehat{W}_1(\rho_t)$ as $\rho_t \to \infty$. -/
theorem tendsto_quadW1Asy_atTop {α γ_th ζ Pi₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun ρ_t ↦ quadW1Asy α ρ_t γ_th ζ Pi₁) atTop
      (nhds (quadW1Limit α γ_th ζ Pi₁)) := by
  set a₀ := (1 - α) * α ^ 2
  set b₀ := -(Pi₁ - 1 + α) * (α * γ_th - (1 - α)) * ζ
  have ha₀ : 0 < a₀ := mul_pos (sub_pos.mpr hα₁) (sq_pos_of_pos hα₀)
  have hlim_eq : quadW1Limit α γ_th ζ Pi₁ =
      (-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * 0)) / (2 * a₀) := by
    rw [max_zero_div_eq ha₀, quadW1Limit_def]
    congr 1
    dsimp [a₀, b₀]
    ring
  rw [hlim_eq]
  have ha : Tendsto (fun ρ_t : ℝ ↦ quadA1Asy α ρ_t / ρ_t ^ 3) atTop (nhds a₀) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
    rw [quadA1Asy_def]
    dsimp [a₀]
    field_simp [hρ.ne']
  have hb : Tendsto (fun ρ_t : ℝ ↦ quadB1Asy α ρ_t γ_th ζ Pi₁ / ρ_t ^ 3) atTop (nhds b₀) := by
    have hcongr : ∀ᶠ ρ_t : ℝ in atTop,
        quadB1Asy α ρ_t γ_th ζ Pi₁ / ρ_t ^ 3 =
          b₀ + ((1 - α) * α - (Pi₁ - 1 + α) * α) * ρ_t⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
      rw [quadB1Asy_def]
      dsimp [b₀]
      field_simp [hρ.ne']
      ring
    refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
    have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x := b₀)).add (tendsto_const_nhds.mul hi)
  have hc : Tendsto (fun ρ_t : ℝ ↦ quadC1Asy α ρ_t γ_th ζ Pi₁ / ρ_t ^ 3) atTop (nhds 0) := by
    have hcongr : ∀ᶠ ρ_t : ℝ in atTop,
        quadC1Asy α ρ_t γ_th ζ Pi₁ / ρ_t ^ 3 =
          -(Pi₁ - 1 + α) * γ_th * ζ * ρ_t⁻¹ - (Pi₁ - 1 + α) * (ρ_t⁻¹ * ρ_t⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
      rw [quadC1Asy_def]
      field_simp [hρ.ne']
      ring
    refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
    have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun ρ_t : ℝ ↦ -(Pi₁ - 1 + α) * γ_th * ζ * ρ_t⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -(Pi₁ - 1 + α) * γ_th * ζ)).mul hi
    have h2 : Tendsto (fun ρ_t : ℝ ↦ (Pi₁ - 1 + α) * (ρ_t⁻¹ * ρ_t⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Pi₁ - 1 + α)).mul (hi.mul hi)
    simpa using h1.sub h2
  have hcomb : Tendsto (fun ρ_t : ℝ ↦
      (-(quadB1Asy α ρ_t γ_th ζ Pi₁ / ρ_t ^ 3) +
        Real.sqrt ((quadB1Asy α ρ_t γ_th ζ Pi₁ / ρ_t ^ 3) ^ 2 -
          4 * (quadA1Asy α ρ_t / ρ_t ^ 3) * (quadC1Asy α ρ_t γ_th ζ Pi₁ / ρ_t ^ 3))) /
        (2 * (quadA1Asy α ρ_t / ρ_t ^ 3))) atTop
      (nhds ((-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * 0)) / (2 * a₀))) :=
    ((hb.neg.add (((hb.pow 2).sub ((tendsto_const_nhds.mul ha).mul hc)).sqrt)).div
      (tendsto_const_nhds.mul ha) (mul_ne_zero two_ne_zero ha₀.ne'))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
  rw [quadW1Asy_def, ← scale_posRoot (pow_pos hρ 3)]

/-- Pointwise high-SNR limit of $W_1(\rho_t, y)$ as $\rho_t \to \infty$ for any $y > 0$. -/
theorem tendsto_quadW1_atTop {α γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hy : 0 < y) :
    Tendsto (fun ρ_t ↦ quadW1 α ρ_t γ_th ζ Pi₁ y) atTop
      (nhds (quadW1Limit α γ_th ζ Pi₁)) := by
  set a₀ := (1 - α) * α ^ 2
  set b₀ := -(Pi₁ - 1 + α) * (α * γ_th - (1 - α)) * ζ
  have ha₀ : 0 < a₀ := mul_pos (sub_pos.mpr hα₁) (sq_pos_of_pos hα₀)
  have hlim_eq : quadW1Limit α γ_th ζ Pi₁ =
      (-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * 0)) / (2 * a₀) := by
    rw [max_zero_div_eq ha₀, quadW1Limit_def]
    congr 1
    dsimp [a₀, b₀]
    ring
  rw [hlim_eq]
  have ha : Tendsto (fun ρ_t : ℝ ↦ quadA1 α ρ_t y / (y * ρ_t ^ 3)) atTop (nhds a₀) := by
    have hcongr : ∀ᶠ ρ_t : ℝ in atTop,
        quadA1 α ρ_t y / (y * ρ_t ^ 3) = a₀ + (α ^ 2 / y) * ρ_t⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
      rw [quadA1_def, K1_def]
      dsimp [a₀]
      field_simp [hρ.ne', hy.ne']
    refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
    have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x := a₀)).add (tendsto_const_nhds.mul hi)
  have hb : Tendsto (fun ρ_t : ℝ ↦ quadB1 α ρ_t γ_th ζ Pi₁ y / (y * ρ_t ^ 3)) atTop
      (nhds b₀) := by
    set c₁ := (1 - α) * α - (Pi₁ - 1 + α) * α +
      ((Pi₁ - 1) * (1 - α) * ζ - (Pi₁ - 1) * γ_th * α * ζ) / y
    set c₂ := (α - (Pi₁ - 1) * α) / y
    have hcongr : ∀ᶠ ρ_t : ℝ in atTop,
        quadB1 α ρ_t γ_th ζ Pi₁ y / (y * ρ_t ^ 3) =
          b₀ + c₁ * ρ_t⁻¹ + c₂ * (ρ_t⁻¹ * ρ_t⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
      rw [quadB1_def, K1_def]
      dsimp [b₀, c₁, c₂]
      field_simp [hρ.ne', hy.ne']
      ring
    refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
    have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun ρ_t : ℝ ↦ b₀ + c₁ * ρ_t⁻¹) atTop (nhds b₀) := by
      simpa using (tendsto_const_nhds (x := b₀)).add ((tendsto_const_nhds (x := c₁)).mul hi)
    have h2 : Tendsto (fun ρ_t : ℝ ↦ c₂ * (ρ_t⁻¹ * ρ_t⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := c₂)).mul (hi.mul hi)
    simpa using h1.add h2
  have hc : Tendsto (fun ρ_t : ℝ ↦ quadC1 α ρ_t γ_th ζ Pi₁ y / (y * ρ_t ^ 3)) atTop
      (nhds 0) := by
    set d₁ := -(Pi₁ - 1 + α) * γ_th * ζ
    set d₂ := -(Pi₁ - 1 + α) - (Pi₁ - 1) * γ_th * ζ / y
    set d₃ := -(Pi₁ - 1) / y
    have hcongr : ∀ᶠ ρ_t : ℝ in atTop,
        quadC1 α ρ_t γ_th ζ Pi₁ y / (y * ρ_t ^ 3) =
          d₁ * ρ_t⁻¹ + d₂ * (ρ_t⁻¹ * ρ_t⁻¹) + d₃ * (ρ_t⁻¹ * ρ_t⁻¹ * ρ_t⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
      rw [quadC1_def, K1_def]
      dsimp [d₁, d₂, d₃]
      field_simp [hρ.ne', hy.ne']
      ring
    refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
    have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun ρ_t : ℝ ↦ d₁ * ρ_t⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := d₁)).mul hi
    have h2 : Tendsto (fun ρ_t : ℝ ↦ d₂ * (ρ_t⁻¹ * ρ_t⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := d₂)).mul (hi.mul hi)
    have h3 : Tendsto (fun ρ_t : ℝ ↦ d₃ * (ρ_t⁻¹ * ρ_t⁻¹ * ρ_t⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := d₃)).mul ((hi.mul hi).mul hi)
    simpa using (h1.add h2).add h3
  have hcomb : Tendsto (fun ρ_t : ℝ ↦
      (-(quadB1 α ρ_t γ_th ζ Pi₁ y / (y * ρ_t ^ 3)) +
        Real.sqrt ((quadB1 α ρ_t γ_th ζ Pi₁ y / (y * ρ_t ^ 3)) ^ 2 -
          4 * (quadA1 α ρ_t y / (y * ρ_t ^ 3)) *
            (quadC1 α ρ_t γ_th ζ Pi₁ y / (y * ρ_t ^ 3)))) /
        (2 * (quadA1 α ρ_t y / (y * ρ_t ^ 3)))) atTop
      (nhds ((-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * 0)) / (2 * a₀))) :=
    ((hb.neg.add (((hb.pow 2).sub ((tendsto_const_nhds.mul ha).mul hc)).sqrt)).div
      (tendsto_const_nhds.mul ha) (mul_ne_zero two_ne_zero ha₀.ne'))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
  rw [quadW1_def, ← scale_posRoot (mul_pos hy (pow_pos hρ 3))]

/-- Pointwise high-SNR limit of $\widehat{W}_2(\rho_t)$ as $\rho_t \to \infty$. -/
theorem tendsto_quadW2Asy_atTop {α γ_th ζ Pi₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun ρ_t ↦ quadW2Asy α ρ_t γ_th ζ Pi₂) atTop
      (nhds (quadW2Limit α γ_th ζ Pi₂)) := by
  have hfun : (fun ρ_t ↦ quadW2Asy α ρ_t γ_th ζ Pi₂) =
      fun ρ_t ↦ quadW1Asy (1 - α) ρ_t γ_th ζ Pi₂ :=
    funext fun ρ_t ↦ quadW2Asy_eq_quadW1Asy α ρ_t γ_th ζ Pi₂
  rw [hfun, quadW2Limit_eq_quadW1Limit]
  exact tendsto_quadW1Asy_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)

/-- Pointwise high-SNR limit of $W_2(\rho_t, y)$ as $\rho_t \to \infty$ for any $y > 0$. -/
theorem tendsto_quadW2_atTop {α γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hy : 0 < y) :
    Tendsto (fun ρ_t ↦ quadW2 α ρ_t γ_th ζ Pi₂ y) atTop
      (nhds (quadW2Limit α γ_th ζ Pi₂)) := by
  have hfun : (fun ρ_t ↦ quadW2 α ρ_t γ_th ζ Pi₂ y) =
      fun ρ_t ↦ quadW1 (1 - α) ρ_t γ_th ζ Pi₂ y :=
    funext fun ρ_t ↦ quadW2_eq_quadW1 α ρ_t γ_th ζ Pi₂ y
  rw [hfun, quadW2Limit_eq_quadW1Limit]
  exact tendsto_quadW1_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hy

/-- High-SNR limit $\lim_{\rho_t \to \infty} \widehat{W}_1^p(\rho_t) = 0$. -/
theorem tendsto_perfectW1Asy_atTop (α Pi₁ : ℝ) :
    Tendsto (fun ρ_t ↦ perfectW1Asy α ρ_t Pi₁) atTop (nhds 0) := by
  have h : (fun ρ_t ↦ perfectW1Asy α ρ_t Pi₁) =
      fun ρ_t ↦ ((Pi₁ - 1 + α) / (α * (1 - α))) * ρ_t⁻¹ := by
    funext ρ_t
    rw [perfectW1Asy_def, div_mul_eq_div_div, div_eq_mul_inv]
  rw [h]
  have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  simpa using (tendsto_const_nhds (x := (Pi₁ - 1 + α) / (α * (1 - α)))).mul hi

/-- High-SNR limit $\lim_{\rho_t \to \infty} \widehat{W}_2^p(\rho_t) = 0$. -/
theorem tendsto_perfectW2Asy_atTop (α Pi₂ : ℝ) :
    Tendsto (fun ρ_t ↦ perfectW2Asy α ρ_t Pi₂) atTop (nhds 0) := by
  have h : (fun ρ_t ↦ perfectW2Asy α ρ_t Pi₂) =
      fun ρ_t ↦ perfectW1Asy (1 - α) ρ_t Pi₂ :=
    funext fun ρ_t ↦ perfectW2Asy_eq_perfectW1Asy α ρ_t Pi₂
  rw [h]
  exact tendsto_perfectW1Asy_atTop (1 - α) Pi₂

/-- High-SNR limit $\lim_{\rho_t \to \infty} W_1^p(\rho_t, y) = 0$ for $\alpha \in (0, 1)$,
$\Pi_1 \ge 1$, and $y \ge 0$. -/
theorem tendsto_perfectW1_atTop {α Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hPi : 1 ≤ Pi₁) (hy : 0 ≤ y) :
    Tendsto (fun ρ_t ↦ perfectW1 α ρ_t Pi₁ y) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_perfectW1Asy_atTop α Pi₁) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
    exact perfectW1_nonneg hα₀ hα₁.le hρ hPi hy
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_t hρ
    exact (perfectW1_lt_perfectW1Asy hα₀ hα₁ hρ hPi hy).le

/-- High-SNR limit $\lim_{\rho_t \to \infty} W_2^p(\rho_t, y) = 0$ for $\alpha \in (0, 1)$,
$\Pi_2 \ge 1$, and $y \ge 0$. -/
theorem tendsto_perfectW2_atTop {α Pi₂ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hPi : 1 ≤ Pi₂) (hy : 0 ≤ y) :
    Tendsto (fun ρ_t ↦ perfectW2 α ρ_t Pi₂ y) atTop (nhds 0) := by
  have hfun : (fun ρ_t ↦ perfectW2 α ρ_t Pi₂ y) = fun ρ_t ↦ perfectW1 (1 - α) ρ_t Pi₂ y :=
    funext fun ρ_t ↦ perfectW2_eq_perfectW1 α ρ_t Pi₂ y
  rw [hfun]
  exact tendsto_perfectW1_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hPi hy

end HighSNRRootLimits

end Papers.arxiv_2308_08804

end
