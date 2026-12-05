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

public import Papers.arxiv_2308_08804.OutageThresholds

/-!
# Weak-User Quadratic, Perfect-SIC, and Proposed Secrecy Outage Thresholds

Formalizes the Section 4.1 weak-user ($U_2$) quadratic outage thresholds, perfect-SIC thresholds
$W_1^p, W_2^p$, and the exact piecewise proposed-model outage threshold equivalence
$x < \max(W_n, W_n^p)$ from `arXiv:2308.08804v1`.

## Main declarations

* `Papers.«arxiv-2308.08804».K2`, `Papers.«arxiv-2308.08804».quadA2`,
  `Papers.«arxiv-2308.08804».quadB2`, `Papers.«arxiv-2308.08804».quadC2`,
  `Papers.«arxiv-2308.08804».quadV2`, `Papers.«arxiv-2308.08804».quadW2`,
  `Papers.«arxiv-2308.08804».denom2`, `Papers.«arxiv-2308.08804».imperfectPole2`: weak-user
  ($U_2$) imperfect-SIC secrecy outage quadratic coefficients, roots, cleared denominator, pole,
  and outage equivalences.
* `Papers.«arxiv-2308.08804».perfectW1`, `Papers.«arxiv-2308.08804».perfectW2`: perfect-SIC
  channel-gain outage thresholds for $U_1$ and $U_2$.
* `Papers.«arxiv-2308.08804».ratio11Proposed_lt_iff_lt_max`,
  `Papers.«arxiv-2308.08804».ratio22Proposed_lt_iff_lt_max`: exact pointwise secrecy outage
  equivalences $x < \max(W_n(y), W_n^p(y))$ under the proposed piecewise SINR model.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Section `\label{section5}`):

* Weak-user imperfect-SIC outage quadratic (`\label{SOP_2i}`, `\label{A2B2C2}`): `K2`, `quadA2`,
  `quadB2`, `quadC2`, `quadV2`, `quadW2`, `denom2`, `imperfectPole2`, and outage equivalences.
* Proposed-model piecewise outage thresholds (`\label{SOP_1}`, `\label{SOP_2}`): `perfectW1`,
  `perfectW2`, `ratio11Proposed_lt_iff_lt_max`, `ratio22Proposed_lt_iff_lt_max`.

## Formalization notes

Equation `\label{SOP_2i}` clears the denominator of $\gamma_{22[P]}^i$ globally on $[0, \infty)$;
this preserves inequality direction iff $Z_2 \zeta \le 1 - \alpha$. On the physical imperfect-SIC
event $\gamma_{12} < \gamma_{\mathrm{th}}$ the denominator is unconditionally positive
(`sinr12_lt_and_ratio22Imperfect_lt_iff`); when $Z_2 \zeta > 1 - \alpha$, the unclipped ratio
event splits into $[0, W_2) \sqcup (x_{\mathrm{pole},2}, \infty)$
(`ratio22Imperfect_lt_iff_of_mul_gt`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_08804

section WeakUserQuadratic

/-- Auxiliary factor $K_2 = \alpha y \rho_t + 1$ in the weak-user outage quadratic. -/
noncomputable def K2 (α ρ_t y : ℝ) : ℝ := α * y * ρ_t + 1

theorem K2_def (α ρ_t y : ℝ) : K2 α ρ_t y = α * y * ρ_t + 1 := by rfl

/-- Leading quadratic coefficient $A_2 = (1 - \alpha)^2 \rho_t^2 K_2$ for weak user $U_2$. -/
noncomputable def quadA2 (α ρ_t y : ℝ) : ℝ := (1 - α) ^ 2 * ρ_t ^ 2 * K2 α ρ_t y

theorem quadA2_def (α ρ_t y : ℝ) : quadA2 α ρ_t y = (1 - α) ^ 2 * ρ_t ^ 2 * K2 α ρ_t y := by rfl

/-- Linear quadratic coefficient $B_2$ for weak user $U_2$ under imperfect SIC. -/
noncomputable def quadB2 (α ρ_t γ_th ζ Pi₂ y : ℝ) : ℝ :=
  ((1 - α) + (Pi₂ - 1) * α * ζ * ρ_t - (Pi₂ - 1) * γ_th * (1 - α) * ζ * ρ_t -
        (Pi₂ - 1) * (1 - α)) * K2 α ρ_t y * ρ_t +
    (α * ζ * ρ_t - (1 - α) * γ_th * ζ * ρ_t - (1 - α)) * Pi₂ * y * (1 - α) * ρ_t ^ 2

theorem quadB2_def (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadB2 α ρ_t γ_th ζ Pi₂ y =
      ((1 - α) + (Pi₂ - 1) * α * ζ * ρ_t - (Pi₂ - 1) * γ_th * (1 - α) * ζ * ρ_t -
            (Pi₂ - 1) * (1 - α)) * K2 α ρ_t y * ρ_t +
        (α * ζ * ρ_t - (1 - α) * γ_th * ζ * ρ_t - (1 - α)) * Pi₂ * y * (1 - α) * ρ_t ^ 2 := by
  rfl

/-- Constant quadratic coefficient $C_2$ for weak user $U_2$ under imperfect SIC. -/
noncomputable def quadC2 (α ρ_t γ_th ζ Pi₂ y : ℝ) : ℝ :=
  (-(Pi₂ - 1) * γ_th * ζ * ρ_t - (Pi₂ - 1)) * K2 α ρ_t y -
    Pi₂ * y * (1 - α) * γ_th * ζ * ρ_t ^ 2 - Pi₂ * y * (1 - α) * ρ_t

theorem quadC2_def (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadC2 α ρ_t γ_th ζ Pi₂ y =
      (-(Pi₂ - 1) * γ_th * ζ * ρ_t - (Pi₂ - 1)) * K2 α ρ_t y -
        Pi₂ * y * (1 - α) * γ_th * ζ * ρ_t ^ 2 - Pi₂ * y * (1 - α) * ρ_t := by rfl

/-- Negative root $V_2 = \frac{-B_2 - \sqrt{B_2^2 - 4 A_2 C_2}}{2 A_2}$ of the weak-user
imperfect-SIC secrecy outage quadratic. -/
noncomputable def quadV2 (α ρ_t γ_th ζ Pi₂ y : ℝ) : ℝ :=
  (-quadB2 α ρ_t γ_th ζ Pi₂ y -
      Real.sqrt
        (quadB2 α ρ_t γ_th ζ Pi₂ y ^ 2 - 4 * quadA2 α ρ_t y * quadC2 α ρ_t γ_th ζ Pi₂ y)) /
    (2 * quadA2 α ρ_t y)

theorem quadV2_def (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadV2 α ρ_t γ_th ζ Pi₂ y =
      (-quadB2 α ρ_t γ_th ζ Pi₂ y -
          Real.sqrt
            (quadB2 α ρ_t γ_th ζ Pi₂ y ^ 2 - 4 * quadA2 α ρ_t y * quadC2 α ρ_t γ_th ζ Pi₂ y)) /
        (2 * quadA2 α ρ_t y) := by rfl

/-- Positive root $W_2 = \frac{-B_2 + \sqrt{B_2^2 - 4 A_2 C_2}}{2 A_2}$ of the weak-user
imperfect-SIC secrecy outage quadratic. -/
noncomputable def quadW2 (α ρ_t γ_th ζ Pi₂ y : ℝ) : ℝ :=
  (-quadB2 α ρ_t γ_th ζ Pi₂ y +
      Real.sqrt
        (quadB2 α ρ_t γ_th ζ Pi₂ y ^ 2 - 4 * quadA2 α ρ_t y * quadC2 α ρ_t γ_th ζ Pi₂ y)) /
    (2 * quadA2 α ρ_t y)

theorem quadW2_def (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadW2 α ρ_t γ_th ζ Pi₂ y =
      (-quadB2 α ρ_t γ_th ζ Pi₂ y +
          Real.sqrt
            (quadB2 α ρ_t γ_th ζ Pi₂ y ^ 2 - 4 * quadA2 α ρ_t y * quadC2 α ρ_t γ_th ζ Pi₂ y)) /
        (2 * quadA2 α ρ_t y) := by rfl

/-- Cleared denominator $\rho_t ((1 - \alpha) x \rho_t + 1) ((\gamma_{\mathrm{th}} - \gamma_{12}(x))
\zeta + \rho_t^{-1})$ of the weak-user imperfect-SIC SINR $\gamma_{22[P]}^i(x)$. -/
noncomputable def denom2 (α ρ_t γ_th ζ x : ℝ) : ℝ :=
  ρ_t * ((1 - α) * x * ρ_t + 1) * ((γ_th - sinr12 α ρ_t x) * ζ + ρ_t⁻¹)

theorem denom2_def (α ρ_t γ_th ζ x : ℝ) :
    denom2 α ρ_t γ_th ζ x =
      ρ_t * ((1 - α) * x * ρ_t + 1) * ((γ_th - sinr12 α ρ_t x) * ζ + ρ_t⁻¹) := by rfl

/-- Unclipped denominator pole $x_{\mathrm{pole},2} =
\frac{\gamma_{\mathrm{th}} \zeta \rho_t + 1}{\rho_t (Z_2 \zeta - (1 - \alpha))}$ of
$\gamma_{22[P]}^i$ when $Z_2 \zeta > 1 - \alpha$. -/
noncomputable def imperfectPole2 (α ρ_t γ_th ζ : ℝ) : ℝ :=
  (γ_th * ζ * ρ_t + 1) / (ρ_t * (Z2 α γ_th ρ_t * ζ - (1 - α)))

theorem imperfectPole2_def (α ρ_t γ_th ζ : ℝ) :
    imperfectPole2 α ρ_t γ_th ζ =
      (γ_th * ζ * ρ_t + 1) / (ρ_t * (Z2 α γ_th ρ_t * ζ - (1 - α))) := by rfl

/-- Exchange symmetry $K_2(\alpha) = K_1(1 - \alpha)$. -/
theorem K2_eq_K1 (α ρ_t y : ℝ) : K2 α ρ_t y = K1 (1 - α) ρ_t y := by
  rw [K2_def, K1_def]
  ring

/-- Exchange symmetry $A_2(\alpha) = A_1(1 - \alpha)$. -/
theorem quadA2_eq_quadA1 (α ρ_t y : ℝ) : quadA2 α ρ_t y = quadA1 (1 - α) ρ_t y := by
  rw [quadA2_def, quadA1_def, K2_eq_K1]

/-- Exchange symmetry $B_2(\alpha) = B_1(1 - \alpha)$. -/
theorem quadB2_eq_quadB1 (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadB2 α ρ_t γ_th ζ Pi₂ y = quadB1 (1 - α) ρ_t γ_th ζ Pi₂ y := by
  rw [quadB2_def, quadB1_def, K2_eq_K1]
  ring

/-- Exchange symmetry $C_2(\alpha) = C_1(1 - \alpha)$. -/
theorem quadC2_eq_quadC1 (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadC2 α ρ_t γ_th ζ Pi₂ y = quadC1 (1 - α) ρ_t γ_th ζ Pi₂ y := by
  rw [quadC2_def, quadC1_def, K2_eq_K1]

/-- Exchange symmetry $V_2(\alpha) = V_1(1 - \alpha)$. -/
theorem quadV2_eq_quadV1 (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadV2 α ρ_t γ_th ζ Pi₂ y = quadV1 (1 - α) ρ_t γ_th ζ Pi₂ y := by
  rw [quadV2_def, quadV1_def, quadA2_eq_quadA1, quadB2_eq_quadB1, quadC2_eq_quadC1]

/-- Exchange symmetry $W_2(\alpha) = W_1(1 - \alpha)$. -/
theorem quadW2_eq_quadW1 (α ρ_t γ_th ζ Pi₂ y : ℝ) :
    quadW2 α ρ_t γ_th ζ Pi₂ y = quadW1 (1 - α) ρ_t γ_th ζ Pi₂ y := by
  rw [quadW2_def, quadW1_def, quadA2_eq_quadA1, quadB2_eq_quadB1, quadC2_eq_quadC1]

/-- Exchange symmetry $\mathrm{denom}_2(\alpha) = \mathrm{denom}_1(1 - \alpha)$. -/
theorem denom2_eq_denom1 (α ρ_t γ_th ζ x : ℝ) :
    denom2 α ρ_t γ_th ζ x = denom1 (1 - α) ρ_t γ_th ζ x := by
  rw [denom2_def, denom1_def, sinr12_eq_sinr21]

/-- Exchange symmetry $x_{\mathrm{pole},2}(\alpha) = x_{\mathrm{pole},1}(1 - \alpha)$. -/
theorem imperfectPole2_eq_imperfectPole1 (α ρ_t γ_th ζ : ℝ) :
    imperfectPole2 α ρ_t γ_th ζ = imperfectPole1 (1 - α) ρ_t γ_th ζ := by
  rw [imperfectPole2_def, imperfectPole1_def, Z2_eq_Z1]

/-- Linear representation of `denom2` in $x$. -/
theorem denom2_eq_linear {α ρ_t γ_th ζ x : ℝ} (hρ : ρ_t ≠ 0)
    (hden : (1 - α) * x * ρ_t + 1 ≠ 0) :
    denom2 α ρ_t γ_th ζ x =
      x * ρ_t * ((1 - α) - Z2 α γ_th ρ_t * ζ) + (γ_th * ζ * ρ_t + 1) := by
  rw [denom2_eq_denom1, Z2_eq_Z1]
  exact denom1_eq_linear hρ hden

/-- Positivity of $K_2$ for $\alpha \ge 0$, $\rho_t \ge 0$, and $y \ge 0$. -/
theorem K2_pos {α ρ_t y : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ_t) (hy : 0 ≤ y) :
    0 < K2 α ρ_t y := by
  rw [K2_eq_K1]
  exact K1_pos (sub_le_self 1 hα) hρ hy

/-- Exact rational-quadratic identity for
$\frac{1 + \gamma_{22[P]}^i(x)}{1 + \gamma_{21}(y)} - \Pi_2$. -/
theorem ratio22Imperfect_sub_eq {α ρ_t γ_th ζ Pi₂ x y : ℝ} (hρ : 0 < ρ_t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hd : denom2 α ρ_t γ_th ζ x ≠ 0) :
    (1 + sinr22Imperfect α ρ_t γ_th ζ x) / (1 + sinr21 α ρ_t y) - Pi₂ =
      (quadA2 α ρ_t y * x ^ 2 + quadB2 α ρ_t γ_th ζ Pi₂ y * x +
        quadC2 α ρ_t γ_th ζ Pi₂ y) / (denom2 α ρ_t γ_th ζ x * (y * ρ_t + 1)) := by
  rw [sinr22Imperfect_eq_sinr11Imperfect, sinr21_eq_sinr12, denom2_eq_denom1,
    quadA2_eq_quadA1, quadB2_eq_quadB1, quadC2_eq_quadC1]
  rw [denom2_eq_denom1] at hd
  exact ratio11Imperfect_sub_eq hρ hx hy (sub_nonneg.mpr hα₁) (sub_le_self 1 hα₀) hd

/-- Positivity of `denom2` whenever $\gamma_{12}(x) < \gamma_{\mathrm{th}}$. -/
theorem denom2_pos_of_sinr12_lt {α ρ_t γ_th ζ x : ℝ} (hρ : 0 < ρ_t) (hα : α ≤ 1)
    (hζ : 0 ≤ ζ) (hx : 0 ≤ x) (hγ : sinr12 α ρ_t x < γ_th) :
    0 < denom2 α ρ_t γ_th ζ x := by
  rw [denom2_eq_denom1]
  rw [sinr12_eq_sinr21] at hγ
  exact denom1_pos_of_sinr21_lt hρ (sub_nonneg.mpr hα) hζ hx hγ

/-- Positivity of `denom2` whenever $Z_2 \zeta \le 1 - \alpha$. -/
theorem denom2_pos_of_mul_le {α ρ_t γ_th ζ x : ℝ} (hρ : 0 < ρ_t) (hγ : 0 < γ_th)
    (hζ : 0 ≤ ζ) (hx : 0 ≤ x) (hZ : Z2 α γ_th ρ_t * ζ ≤ 1 - α) :
    0 < denom2 α ρ_t γ_th ζ x := by
  rw [denom2_eq_denom1]
  rw [Z2_eq_Z1] at hZ
  exact denom1_pos_of_mul_le hρ hγ hζ hx hZ

/-- Positivity of leading coefficient $A_2$ for $\alpha \in [0, 1)$, $\rho_t > 0$, and $y \ge 0$. -/
theorem quadA2_pos {α ρ_t y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hy : 0 ≤ y) :
    0 < quadA2 α ρ_t y := by
  rw [quadA2_eq_quadA1]
  exact quadA1_pos (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hy

/-- Negativity of constant coefficient $C_2$ for $\alpha \in [0, 1)$, $\rho_t > 0$,
$\gamma_{\mathrm{th}} \ge 0$, $\zeta \ge 0$, $\Pi_2 \ge 1$, and $y > 0$. -/
theorem quadC2_neg {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    quadC2 α ρ_t γ_th ζ Pi₂ y < 0 := by
  rw [quadC2_eq_quadC1]
  exact quadC1_neg (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy

/-- Positivity of discriminant $B_2^2 - 4 A_2 C_2$ for weak user $U_2$. -/
theorem quad2_disc_pos {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    0 < quadB2 α ρ_t γ_th ζ Pi₂ y ^ 2 - 4 * quadA2 α ρ_t y * quadC2 α ρ_t γ_th ζ Pi₂ y := by
  rw [quadA2_eq_quadA1, quadB2_eq_quadB1, quadC2_eq_quadC1]
  exact quad1_disc_pos (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy

/-- Negativity of root $V_2$ for weak user $U_2$. -/
theorem quadV2_neg {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    quadV2 α ρ_t γ_th ζ Pi₂ y < 0 := by
  rw [quadV2_eq_quadV1]
  exact quadV1_neg (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy

/-- Positivity of root $W_2$ for weak user $U_2$. -/
theorem quadW2_pos {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    0 < quadW2 α ρ_t γ_th ζ Pi₂ y := by
  rw [quadW2_eq_quadW1]
  exact quadW1_pos (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy

/-- Root-interval characterization $A_2 x^2 + B_2 x + C_2 < 0 \iff V_2 < x \land x < W_2$. -/
theorem quad2_lt_zero_iff {α ρ_t γ_th ζ Pi₂ x y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    quadA2 α ρ_t y * x ^ 2 + quadB2 α ρ_t γ_th ζ Pi₂ y * x + quadC2 α ρ_t γ_th ζ Pi₂ y < 0 ↔
      quadV2 α ρ_t γ_th ζ Pi₂ y < x ∧ x < quadW2 α ρ_t γ_th ζ Pi₂ y := by
  rw [quadA2_eq_quadA1, quadB2_eq_quadB1, quadC2_eq_quadC1, quadV2_eq_quadV1, quadW2_eq_quadW1]
  exact quad1_lt_zero_iff (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy

/-- Root equation $A_2 W_2^2 + B_2 W_2 + C_2 = 0$ at $x = W_2$. -/
theorem quad2_eq_zero_at_quadW2 {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    quadA2 α ρ_t y * quadW2 α ρ_t γ_th ζ Pi₂ y ^ 2 +
        quadB2 α ρ_t γ_th ζ Pi₂ y * quadW2 α ρ_t γ_th ζ Pi₂ y +
        quadC2 α ρ_t γ_th ζ Pi₂ y = 0 := by
  rw [quadA2_eq_quadA1, quadB2_eq_quadB1, quadC2_eq_quadC1, quadW2_eq_quadW1]
  exact quad1_eq_zero_at_quadW1 (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy

/-- Positivity of `imperfectPole2` when $Z_2 \zeta > 1 - \alpha$. -/
theorem imperfectPole2_pos {α ρ_t γ_th ζ : ℝ} (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th)
    (hζ : 0 ≤ ζ) (hZ : 1 - α < Z2 α γ_th ρ_t * ζ) :
    0 < imperfectPole2 α ρ_t γ_th ζ := by
  rw [imperfectPole2_eq_imperfectPole1]
  rw [Z2_eq_Z1] at hZ
  exact imperfectPole1_pos hρ hγ hζ hZ

/-- When $Z_2 \zeta > 1 - \alpha$, the positive quadratic root $W_2(y)$ lies strictly below
`imperfectPole2`. -/
theorem quadW2_lt_imperfectPole2 {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y)
    (hZ : 1 - α < Z2 α γ_th ρ_t * ζ) :
    quadW2 α ρ_t γ_th ζ Pi₂ y < imperfectPole2 α ρ_t γ_th ζ := by
  rw [quadW2_eq_quadW1, imperfectPole2_eq_imperfectPole1]
  rw [Z2_eq_Z1] at hZ
  exact quadW1_lt_imperfectPole1 (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy hZ

/-- Equivalence between imperfect-SIC secrecy outage at $U_2$ and $x < W_2$ when
$Z_2 \zeta \le 1 - \alpha$. -/
theorem ratio22Imperfect_lt_iff_lt_quadW2 {α ρ_t γ_th ζ Pi₂ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₂) (hZ : Z2 α γ_th ρ_t * ζ ≤ 1 - α) (hx : 0 ≤ x) (hy : 0 < y) :
    (1 + sinr22Imperfect α ρ_t γ_th ζ x) / (1 + sinr21 α ρ_t y) < Pi₂ ↔
      x < quadW2 α ρ_t γ_th ζ Pi₂ y := by
  rw [sinr22Imperfect_eq_sinr11Imperfect, sinr21_eq_sinr12, quadW2_eq_quadW1]
  rw [Z2_eq_Z1] at hZ
  exact ratio11Imperfect_lt_iff_lt_quadW1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi hZ
    hx hy

/-- Unconditional equivalence on the imperfect-SIC event $\gamma_{12}(x) < \gamma_{\mathrm{th}}$
for all $\zeta \ge 0$. -/
theorem sinr12_lt_and_ratio22Imperfect_lt_iff {α ρ_t γ_th ζ Pi₂ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₂) (hx : 0 ≤ x) (hy : 0 < y) :
    sinr12 α ρ_t x < γ_th ∧
        (1 + sinr22Imperfect α ρ_t γ_th ζ x) / (1 + sinr21 α ρ_t y) < Pi₂ ↔
      sinr12 α ρ_t x < γ_th ∧ x < quadW2 α ρ_t γ_th ζ Pi₂ y := by
  rw [sinr21_eq_sinr12 α ρ_t y, sinr12_eq_sinr21, sinr22Imperfect_eq_sinr11Imperfect,
    quadW2_eq_quadW1]
  exact sinr21_lt_and_ratio11Imperfect_lt_iff (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi
    hx hy

/-- Two-interval decomposition of the unclipped weak-user ratio event when
$Z_2 \zeta > 1 - \alpha$ and $x \ne x_{\mathrm{pole},2}$. -/
theorem ratio22Imperfect_lt_iff_of_mul_gt {α ρ_t γ_th ζ Pi₂ x y : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₂) (hZ : 1 - α < Z2 α γ_th ρ_t * ζ) (hx : 0 ≤ x) (hy : 0 < y)
    (hne : x ≠ imperfectPole2 α ρ_t γ_th ζ) :
    (1 + sinr22Imperfect α ρ_t γ_th ζ x) / (1 + sinr21 α ρ_t y) < Pi₂ ↔
      x < quadW2 α ρ_t γ_th ζ Pi₂ y ∨ imperfectPole2 α ρ_t γ_th ζ < x := by
  rw [sinr22Imperfect_eq_sinr11Imperfect, sinr21_eq_sinr12, quadW2_eq_quadW1,
    imperfectPole2_eq_imperfectPole1]
  rw [Z2_eq_Z1] at hZ
  rw [imperfectPole2_eq_imperfectPole1] at hne
  exact ratio11Imperfect_lt_iff_of_mul_gt (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hZ
    hx hy hne

end WeakUserQuadratic

section PerfectAndProposedThresholds

/-- Perfect-SIC channel-gain outage threshold
$W_1^p = \frac{\Pi_1 (1 + \gamma_{12}(y)) - 1}{\alpha \rho_t}$ for strong user $U_1$. -/
noncomputable def perfectW1 (α ρ_t Pi₁ y : ℝ) : ℝ :=
  (Pi₁ * (1 + sinr12 α ρ_t y) - 1) / (α * ρ_t)

theorem perfectW1_def (α ρ_t Pi₁ y : ℝ) :
    perfectW1 α ρ_t Pi₁ y = (Pi₁ * (1 + sinr12 α ρ_t y) - 1) / (α * ρ_t) := by rfl

/-- Perfect-SIC channel-gain outage threshold
$W_2^p = \frac{\Pi_2 (1 + \gamma_{21}(y)) - 1}{(1 - \alpha) \rho_t}$ for weak user $U_2$. -/
noncomputable def perfectW2 (α ρ_t Pi₂ y : ℝ) : ℝ :=
  (Pi₂ * (1 + sinr21 α ρ_t y) - 1) / ((1 - α) * ρ_t)

theorem perfectW2_def (α ρ_t Pi₂ y : ℝ) :
    perfectW2 α ρ_t Pi₂ y = (Pi₂ * (1 + sinr21 α ρ_t y) - 1) / ((1 - α) * ρ_t) := by rfl

/-- Exchange symmetry $W_2^p(\alpha) = W_1^p(1 - \alpha)$. -/
theorem perfectW2_eq_perfectW1 (α ρ_t Pi₂ y : ℝ) :
    perfectW2 α ρ_t Pi₂ y = perfectW1 (1 - α) ρ_t Pi₂ y := by
  rw [perfectW2_def, perfectW1_def, sinr21_eq_sinr12]

/-- Explicit `[globecom]` algebraic expansion
$W_1^p = \frac{\Pi_1 y}{(1 - \alpha) \rho_t y + 1} + \frac{\Pi_1 - 1}{\alpha \rho_t}$. -/
theorem perfectW1_eq_add {α ρ_t Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t)
    (hy : 0 ≤ y) :
    perfectW1 α ρ_t Pi₁ y =
      Pi₁ * y / ((1 - α) * ρ_t * y + 1) + (Pi₁ - 1) / (α * ρ_t) := by
  rw [perfectW1_def, sinr12_def]
  have h1 : 0 < (1 - α) * y + ρ_t⁻¹ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hα₁) hy) (inv_pos.mpr hρ)
  have h2 : 0 < (1 - α) * ρ_t * y + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) hρ.le) hy) zero_lt_one
  field_simp [hα₀.ne', hρ.ne', h1.ne', h2.ne']
  ring

/-- Explicit `[globecom]` algebraic expansion for $W_2^p$. -/
theorem perfectW2_eq_add {α ρ_t Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hy : 0 ≤ y) :
    perfectW2 α ρ_t Pi₂ y =
      Pi₂ * y / (α * ρ_t * y + 1) + (Pi₂ - 1) / ((1 - α) * ρ_t) := by
  rw [perfectW2_eq_perfectW1]
  simpa [sub_sub_cancel] using perfectW1_eq_add (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hy

/-- Nonnegativity of $W_1^p$ for $\alpha \in (0, 1]$, $\rho_t > 0$, $\Pi_1 \ge 1$, and $y \ge 0$. -/
theorem perfectW1_nonneg {α ρ_t Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t)
    (hPi : 1 ≤ Pi₁) (hy : 0 ≤ y) :
    0 ≤ perfectW1 α ρ_t Pi₁ y := by
  rw [perfectW1_def]
  have h12 : 0 ≤ sinr12 α ρ_t y := sinr12_nonneg hα₀.le hα₁ hρ.le hy
  exact div_nonneg (by nlinarith) (mul_pos hα₀ hρ).le

/-- Nonnegativity of $W_2^p$ for $\alpha \in [0, 1)$, $\rho_t > 0$, $\Pi_2 \ge 1$, and $y \ge 0$. -/
theorem perfectW2_nonneg {α ρ_t Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hPi : 1 ≤ Pi₂) (hy : 0 ≤ y) :
    0 ≤ perfectW2 α ρ_t Pi₂ y := by
  rw [perfectW2_eq_perfectW1]
  exact perfectW1_nonneg (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hPi hy

/-- Positivity of the perfect-SIC outage threshold $W_1^p$ for $\alpha \in (0, 1]$, $\rho_t > 0$,
$\Pi_1 \ge 1$, and $y > 0$. -/
theorem perfectW1_pos {α ρ_t Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t)
    (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    0 < perfectW1 α ρ_t Pi₁ y := by
  rw [perfectW1_def]
  have h12 : 0 < sinr12 α ρ_t y := sinr12_pos hα₀ hα₁ hρ hy
  exact div_pos (by nlinarith) (mul_pos hα₀ hρ)

/-- Positivity of the perfect-SIC outage threshold $W_2^p$ for $\alpha \in [0, 1)$, $\rho_t > 0$,
$\Pi_2 \ge 1$, and $y > 0$. -/
theorem perfectW2_pos {α ρ_t Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hPi : 1 ≤ Pi₂) (hy : 0 < y) :
    0 < perfectW2 α ρ_t Pi₂ y := by
  rw [perfectW2_eq_perfectW1]
  exact perfectW1_pos (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hPi hy

/-- Equivalence between perfect-SIC secrecy outage at $U_1$ and $x < W_1^p$. -/
theorem ratio11Perfect_lt_iff_lt_perfectW1 {α ρ_t Pi₁ x y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hy : 0 ≤ y) :
    (1 + sinr11Perfect α ρ_t x) / (1 + sinr12 α ρ_t y) < Pi₁ ↔
      x < perfectW1 α ρ_t Pi₁ y := by
  rw [sinr11Perfect_def, perfectW1_def]
  have hden : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁ hρ.le hy]
  rw [div_lt_iff₀ hden, lt_div_iff₀ (mul_pos hα₀ hρ)]
  constructor <;> intro h <;> linarith

/-- Equivalence between perfect-SIC secrecy outage at $U_2$ and $x < W_2^p$. -/
theorem ratio22Perfect_lt_iff_lt_perfectW2 {α ρ_t Pi₂ x y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hy : 0 ≤ y) :
    (1 + sinr22Perfect α ρ_t x) / (1 + sinr21 α ρ_t y) < Pi₂ ↔
      x < perfectW2 α ρ_t Pi₂ y := by
  rw [sinr22Perfect_eq_sinr11Perfect, sinr21_eq_sinr12, perfectW2_eq_perfectW1]
  exact ratio11Perfect_lt_iff_lt_perfectW1 (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hy

/-- Comparison $W_1^p \le W_1$ when $\gamma_{21}(W_1^p) \le \gamma_{\mathrm{th}}$. -/
theorem perfectW1_le_quadW1 {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (h21 : sinr21 α ρ_t (perfectW1 α ρ_t Pi₁ y) ≤ γ_th) :
    perfectW1 α ρ_t Pi₁ y ≤ quadW1 α ρ_t γ_th ζ Pi₁ y := by
  set x := perfectW1 α ρ_t Pi₁ y
  have hx : 0 < x := perfectW1_pos hα₀ hα₁.le hρ hPi hy
  have hd : 0 < denom1 α ρ_t γ_th ζ x := by
    rw [denom1_def]
    exact mul_pos (mul_pos hρ (by positivity))
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h21) hζ) (inv_pos.mpr hρ))
  have himp : sinr11Imperfect α ρ_t γ_th ζ x ≤ sinr11Perfect α ρ_t x :=
    sinr11Imperfect_le_sinr11Perfect hα₀.le hρ hζ hx.le h21
  have hden : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁.le hρ.le hy.le]
  have hx_eq : x = (Pi₁ * (1 + sinr12 α ρ_t y) - 1) / (α * ρ_t) := perfectW1_def α ρ_t Pi₁ y
  have hperf : (1 + sinr11Perfect α ρ_t x) / (1 + sinr12 α ρ_t y) = Pi₁ := by
    rw [sinr11Perfect_def, hx_eq]
    field_simp [hα₀.ne', hρ.ne', hden.ne']
    ring
  have hle : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) ≤ Pi₁ := by
    calc (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y)
        ≤ (1 + sinr11Perfect α ρ_t x) / (1 + sinr12 α ρ_t y) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
      _ = Pi₁ := hperf
  exact quadW1_le_of_ratio_le hα₀ hα₁.le hρ hγ hζ hPi hx.le hy hd hle

/-- Strict comparison $W_1^p < W_1$ when $\gamma_{21}(W_1^p) < \gamma_{\mathrm{th}}$ and
$\zeta > 0$. -/
theorem perfectW1_lt_quadW1_of_lt {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 < ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (h21 : sinr21 α ρ_t (perfectW1 α ρ_t Pi₁ y) < γ_th) :
    perfectW1 α ρ_t Pi₁ y < quadW1 α ρ_t γ_th ζ Pi₁ y := by
  set x := perfectW1 α ρ_t Pi₁ y
  have hx : 0 < x := perfectW1_pos hα₀ hα₁.le hρ hPi hy
  have hd : 0 < denom1 α ρ_t γ_th ζ x := denom1_pos_of_sinr21_lt hρ hα₀.le hζ.le hx.le h21
  have himp : sinr11Imperfect α ρ_t γ_th ζ x < sinr11Perfect α ρ_t x := by
    rw [sinr11Imperfect_def, sinr11Perfect_def]
    have hlt : α * x / ((γ_th - sinr21 α ρ_t x) * ζ + ρ_t⁻¹) < α * x / ρ_t⁻¹ :=
      div_lt_div_of_pos_left (mul_pos hα₀ hx) (inv_pos.mpr hρ)
        (lt_add_of_pos_left _ (mul_pos (sub_pos.mpr h21) hζ))
    simpa only [div_inv_eq_mul] using hlt
  have hden : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁.le hρ.le hy.le]
  have hx_eq : x = (Pi₁ * (1 + sinr12 α ρ_t y) - 1) / (α * ρ_t) := perfectW1_def α ρ_t Pi₁ y
  have hperf : (1 + sinr11Perfect α ρ_t x) / (1 + sinr12 α ρ_t y) = Pi₁ := by
    rw [sinr11Perfect_def, hx_eq]
    field_simp [hα₀.ne', hρ.ne', hden.ne']
    ring
  have hlt : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ := by
    calc (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y)
        < (1 + sinr11Perfect α ρ_t x) / (1 + sinr12 α ρ_t y) :=
          div_lt_div_of_pos_right (by linarith) hden
      _ = Pi₁ := hperf
  exact (ratio11Imperfect_lt_iff_of_denom1_pos hα₀ hα₁.le hρ hγ hζ.le hPi hx.le hy hd).mp hlt

private lemma quadW1_le_perfectW1_of_sinr21_gt {α ρ_t γ_th ζ Pi₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (hgt : γ_th < sinr21 α ρ_t (quadW1 α ρ_t γ_th ζ Pi₁ y)) :
    quadW1 α ρ_t γ_th ζ Pi₁ y ≤ perfectW1 α ρ_t Pi₁ y := by
  set w := quadW1 α ρ_t γ_th ζ Pi₁ y
  have hw : 0 < w := quadW1_pos hα₀ hα₁ hρ hγ hζ hPi hy
  have hd : 0 < denom1 α ρ_t γ_th ζ w := denom1_pos_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy
  have hden_pos : 0 < (γ_th - sinr21 α ρ_t w) * ζ + ρ_t⁻¹ := by
    rw [denom1_def] at hd
    exact pos_of_mul_pos_right hd (mul_pos hρ (by positivity)).le
  have hden_le : (γ_th - sinr21 α ρ_t w) * ζ + ρ_t⁻¹ ≤ ρ_t⁻¹ :=
    add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt.le) hζ)
  have hperf_le : sinr11Perfect α ρ_t w ≤ sinr11Imperfect α ρ_t γ_th ζ w := by
    rw [sinr11Perfect_def, sinr11Imperfect_def]
    have hle := div_le_div_of_nonneg_left (mul_nonneg hα₀.le hw.le) hden_pos hden_le
    simpa only [div_inv_eq_mul] using hle
  have h12 : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁ hρ.le hy.le]
  have hrat : (1 + sinr11Perfect α ρ_t w) / (1 + sinr12 α ρ_t y) ≤ Pi₁ := by
    calc (1 + sinr11Perfect α ρ_t w) / (1 + sinr12 α ρ_t y)
        ≤ (1 + sinr11Imperfect α ρ_t γ_th ζ w) / (1 + sinr12 α ρ_t y) :=
          div_le_div_of_nonneg_right (by linarith) h12.le
      _ = Pi₁ := ratio11Imperfect_eq_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy
  by_contra! hlt
  rw [perfectW1_def, div_lt_iff₀ (mul_pos hα₀ hρ)] at hlt
  have h11 : Pi₁ * (1 + sinr12 α ρ_t y) < 1 + sinr11Perfect α ρ_t w := by
    rw [sinr11Perfect_def]
    linarith
  exact hrat.not_gt ((lt_div_iff₀ h12).mpr h11)

/-- Comparison $W_1 \le W_1^p$ when $\gamma_{\mathrm{th}} < \gamma_{21}(W_1^p)$. -/
theorem quadW1_le_perfectW1_of_lt {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (h21 : γ_th < sinr21 α ρ_t (perfectW1 α ρ_t Pi₁ y)) :
    quadW1 α ρ_t γ_th ζ Pi₁ y ≤ perfectW1 α ρ_t Pi₁ y := by
  by_contra! hlt
  have hwp : 0 < perfectW1 α ρ_t Pi₁ y := perfectW1_pos hα₀ hα₁.le hρ hPi hy
  have h21_w : γ_th < sinr21 α ρ_t (quadW1 α ρ_t γ_th ζ Pi₁ y) :=
    h21.trans (sinr21_strictMono hα₀.le hα₁ hρ hwp.le hlt)
  exact hlt.not_ge (quadW1_le_perfectW1_of_sinr21_gt hα₀ hα₁.le hρ hγ hζ hPi hy h21_w)

/-- Strict comparison $W_1 < W_1^p$ when $\gamma_{\mathrm{th}} < \gamma_{21}(W_1^p)$ and
$\zeta > 0$. -/
theorem quadW1_lt_perfectW1_of_lt {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 < ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (h21 : γ_th < sinr21 α ρ_t (perfectW1 α ρ_t Pi₁ y)) :
    quadW1 α ρ_t γ_th ζ Pi₁ y < perfectW1 α ρ_t Pi₁ y := by
  have hle := quadW1_le_perfectW1_of_lt hα₀ hα₁ hρ hγ hζ.le hPi hy h21
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set wp := perfectW1 α ρ_t Pi₁ y
  have hwp : 0 < wp := perfectW1_pos hα₀ hα₁.le hρ hPi hy
  have hd : 0 < denom1 α ρ_t γ_th ζ wp :=
    heq ▸ denom1_pos_at_quadW1 hα₀ hα₁.le hρ hγ hζ.le hPi hy
  have hden_pos : 0 < (γ_th - sinr21 α ρ_t wp) * ζ + ρ_t⁻¹ := by
    rw [denom1_def] at hd
    exact pos_of_mul_pos_right hd (mul_pos hρ (by positivity)).le
  have hden_lt : (γ_th - sinr21 α ρ_t wp) * ζ + ρ_t⁻¹ < ρ_t⁻¹ :=
    add_lt_of_neg_left _ (mul_neg_of_neg_of_pos (sub_neg.mpr h21) hζ)
  have hperf_lt : sinr11Perfect α ρ_t wp < sinr11Imperfect α ρ_t γ_th ζ wp := by
    rw [sinr11Perfect_def, sinr11Imperfect_def]
    have hlt := div_lt_div_of_pos_left (mul_pos hα₀ hwp) hden_pos hden_lt
    simpa only [div_inv_eq_mul] using hlt
  have h12 : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁.le hρ.le hy.le]
  have hwp_eq : wp = (Pi₁ * (1 + sinr12 α ρ_t y) - 1) / (α * ρ_t) := perfectW1_def α ρ_t Pi₁ y
  have hperf_eq : (1 + sinr11Perfect α ρ_t wp) / (1 + sinr12 α ρ_t y) = Pi₁ := by
    rw [sinr11Perfect_def, hwp_eq]
    field_simp [hα₀.ne', hρ.ne', h12.ne']
    ring
  have himp_eq : (1 + sinr11Imperfect α ρ_t γ_th ζ wp) / (1 + sinr12 α ρ_t y) = Pi₁ :=
    heq ▸ ratio11Imperfect_eq_at_quadW1 hα₀ hα₁.le hρ hγ hζ.le hPi hy
  have hstrict : (1 + sinr11Perfect α ρ_t wp) / (1 + sinr12 α ρ_t y) <
      (1 + sinr11Imperfect α ρ_t γ_th ζ wp) / (1 + sinr12 α ρ_t y) :=
    div_lt_div_of_pos_right (by linarith) h12
  linarith

/-- Comparison $W_2^p \le W_2$ when $\gamma_{12}(W_2^p) \le \gamma_{\mathrm{th}}$. -/
theorem perfectW2_le_quadW2 {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y)
    (h12 : sinr12 α ρ_t (perfectW2 α ρ_t Pi₂ y) ≤ γ_th) :
    perfectW2 α ρ_t Pi₂ y ≤ quadW2 α ρ_t γ_th ζ Pi₂ y := by
  rw [perfectW2_eq_perfectW1, quadW2_eq_quadW1]
  rw [sinr12_eq_sinr21, perfectW2_eq_perfectW1] at h12
  exact perfectW1_le_quadW1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi hy h12

/-- Strict comparison $W_2^p < W_2$ when $\gamma_{12}(W_2^p) < \gamma_{\mathrm{th}}$ and
$\zeta > 0$. -/
theorem perfectW2_lt_quadW2_of_lt {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 < ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y)
    (h12 : sinr12 α ρ_t (perfectW2 α ρ_t Pi₂ y) < γ_th) :
    perfectW2 α ρ_t Pi₂ y < quadW2 α ρ_t γ_th ζ Pi₂ y := by
  rw [perfectW2_eq_perfectW1, quadW2_eq_quadW1]
  rw [sinr12_eq_sinr21, perfectW2_eq_perfectW1] at h12
  exact perfectW1_lt_quadW1_of_lt (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi hy h12

/-- Strict comparison $W_2 < W_2^p$ when $\gamma_{\mathrm{th}} < \gamma_{12}(W_2^p)$ and
$\zeta > 0$. -/
theorem quadW2_lt_perfectW2_of_lt {α ρ_t γ_th ζ Pi₂ y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 < ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y)
    (h12 : γ_th < sinr12 α ρ_t (perfectW2 α ρ_t Pi₂ y)) :
    quadW2 α ρ_t γ_th ζ Pi₂ y < perfectW2 α ρ_t Pi₂ y := by
  rw [perfectW2_eq_perfectW1, quadW2_eq_quadW1]
  rw [sinr12_eq_sinr21, perfectW2_eq_perfectW1] at h12
  exact quadW1_lt_perfectW1_of_lt (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi hy h12

/-- Exact pointwise characterization of the strong-user secrecy outage event under the proposed
piecewise SINR model:
$\frac{1 + \gamma_{11[P]}(x)}{1 + \gamma_{12}(y)} < \Pi_1 \iff x < \max(W_1(y), W_1^p(y))$. -/
theorem ratio11Proposed_lt_iff_lt_max {α ρ_t γ_th ζ Pi₁ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hx : 0 ≤ x) (hy : 0 < y) :
    (1 + sinr11Proposed α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ ↔
      x < max (quadW1 α ρ_t γ_th ζ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) := by
  set w := quadW1 α ρ_t γ_th ζ Pi₁ y
  set wp := perfectW1 α ρ_t Pi₁ y
  have hw : 0 < w := quadW1_pos hα₀ hα₁.le hρ hγ.le hζ hPi hy
  have hwp : 0 < wp := perfectW1_pos hα₀ hα₁.le hρ hPi hy
  rcases le_or_gt (sinr21 α ρ_t wp) γ_th with hwp_le | hwp_gt
  · have hmax : max w wp = w := max_eq_left (perfectW1_le_quadW1 hα₀ hα₁ hρ hγ.le hζ hPi hy hwp_le)
    have hw_21 : sinr21 α ρ_t w ≤ γ_th := by
      by_contra! hw_gt
      have hle := quadW1_le_perfectW1_of_sinr21_gt hα₀ hα₁.le hρ hγ.le hζ hPi hy hw_gt
      rcases eq_or_lt_of_le hle with heq | hlt
      · dsimp only [w] at hw_gt
        dsimp only [wp] at hwp_le
        rw [heq] at hw_gt
        linarith
      · exact (hw_gt.trans (sinr21_strictMono hα₀.le hα₁ hρ hw.le hlt)).not_ge hwp_le
    rw [hmax, sinr11Proposed_def]
    split_ifs with hx21
    · exact ratio11Imperfect_lt_iff_of_denom1_pos hα₀ hα₁.le hρ hγ.le hζ hPi hx hy
        (denom1_pos_of_sinr21_lt hρ hα₀.le hζ hx hx21)
    · rw [ratio11Perfect_lt_iff_lt_perfectW1 hα₀ hα₁.le hρ hy.le]
      have hge_wp : wp ≤ x := by
        by_contra! hlt
        exact hx21 ((sinr21_strictMono hα₀.le hα₁ hρ hx hlt).trans_le hwp_le)
      have hge_w : w ≤ x := by
        by_contra! hlt
        exact hx21 ((sinr21_strictMono hα₀.le hα₁ hρ hx hlt).trans_le hw_21)
      exact iff_of_false hge_wp.not_gt hge_w.not_gt
  · have hmax : max w wp = wp :=
      max_eq_right (quadW1_le_perfectW1_of_lt hα₀ hα₁ hρ hγ.le hζ hPi hy hwp_gt)
    rw [hmax, sinr11Proposed_def]
    split_ifs with hx21
    · have hlt_wp : x < wp := by
        by_contra! hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hx21.not_ge hwp_gt.le
        · exact hx21.not_ge (hwp_gt.trans (sinr21_strictMono hα₀.le hα₁ hρ hwp.le hgt)).le
      have h12 : 0 < 1 + sinr12 α ρ_t y := by
        linarith [sinr12_nonneg hα₀.le hα₁.le hρ.le hy.le]
      have himp_le : sinr11Imperfect α ρ_t γ_th ζ x ≤ sinr11Perfect α ρ_t x :=
        sinr11Imperfect_le_sinr11Perfect hα₀.le hρ hζ hx hx21.le
      have hrat_lt : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ := by
        calc (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y)
            ≤ (1 + sinr11Perfect α ρ_t x) / (1 + sinr12 α ρ_t y) :=
              div_le_div_of_nonneg_right (by linarith) h12.le
          _ < Pi₁ := (ratio11Perfect_lt_iff_lt_perfectW1 hα₀ hα₁.le hρ hy.le).mpr hlt_wp
      exact iff_of_true hrat_lt hlt_wp
    · exact ratio11Perfect_lt_iff_lt_perfectW1 hα₀ hα₁.le hρ hy.le

/-- Exact pointwise characterization of the weak-user secrecy outage event under the proposed
piecewise SINR model:
$\frac{1 + \gamma_{22[P]}(x)}{1 + \gamma_{21}(y)} < \Pi_2 \iff x < \max(W_2(y), W_2^p(y))$. -/
theorem ratio22Proposed_lt_iff_lt_max {α ρ_t γ_th ζ Pi₂ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₂) (hx : 0 ≤ x) (hy : 0 < y) :
    (1 + sinr22Proposed α ρ_t γ_th ζ x) / (1 + sinr21 α ρ_t y) < Pi₂ ↔
      x < max (quadW2 α ρ_t γ_th ζ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) := by
  rw [sinr22Proposed_eq_sinr11Proposed, sinr21_eq_sinr12, quadW2_eq_quadW1,
    perfectW2_eq_perfectW1]
  exact ratio11Proposed_lt_iff_lt_max (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi hx hy

/-- When $Z_1 \le 0$, $\max(W_1(y), W_1^p(y)) = W_1(y)$ for all $y > 0$. -/
theorem max_quadW1_perfectW1_of_Z1_nonpos {α ρ_t γ_th ζ Pi₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hy : 0 < y) (hZ : Z1 α γ_th ρ_t ≤ 0) :
    max (quadW1 α ρ_t γ_th ζ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) =
      quadW1 α ρ_t γ_th ζ Pi₁ y := by
  have hwp : 0 ≤ perfectW1 α ρ_t Pi₁ y := perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le
  have h21 : sinr21 α ρ_t (perfectW1 α ρ_t Pi₁ y) ≤ γ_th :=
    (sinr21_lt_of_Z1_nonpos hα₀.le hρ hγ hwp hZ).le
  exact max_eq_left (perfectW1_le_quadW1 hα₀ hα₁ hρ hγ.le hζ hPi hy h21)

/-- When $Z_2 \le 0$, $\max(W_2(y), W_2^p(y)) = W_2(y)$ for all $y > 0$. -/
theorem max_quadW2_perfectW2_of_Z2_nonpos {α ρ_t γ_th ζ Pi₂ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₂) (hy : 0 < y) (hZ : Z2 α γ_th ρ_t ≤ 0) :
    max (quadW2 α ρ_t γ_th ζ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) =
      quadW2 α ρ_t γ_th ζ Pi₂ y := by
  rw [quadW2_eq_quadW1, perfectW2_eq_perfectW1]
  rw [Z2_eq_Z1] at hZ
  exact max_quadW1_perfectW1_of_Z1_nonpos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi hy hZ

end PerfectAndProposedThresholds

end Papers.arxiv_2308_08804

end
