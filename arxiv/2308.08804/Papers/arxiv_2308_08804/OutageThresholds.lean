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

public import Papers.arxiv_2308_08804.ResidualInterference

/-!
# First-Stage SIC and Strong-User Secrecy Outage Quadratic Thresholds

Formalizes the Section 4.1 first-stage SIC threshold coefficients $Z_1, Z_2$ and the strong-user
($U_1$) imperfect-SIC secrecy outage quadratic coefficients $A_1, B_1, C_1$, roots
$V_1 < 0 < W_1$, and denominator-pole analysis from `arXiv:2308.08804v1`.

## Main declarations

* `Papers.«arxiv-2308.08804».Z1`, `Papers.«arxiv-2308.08804».Z2`: first-stage SIC threshold
  coefficients $Z_1 = ((1 - \alpha) - \alpha \gamma_{\mathrm{th}}) \rho_t$ and
  $Z_2 = (\alpha - (1 - \alpha) \gamma_{\mathrm{th}}) \rho_t$, with sign characterizations and
  first-stage outage equivalences.
* `Papers.«arxiv-2308.08804».K1`, `Papers.«arxiv-2308.08804».quadA1`,
  `Papers.«arxiv-2308.08804».quadB1`, `Papers.«arxiv-2308.08804».quadC1`,
  `Papers.«arxiv-2308.08804».quadV1`, `Papers.«arxiv-2308.08804».quadW1`,
  `Papers.«arxiv-2308.08804».denom1`: strong-user ($U_1$) imperfect-SIC secrecy outage quadratic
  coefficients, roots, cleared denominator, and outage equivalences.
* `Papers.«arxiv-2308.08804».imperfectPole1`,
  `Papers.«arxiv-2308.08804».ratio11Imperfect_lt_iff_of_mul_gt`: unclipped denominator pole and
  two-interval decomposition when $Z_1 \zeta > \alpha$.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Section `\label{section5}`):

* First-stage SIC threshold decomposition (`\label{SOP_1}`, `\label{SOP_2}`): `Z1`, `Z2` and
  first-stage SINR threshold lemmas.
* Strong-user imperfect-SIC outage quadratic (`\label{SOP_1i}`, `\label{A1B1C1}`): `K1`, `quadA1`,
  `quadB1`, `quadC1`, `quadV1`, `quadW1`, `denom1`, and outage threshold equivalences.

## Formalization notes

Equation `\label{SOP_1i}` clears the denominator of $\gamma_{11[P]}^i$ globally on
$[0, \infty)$; this preserves inequality direction iff $Z_1 \zeta \le \alpha$. On the physical
imperfect-SIC event $\gamma_{21} < \gamma_{\mathrm{th}}$ the denominator is unconditionally
positive (`sinr21_lt_and_ratio11Imperfect_lt_iff`); when $Z_1 \zeta > \alpha$, the unclipped ratio
event splits into $[0, W_1) \sqcup (x_{\mathrm{pole},1}, \infty)$
(`ratio11Imperfect_lt_iff_of_mul_gt`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_08804

section QuadraticHelpers

private lemma quad_disc_pos {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    0 < b ^ 2 - 4 * a * c := by
  have h1 : 0 ≤ b ^ 2 := sq_nonneg b
  have h2 : 0 < -4 * a * c := by nlinarith
  linarith

private lemma quad_negRoot_neg {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) < 0 := by
  have hsq : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hlt : |b| < Real.sqrt (b ^ 2 - 4 * a * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hsq
  have hnum : -b - Real.sqrt (b ^ 2 - 4 * a * c) < 0 := by
    linarith [neg_le_abs b]
  exact div_neg_of_neg_of_pos hnum (by positivity)

private lemma quad_posRoot_pos {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    0 < (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hsq : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hlt : |b| < Real.sqrt (b ^ 2 - 4 * a * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hsq
  have hnum : 0 < -b + Real.sqrt (b ^ 2 - 4 * a * c) := by
    linarith [le_abs_self b]
  exact div_pos hnum (by positivity)

private lemma quad_eq_mul_roots {a b c x : ℝ} (ha : a ≠ 0) (hdisc : 0 ≤ b ^ 2 - 4 * a * c) :
    a * x ^ 2 + b * x + c =
      a * (x - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
        (x - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
  have h1 : x - (-b - s) / (2 * a) = (2 * a * x + b + s) / (2 * a) := by
    field_simp
    ring
  have h2 : x - (-b + s) / (2 * a) = (2 * a * x + b - s) / (2 * a) := by
    field_simp
    ring
  rw [h1, h2]
  calc a * x ^ 2 + b * x + c
      = (4 * a ^ 2 * x ^ 2 + 4 * a * b * x + 4 * a * c) / (4 * a) := by
          field_simp
    _ = ((2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by ring
    _ = ((2 * a * x + b) ^ 2 - s ^ 2) / (4 * a) := by rw [hs]
    _ = a * ((2 * a * x + b + s) / (2 * a)) * ((2 * a * x + b - s) / (2 * a)) := by
          field_simp
          ring

private lemma quad_eval_posRoot {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    let w := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    a * w ^ 2 + b * w + c = 0 := by
  intro w
  rw [quad_eq_mul_roots ha.ne' (quad_disc_pos ha hc).le, sub_self, mul_zero]

private lemma quad_lt_zero_iff {a b c x : ℝ} (ha : 0 < a) (hc : c < 0) :
    let v := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    let w := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    a * x ^ 2 + b * x + c < 0 ↔ v < x ∧ x < w := by
  intro v w
  have hvw : v < w := (quad_negRoot_neg ha hc).trans (quad_posRoot_pos ha hc)
  rw [quad_eq_mul_roots ha.ne' (quad_disc_pos ha hc).le, mul_assoc]
  constructor
  · intro h
    rcases mul_neg_iff.mp h with ⟨_, hprod⟩ | ⟨ha', _⟩
    · rcases mul_neg_iff.mp hprod with ⟨hvx, hxw⟩ | ⟨hxv, hwx⟩
      · exact ⟨sub_pos.mp hvx, sub_neg.mp hxw⟩
      · exact absurd ((sub_neg.mp hxv).trans (hvw.trans (sub_pos.mp hwx))) (lt_irrefl x)
    · exact absurd ha' ha.not_gt
  · rintro ⟨hvx, hxw⟩
    exact mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg (sub_pos.mpr hvx) (sub_neg.mpr hxw))

private lemma quad_gt_zero_of_gt_posRoot {a b c x : ℝ} (ha : 0 < a) (hc : c < 0)
    (hx : (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) < x) :
    0 < a * x ^ 2 + b * x + c := by
  have hv : (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) < x :=
    ((quad_negRoot_neg ha hc).trans (quad_posRoot_pos ha hc)).trans hx
  rw [quad_eq_mul_roots ha.ne' (quad_disc_pos ha hc).le]
  exact mul_pos (mul_pos ha (sub_pos.mpr hv)) (sub_pos.mpr hx)

end QuadraticHelpers

section FirstStageThresholds

/-- First-stage SIC threshold coefficient $Z_1 = ((1 - \alpha) - \alpha \gamma_{\mathrm{th}})
\rho_t$ at strong user $U_1$. -/
noncomputable def Z1 (α γ_th ρ_t : ℝ) : ℝ := ((1 - α) - α * γ_th) * ρ_t

theorem Z1_def (α γ_th ρ_t : ℝ) : Z1 α γ_th ρ_t = ((1 - α) - α * γ_th) * ρ_t := by rfl

/-- First-stage SIC threshold coefficient $Z_2 = (\alpha - (1 - \alpha) \gamma_{\mathrm{th}})
\rho_t$ at weak user $U_2$. -/
noncomputable def Z2 (α γ_th ρ_t : ℝ) : ℝ := (α - (1 - α) * γ_th) * ρ_t

theorem Z2_def (α γ_th ρ_t : ℝ) : Z2 α γ_th ρ_t = (α - (1 - α) * γ_th) * ρ_t := by rfl

/-- Exchange symmetry $Z_2(\alpha) = Z_1(1 - \alpha)$. -/
theorem Z2_eq_Z1 (α γ_th ρ_t : ℝ) : Z2 α γ_th ρ_t = Z1 (1 - α) γ_th ρ_t := by
  rw [Z2_def, Z1_def]
  ring

/-- Characterization of $Z_1 > 0$ in terms of power allocation $\alpha < \frac{1}{1 +
\gamma_{\mathrm{th}}}$. -/
theorem Z1_pos_iff {α γ_th ρ_t : ℝ} (hρ : 0 < ρ_t) (hγ : 0 < γ_th) :
    0 < Z1 α γ_th ρ_t ↔ α < 1 / (1 + γ_th) := by
  rw [Z1_def, mul_pos_iff_of_pos_right hρ, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Characterization of $Z_1 \le 0$ in terms of power allocation $\frac{1}{1 +
\gamma_{\mathrm{th}}} \le \alpha$. -/
theorem Z1_nonpos_iff {α γ_th ρ_t : ℝ} (hρ : 0 < ρ_t) (hγ : 0 < γ_th) :
    Z1 α γ_th ρ_t ≤ 0 ↔ 1 / (1 + γ_th) ≤ α := by
  rw [← not_lt, Z1_pos_iff hρ hγ, not_lt]

/-- First-stage SIC failure $\gamma_{21}(x) < \gamma_{\mathrm{th}}$ is equivalent to
$x Z_1 < \gamma_{\mathrm{th}}$ for $\alpha \ge 0$, $\rho_t > 0$, and $x \ge 0$. -/
theorem sinr21_lt_iff_mul_Z1_lt {α ρ_t γ_th x : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t) (hx : 0 ≤ x) :
    sinr21 α ρ_t x < γ_th ↔ x * Z1 α γ_th ρ_t < γ_th := by
  rw [sinr21_def, Z1_def]
  have hden : 0 < α * x + ρ_t⁻¹ := add_pos_of_nonneg_of_pos (mul_nonneg hα hx) (inv_pos.mpr hρ)
  rw [div_lt_iff₀ hden, ← mul_lt_mul_iff_left₀ hρ]
  have h1 : γ_th * (α * x + ρ_t⁻¹) * ρ_t = γ_th * α * x * ρ_t + γ_th := by
    field_simp
  have h2 : x * (((1 - α) - α * γ_th) * ρ_t) = (1 - α) * x * ρ_t - γ_th * α * x * ρ_t := by ring
  rw [h1, h2]
  exact sub_lt_iff_lt_add'.symm

/-- When $Z_1 > 0$, first-stage SIC failure $\gamma_{21}(x) < \gamma_{\mathrm{th}}$ is
equivalent to $x < \gamma_{\mathrm{th}} / Z_1$. -/
theorem sinr21_lt_iff_lt_div_Z1 {α ρ_t γ_th x : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t) (hx : 0 ≤ x)
    (hZ : 0 < Z1 α γ_th ρ_t) :
    sinr21 α ρ_t x < γ_th ↔ x < γ_th / Z1 α γ_th ρ_t := by
  rw [sinr21_lt_iff_mul_Z1_lt hα hρ hx, lt_div_iff₀ hZ]

/-- When $Z_1 \le 0$ and $\gamma_{\mathrm{th}} > 0$, first-stage SIC failure
$\gamma_{21}(x) < \gamma_{\mathrm{th}}$ holds for all $x \ge 0$. -/
theorem sinr21_lt_of_Z1_nonpos {α ρ_t γ_th x : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t) (hγ : 0 < γ_th)
    (hx : 0 ≤ x) (hZ : Z1 α γ_th ρ_t ≤ 0) :
    sinr21 α ρ_t x < γ_th := by
  rw [sinr21_lt_iff_mul_Z1_lt hα hρ hx]
  exact (mul_nonpos_of_nonneg_of_nonpos hx hZ).trans_lt hγ

/-- Characterization of $Z_2 > 0$ in terms of power allocation $\frac{\gamma_{\mathrm{th}}}{1 +
\gamma_{\mathrm{th}}} < \alpha$. -/
theorem Z2_pos_iff {α γ_th ρ_t : ℝ} (hρ : 0 < ρ_t) (hγ : 0 < γ_th) :
    0 < Z2 α γ_th ρ_t ↔ γ_th / (1 + γ_th) < α := by
  rw [Z2_eq_Z1, Z1_pos_iff hρ hγ, sub_lt_comm]
  have h1 : 1 - 1 / (1 + γ_th) = γ_th / (1 + γ_th) := by
    field_simp
    ring
  rw [h1]

/-- Characterization of $Z_2 \le 0$ in terms of power allocation $\alpha \le
\frac{\gamma_{\mathrm{th}}}{1 + \gamma_{\mathrm{th}}}$. -/
theorem Z2_nonpos_iff {α γ_th ρ_t : ℝ} (hρ : 0 < ρ_t) (hγ : 0 < γ_th) :
    Z2 α γ_th ρ_t ≤ 0 ↔ α ≤ γ_th / (1 + γ_th) := by
  rw [← not_lt, Z2_pos_iff hρ hγ, not_lt]

/-- First-stage SIC failure $\gamma_{12}(x) < \gamma_{\mathrm{th}}$ is equivalent to
$x Z_2 < \gamma_{\mathrm{th}}$ for $\alpha \le 1$, $\rho_t > 0$, and $x \ge 0$. -/
theorem sinr12_lt_iff_mul_Z2_lt {α ρ_t γ_th x : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ_t) (hx : 0 ≤ x) :
    sinr12 α ρ_t x < γ_th ↔ x * Z2 α γ_th ρ_t < γ_th := by
  rw [sinr12_eq_sinr21, Z2_eq_Z1]
  exact sinr21_lt_iff_mul_Z1_lt (sub_nonneg.mpr hα) hρ hx

/-- When $Z_2 > 0$, first-stage SIC failure $\gamma_{12}(x) < \gamma_{\mathrm{th}}$ is
equivalent to $x < \gamma_{\mathrm{th}} / Z_2$. -/
theorem sinr12_lt_iff_lt_div_Z2 {α ρ_t γ_th x : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ_t) (hx : 0 ≤ x)
    (hZ : 0 < Z2 α γ_th ρ_t) :
    sinr12 α ρ_t x < γ_th ↔ x < γ_th / Z2 α γ_th ρ_t := by
  rw [sinr12_lt_iff_mul_Z2_lt hα hρ hx, lt_div_iff₀ hZ]

/-- When $Z_2 \le 0$ and $\gamma_{\mathrm{th}} > 0$, first-stage SIC failure
$\gamma_{12}(x) < \gamma_{\mathrm{th}}$ holds for all $x \ge 0$. -/
theorem sinr12_lt_of_Z2_nonpos {α ρ_t γ_th x : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th)
    (hx : 0 ≤ x) (hZ : Z2 α γ_th ρ_t ≤ 0) :
    sinr12 α ρ_t x < γ_th := by
  rw [sinr12_lt_iff_mul_Z2_lt hα hρ hx]
  exact (mul_nonpos_of_nonneg_of_nonpos hx hZ).trans_lt hγ

end FirstStageThresholds

section StrongUserQuadratic

/-- Auxiliary factor $K_1 = (1 - \alpha) y \rho_t + 1$ in the strong-user outage quadratic. -/
noncomputable def K1 (α ρ_t y : ℝ) : ℝ := (1 - α) * y * ρ_t + 1

theorem K1_def (α ρ_t y : ℝ) : K1 α ρ_t y = (1 - α) * y * ρ_t + 1 := by rfl

/-- Leading quadratic coefficient $A_1 = \alpha^2 \rho_t^2 K_1$ for strong user $U_1$. -/
noncomputable def quadA1 (α ρ_t y : ℝ) : ℝ := α ^ 2 * ρ_t ^ 2 * K1 α ρ_t y

theorem quadA1_def (α ρ_t y : ℝ) : quadA1 α ρ_t y = α ^ 2 * ρ_t ^ 2 * K1 α ρ_t y := by rfl

/-- Linear quadratic coefficient $B_1$ for strong user $U_1$ under imperfect SIC. -/
noncomputable def quadB1 (α ρ_t γ_th ζ Pi₁ y : ℝ) : ℝ :=
  (α + (Pi₁ - 1) * (1 - α) * ζ * ρ_t - (Pi₁ - 1) * γ_th * α * ζ * ρ_t - (Pi₁ - 1) * α) *
      K1 α ρ_t y * ρ_t +
    ((1 - α) * ζ * ρ_t - α * γ_th * ζ * ρ_t - α) * Pi₁ * y * α * ρ_t ^ 2

theorem quadB1_def (α ρ_t γ_th ζ Pi₁ y : ℝ) :
    quadB1 α ρ_t γ_th ζ Pi₁ y =
      (α + (Pi₁ - 1) * (1 - α) * ζ * ρ_t - (Pi₁ - 1) * γ_th * α * ζ * ρ_t - (Pi₁ - 1) * α) *
          K1 α ρ_t y * ρ_t +
        ((1 - α) * ζ * ρ_t - α * γ_th * ζ * ρ_t - α) * Pi₁ * y * α * ρ_t ^ 2 := by rfl

/-- Constant quadratic coefficient $C_1$ for strong user $U_1$ under imperfect SIC. -/
noncomputable def quadC1 (α ρ_t γ_th ζ Pi₁ y : ℝ) : ℝ :=
  (-(Pi₁ - 1) * γ_th * ζ * ρ_t - (Pi₁ - 1)) * K1 α ρ_t y -
    Pi₁ * y * α * γ_th * ζ * ρ_t ^ 2 - Pi₁ * y * α * ρ_t

theorem quadC1_def (α ρ_t γ_th ζ Pi₁ y : ℝ) :
    quadC1 α ρ_t γ_th ζ Pi₁ y =
      (-(Pi₁ - 1) * γ_th * ζ * ρ_t - (Pi₁ - 1)) * K1 α ρ_t y -
        Pi₁ * y * α * γ_th * ζ * ρ_t ^ 2 - Pi₁ * y * α * ρ_t := by rfl

/-- Negative root $V_1 = \frac{-B_1 - \sqrt{B_1^2 - 4 A_1 C_1}}{2 A_1}$ of the strong-user
imperfect-SIC secrecy outage quadratic. -/
noncomputable def quadV1 (α ρ_t γ_th ζ Pi₁ y : ℝ) : ℝ :=
  (-quadB1 α ρ_t γ_th ζ Pi₁ y -
      Real.sqrt
        (quadB1 α ρ_t γ_th ζ Pi₁ y ^ 2 - 4 * quadA1 α ρ_t y * quadC1 α ρ_t γ_th ζ Pi₁ y)) /
    (2 * quadA1 α ρ_t y)

theorem quadV1_def (α ρ_t γ_th ζ Pi₁ y : ℝ) :
    quadV1 α ρ_t γ_th ζ Pi₁ y =
      (-quadB1 α ρ_t γ_th ζ Pi₁ y -
          Real.sqrt
            (quadB1 α ρ_t γ_th ζ Pi₁ y ^ 2 - 4 * quadA1 α ρ_t y * quadC1 α ρ_t γ_th ζ Pi₁ y)) /
        (2 * quadA1 α ρ_t y) := by rfl

/-- Positive root $W_1 = \frac{-B_1 + \sqrt{B_1^2 - 4 A_1 C_1}}{2 A_1}$ of the strong-user
imperfect-SIC secrecy outage quadratic. -/
noncomputable def quadW1 (α ρ_t γ_th ζ Pi₁ y : ℝ) : ℝ :=
  (-quadB1 α ρ_t γ_th ζ Pi₁ y +
      Real.sqrt
        (quadB1 α ρ_t γ_th ζ Pi₁ y ^ 2 - 4 * quadA1 α ρ_t y * quadC1 α ρ_t γ_th ζ Pi₁ y)) /
    (2 * quadA1 α ρ_t y)

theorem quadW1_def (α ρ_t γ_th ζ Pi₁ y : ℝ) :
    quadW1 α ρ_t γ_th ζ Pi₁ y =
      (-quadB1 α ρ_t γ_th ζ Pi₁ y +
          Real.sqrt
            (quadB1 α ρ_t γ_th ζ Pi₁ y ^ 2 - 4 * quadA1 α ρ_t y * quadC1 α ρ_t γ_th ζ Pi₁ y)) /
        (2 * quadA1 α ρ_t y) := by rfl

/-- Cleared denominator $\rho_t (\alpha x \rho_t + 1) ((\gamma_{\mathrm{th}} - \gamma_{21}(x))
\zeta + \rho_t^{-1})$ of the strong-user imperfect-SIC SINR $\gamma_{11[P]}^i(x)$. -/
noncomputable def denom1 (α ρ_t γ_th ζ x : ℝ) : ℝ :=
  ρ_t * (α * x * ρ_t + 1) * ((γ_th - sinr21 α ρ_t x) * ζ + ρ_t⁻¹)

theorem denom1_def (α ρ_t γ_th ζ x : ℝ) :
    denom1 α ρ_t γ_th ζ x =
      ρ_t * (α * x * ρ_t + 1) * ((γ_th - sinr21 α ρ_t x) * ζ + ρ_t⁻¹) := by rfl

/-- Linear representation of `denom1` in $x$:
$\mathrm{denom}_1 = x \rho_t (\alpha - Z_1 \zeta) + (\gamma_{\mathrm{th}} \zeta \rho_t + 1)$. -/
theorem denom1_eq_linear {α ρ_t γ_th ζ x : ℝ} (hρ : ρ_t ≠ 0)
    (hden : α * x * ρ_t + 1 ≠ 0) :
    denom1 α ρ_t γ_th ζ x =
      x * ρ_t * (α - Z1 α γ_th ρ_t * ζ) + (γ_th * ζ * ρ_t + 1) := by
  rw [denom1_def, sinr21_def, Z1_def]
  have hax : α * x + ρ_t⁻¹ = (α * x * ρ_t + 1) / ρ_t := by field_simp
  rw [hax, div_div_eq_mul_div]
  calc ρ_t * (α * x * ρ_t + 1) *
        ((γ_th - (1 - α) * x * ρ_t / (α * x * ρ_t + 1)) * ζ + ρ_t⁻¹)
      = ρ_t * (α * x * ρ_t + 1) * γ_th * ζ -
          ρ_t * ((α * x * ρ_t + 1) * ((1 - α) * x * ρ_t / (α * x * ρ_t + 1))) * ζ +
          (α * x * ρ_t + 1) * (ρ_t * ρ_t⁻¹) := by ring
    _ = ρ_t * (α * x * ρ_t + 1) * γ_th * ζ -
          ρ_t * ((1 - α) * x * ρ_t) * ζ + (α * x * ρ_t + 1) * 1 := by
          rw [mul_div_cancel₀ _ hden, mul_inv_cancel₀ hρ]
    _ = x * ρ_t * (α - ((1 - α) - α * γ_th) * ρ_t * ζ) + (γ_th * ζ * ρ_t + 1) := by ring

/-- Positivity of $K_1$ for $\alpha \le 1$, $\rho_t \ge 0$, and $y \ge 0$. -/
theorem K1_pos {α ρ_t y : ℝ} (hα : α ≤ 1) (hρ : 0 ≤ ρ_t) (hy : 0 ≤ y) :
    0 < K1 α ρ_t y := by
  rw [K1_def]
  have hnonneg : 0 ≤ (1 - α) * y * ρ_t := mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) hy) hρ
  linarith

/-- Exact rational-quadratic identity for
$\frac{1 + \gamma_{11[P]}^i(x)}{1 + \gamma_{12}(y)} - \Pi_1$. -/
theorem ratio11Imperfect_sub_eq {α ρ_t γ_th ζ Pi₁ x y : ℝ} (hρ : 0 < ρ_t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hd : denom1 α ρ_t γ_th ζ x ≠ 0) :
    (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) - Pi₁ =
      (quadA1 α ρ_t y * x ^ 2 + quadB1 α ρ_t γ_th ζ Pi₁ y * x +
        quadC1 α ρ_t γ_th ζ Pi₁ y) / (denom1 α ρ_t γ_th ζ x * (y * ρ_t + 1)) := by
  have hax : α * x * ρ_t + 1 ≠ 0 := by positivity
  have hK1 : K1 α ρ_t y ≠ 0 := (K1_pos hα₁ hρ.le hy).ne'
  have h12den : (1 - α) * y + ρ_t⁻¹ = K1 α ρ_t y / ρ_t := by
    rw [K1_def]
    field_simp
  have h11den : (γ_th - sinr21 α ρ_t x) * ζ + ρ_t⁻¹ ≠ 0 := by
    rw [denom1_def] at hd
    exact right_ne_zero_of_mul hd
  have h11 : sinr11Imperfect α ρ_t γ_th ζ x =
      (α * x * ρ_t * (α * x * ρ_t + 1)) / denom1 α ρ_t γ_th ζ x := by
    rw [sinr11Imperfect_def, denom1_def]
    field_simp
  have h12 : 1 + sinr12 α ρ_t y = (y * ρ_t + 1) / K1 α ρ_t y := by
    rw [sinr12_def, h12den, K1_def]
    field_simp
    ring
  have hyρ : y * ρ_t + 1 ≠ 0 := by positivity
  rw [h11, h12]
  field_simp
  rw [denom1_eq_linear hρ.ne' hax, Z1_def, quadA1_def, quadB1_def, quadC1_def, K1_def]
  ring

/-- Positivity of `denom1` whenever $\gamma_{21}(x) < \gamma_{\mathrm{th}}$ for $\rho_t > 0$,
$\alpha \ge 0$, $\zeta \ge 0$, and $x \ge 0$. -/
theorem denom1_pos_of_sinr21_lt {α ρ_t γ_th ζ x : ℝ} (hρ : 0 < ρ_t) (hα : 0 ≤ α)
    (hζ : 0 ≤ ζ) (hx : 0 ≤ x) (hγ : sinr21 α ρ_t x < γ_th) :
    0 < denom1 α ρ_t γ_th ζ x := by
  rw [denom1_def]
  have h1 : 0 < ρ_t * (α * x * ρ_t + 1) := mul_pos hρ (by positivity)
  have h2 : 0 < (γ_th - sinr21 α ρ_t x) * ζ + ρ_t⁻¹ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ.le) hζ) (inv_pos.mpr hρ)
  exact mul_pos h1 h2

/-- Positivity of `denom1` whenever $Z_1 \zeta \le \alpha$ for $\rho_t > 0$,
$\gamma_{\mathrm{th}} > 0$, $\zeta \ge 0$, and $x \ge 0$. -/
theorem denom1_pos_of_mul_le {α ρ_t γ_th ζ x : ℝ} (hρ : 0 < ρ_t) (hγ : 0 < γ_th)
    (hζ : 0 ≤ ζ) (hx : 0 ≤ x) (hZ : Z1 α γ_th ρ_t * ζ ≤ α) :
    0 < denom1 α ρ_t γ_th ζ x := by
  have hα : 0 ≤ α := by
    by_contra! hlt
    have h1 : 0 < 1 - α - α * γ_th := by nlinarith
    have hZpos : 0 < Z1 α γ_th ρ_t := by
      rw [Z1_def]
      exact mul_pos h1 hρ
    linarith [mul_nonneg hZpos.le hζ]
  have hax : α * x * ρ_t + 1 ≠ 0 := by positivity
  rw [denom1_eq_linear hρ.ne' hax]
  have hterm1 : 0 ≤ x * ρ_t * (α - Z1 α γ_th ρ_t * ζ) :=
    mul_nonneg (mul_nonneg hx hρ.le) (sub_nonneg.mpr hZ)
  have hterm2 : 0 ≤ γ_th * ζ * ρ_t := mul_nonneg (mul_nonneg hγ.le hζ) hρ.le
  linarith

/-- Positivity of leading coefficient $A_1$ for $\alpha \in (0, 1]$, $\rho_t > 0$, and $y \ge 0$. -/
theorem quadA1_pos {α ρ_t y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hy : 0 ≤ y) :
    0 < quadA1 α ρ_t y := by
  rw [quadA1_def]
  exact mul_pos (mul_pos (sq_pos_of_pos hα₀) (sq_pos_of_pos hρ)) (K1_pos hα₁ hρ.le hy)

/-- Negativity of constant coefficient $C_1$ for $\alpha \in (0, 1]$, $\rho_t > 0$,
$\gamma_{\mathrm{th}} \ge 0$, $\zeta \ge 0$, $\Pi_1 \ge 1$, and $y > 0$. -/
theorem quadC1_neg {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    quadC1 α ρ_t γ_th ζ Pi₁ y < 0 := by
  rw [quadC1_def]
  have hK : 0 < K1 α ρ_t y := K1_pos hα₁ hρ.le hy.le
  have h1 : (-(Pi₁ - 1) * γ_th * ζ * ρ_t - (Pi₁ - 1)) * K1 α ρ_t y ≤ 0 := by
    have hm : 0 ≤ (Pi₁ - 1) * γ_th * ζ * ρ_t :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hPi) hγ) hζ) hρ.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le
  have h2 : 0 ≤ Pi₁ * y * α * γ_th * ζ * ρ_t ^ 2 := by positivity
  have h3 : 0 < Pi₁ * y * α * ρ_t := by positivity
  linarith

/-- Positivity of discriminant $B_1^2 - 4 A_1 C_1$ for strong user $U_1$. -/
theorem quad1_disc_pos {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    0 < quadB1 α ρ_t γ_th ζ Pi₁ y ^ 2 - 4 * quadA1 α ρ_t y * quadC1 α ρ_t γ_th ζ Pi₁ y := by
  exact quad_disc_pos (quadA1_pos hα₀ hα₁ hρ hy.le) (quadC1_neg hα₀ hα₁ hρ hγ hζ hPi hy)

/-- Negativity of root $V_1$ for strong user $U_1$. -/
theorem quadV1_neg {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    quadV1 α ρ_t γ_th ζ Pi₁ y < 0 := by
  exact quad_negRoot_neg (quadA1_pos hα₀ hα₁ hρ hy.le) (quadC1_neg hα₀ hα₁ hρ hγ hζ hPi hy)

/-- Positivity of root $W_1$ for strong user $U_1$. -/
theorem quadW1_pos {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    0 < quadW1 α ρ_t γ_th ζ Pi₁ y := by
  exact quad_posRoot_pos (quadA1_pos hα₀ hα₁ hρ hy.le) (quadC1_neg hα₀ hα₁ hρ hγ hζ hPi hy)

/-- Root-interval characterization $A_1 x^2 + B_1 x + C_1 < 0 \iff V_1 < x \land x < W_1$. -/
theorem quad1_lt_zero_iff {α ρ_t γ_th ζ Pi₁ x y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    quadA1 α ρ_t y * x ^ 2 + quadB1 α ρ_t γ_th ζ Pi₁ y * x + quadC1 α ρ_t γ_th ζ Pi₁ y < 0 ↔
      quadV1 α ρ_t γ_th ζ Pi₁ y < x ∧ x < quadW1 α ρ_t γ_th ζ Pi₁ y := by
  exact quad_lt_zero_iff (quadA1_pos hα₀ hα₁ hρ hy.le) (quadC1_neg hα₀ hα₁ hρ hγ hζ hPi hy)

/-- Root equation $A_1 W_1^2 + B_1 W_1 + C_1 = 0$ at $x = W_1$. -/
theorem quad1_eq_zero_at_quadW1 {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    quadA1 α ρ_t y * quadW1 α ρ_t γ_th ζ Pi₁ y ^ 2 +
        quadB1 α ρ_t γ_th ζ Pi₁ y * quadW1 α ρ_t γ_th ζ Pi₁ y +
        quadC1 α ρ_t γ_th ζ Pi₁ y = 0 := by
  exact quad_eval_posRoot (quadA1_pos hα₀ hα₁ hρ hy.le) (quadC1_neg hα₀ hα₁ hρ hγ hζ hPi hy)

/-- Positivity of `denom1` at the positive root $W_1(y)$. -/
theorem denom1_pos_at_quadW1 {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    0 < denom1 α ρ_t γ_th ζ (quadW1 α ρ_t γ_th ζ Pi₁ y) := by
  set x := quadW1 α ρ_t γ_th ζ Pi₁ y
  have hx : 0 < x := quadW1_pos hα₀ hα₁ hρ hγ hζ hPi hy
  have hax : α * x * ρ_t + 1 ≠ 0 := by positivity
  have hid : quadA1 α ρ_t y * x ^ 2 + quadB1 α ρ_t γ_th ζ Pi₁ y * x +
      quadC1 α ρ_t γ_th ζ Pi₁ y =
      K1 α ρ_t y * α * x * ρ_t * (α * x * ρ_t + 1) -
        ((Pi₁ - 1) * K1 α ρ_t y + Pi₁ * y * α * ρ_t) * denom1 α ρ_t γ_th ζ x := by
    rw [denom1_eq_linear hρ.ne' hax, Z1_def, quadA1_def, quadB1_def, quadC1_def, K1_def]
    ring
  have hzero := quad1_eq_zero_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy
  have hmul : ((Pi₁ - 1) * K1 α ρ_t y + Pi₁ * y * α * ρ_t) * denom1 α ρ_t γ_th ζ x =
      K1 α ρ_t y * α * x * ρ_t * (α * x * ρ_t + 1) := by linarith
  have hK : 0 < K1 α ρ_t y := K1_pos hα₁ hρ.le hy.le
  have hrhs : 0 < K1 α ρ_t y * α * x * ρ_t * (α * x * ρ_t + 1) := by positivity
  have hcoeff : 0 < (Pi₁ - 1) * K1 α ρ_t y + Pi₁ * y * α * ρ_t :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hPi) hK.le) (by positivity)
  exact pos_of_mul_pos_right (hmul ▸ hrhs) hcoeff.le

/-- Exact SINR ratio equality at the positive quadratic root $W_1(y)$. -/
theorem ratio11Imperfect_eq_at_quadW1 {α ρ_t γ_th ζ Pi₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hy : 0 < y) :
    (1 + sinr11Imperfect α ρ_t γ_th ζ (quadW1 α ρ_t γ_th ζ Pi₁ y)) /
      (1 + sinr12 α ρ_t y) = Pi₁ := by
  set x := quadW1 α ρ_t γ_th ζ Pi₁ y
  have hx : 0 < x := quadW1_pos hα₀ hα₁ hρ hγ hζ hPi hy
  have hd : 0 < denom1 α ρ_t γ_th ζ x := denom1_pos_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy
  rw [← sub_eq_zero, ratio11Imperfect_sub_eq hρ hx.le hy.le hα₀.le hα₁ hd.ne',
    quad1_eq_zero_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy, zero_div]

/-- Equivalence between imperfect-SIC secrecy outage at $U_1$ and $x < W_1$ assuming positivity
of `denom1`. -/
theorem ratio11Imperfect_lt_iff_of_denom1_pos {α ρ_t γ_th ζ Pi₁ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < denom1 α ρ_t γ_th ζ x) :
    (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ ↔
      x < quadW1 α ρ_t γ_th ζ Pi₁ y := by
  rw [← sub_lt_zero, ratio11Imperfect_sub_eq hρ hx hy.le hα₀.le hα₁ hd.ne']
  have hden : 0 < denom1 α ρ_t γ_th ζ x * (y * ρ_t + 1) := mul_pos hd (by positivity)
  rw [div_lt_iff₀ hden, zero_mul, quad1_lt_zero_iff hα₀ hα₁ hρ hγ hζ hPi hy]
  have hv : quadV1 α ρ_t γ_th ζ Pi₁ y < x :=
    (quadV1_neg hα₀ hα₁ hρ hγ hζ hPi hy).trans_le hx
  exact and_iff_right hv

private lemma quad_le_zero_iff {a b c x : ℝ} (ha : 0 < a) (hc : c < 0) :
    let v := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    let w := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    a * x ^ 2 + b * x + c ≤ 0 ↔ v ≤ x ∧ x ≤ w := by
  intro v w
  have hvw : v < w := (quad_negRoot_neg ha hc).trans (quad_posRoot_pos ha hc)
  rw [quad_eq_mul_roots ha.ne' (quad_disc_pos ha hc).le, mul_assoc]
  constructor
  · intro h
    rcases mul_nonpos_iff.mp h with ⟨_, hprod⟩ | ⟨ha', _⟩
    · rcases mul_nonpos_iff.mp hprod with ⟨hvx, hxw⟩ | ⟨hxv, hwx⟩
      · exact ⟨sub_nonneg.mp hvx, sub_nonpos.mp hxw⟩
      · exact absurd (((sub_nonpos.mp hxv).trans_lt hvw).trans_le (sub_nonneg.mp hwx))
          (lt_irrefl x)
    · exact absurd ha' ha.not_ge
  · rintro ⟨hvx, hxw⟩
    exact mul_nonpos_of_nonneg_of_nonpos ha.le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hvx) (sub_nonpos.mpr hxw))

/-- Upper bound $x \le W_1(y)$ from a non-strict ratio inequality when $\mathrm{denom}_1(x) > 0$. -/
theorem quadW1_le_of_ratio_le {α ρ_t γ_th ζ Pi₁ x y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hx : 0 ≤ x) (hy : 0 < y)
    (hd : 0 < denom1 α ρ_t γ_th ζ x)
    (hle : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) ≤ Pi₁) :
    x ≤ quadW1 α ρ_t γ_th ζ Pi₁ y := by
  have hsub : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) - Pi₁ ≤ 0 :=
    sub_nonpos.mpr hle
  rw [ratio11Imperfect_sub_eq hρ hx hy.le hα₀.le hα₁ hd.ne'] at hsub
  have hden : 0 < denom1 α ρ_t γ_th ζ x * (y * ρ_t + 1) := mul_pos hd (by positivity)
  rw [div_le_iff₀ hden, zero_mul] at hsub
  exact ((quad_le_zero_iff (quadA1_pos hα₀ hα₁ hρ hy.le)
    (quadC1_neg hα₀ hα₁ hρ hγ hζ hPi hy)).1 hsub).2

/-- Equivalence between imperfect-SIC secrecy outage at $U_1$ and $x < W_1$ when
$Z_1 \zeta \le \alpha$. -/
theorem ratio11Imperfect_lt_iff_lt_quadW1 {α ρ_t γ_th ζ Pi₁ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hZ : Z1 α γ_th ρ_t * ζ ≤ α) (hx : 0 ≤ x) (hy : 0 < y) :
    (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ ↔
      x < quadW1 α ρ_t γ_th ζ Pi₁ y :=
  ratio11Imperfect_lt_iff_of_denom1_pos hα₀ hα₁.le hρ hγ.le hζ hPi hx hy
    (denom1_pos_of_mul_le hρ hγ hζ hx hZ)

/-- Unconditional equivalence on the imperfect-SIC event $\gamma_{21}(x) < \gamma_{\mathrm{th}}$
for all $\zeta \ge 0$. -/
theorem sinr21_lt_and_ratio11Imperfect_lt_iff {α ρ_t γ_th ζ Pi₁ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hx : 0 ≤ x) (hy : 0 < y) :
    sinr21 α ρ_t x < γ_th ∧
        (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ ↔
      sinr21 α ρ_t x < γ_th ∧ x < quadW1 α ρ_t γ_th ζ Pi₁ y :=
  and_congr_right fun h21 ↦
    ratio11Imperfect_lt_iff_of_denom1_pos hα₀ hα₁.le hρ hγ.le hζ hPi hx hy
      (denom1_pos_of_sinr21_lt hρ hα₀.le hζ hx h21)

/-- Unclipped denominator pole $x_{\mathrm{pole},1} =
\frac{\gamma_{\mathrm{th}} \zeta \rho_t + 1}{\rho_t (Z_1 \zeta - \alpha)}$ of $\gamma_{11[P]}^i$
when $Z_1 \zeta > \alpha$. -/
noncomputable def imperfectPole1 (α ρ_t γ_th ζ : ℝ) : ℝ :=
  (γ_th * ζ * ρ_t + 1) / (ρ_t * (Z1 α γ_th ρ_t * ζ - α))

theorem imperfectPole1_def (α ρ_t γ_th ζ : ℝ) :
    imperfectPole1 α ρ_t γ_th ζ =
      (γ_th * ζ * ρ_t + 1) / (ρ_t * (Z1 α γ_th ρ_t * ζ - α)) := by rfl

/-- Positivity of `imperfectPole1` when $Z_1 \zeta > \alpha$. -/
theorem imperfectPole1_pos {α ρ_t γ_th ζ : ℝ} (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th)
    (hζ : 0 ≤ ζ) (hZ : α < Z1 α γ_th ρ_t * ζ) :
    0 < imperfectPole1 α ρ_t γ_th ζ := by
  rw [imperfectPole1_def]
  have hnum : 0 < γ_th * ζ * ρ_t + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hγ hζ) hρ.le) zero_lt_one
  exact div_pos hnum (mul_pos hρ (sub_pos.mpr hZ))

/-- When $Z_1 \zeta > \alpha$, the positive quadratic root $W_1(y)$ lies strictly below
`imperfectPole1`. -/
theorem quadW1_lt_imperfectPole1 {α ρ_t γ_th ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (hZ : α < Z1 α γ_th ρ_t * ζ) :
    quadW1 α ρ_t γ_th ζ Pi₁ y < imperfectPole1 α ρ_t γ_th ζ := by
  set x := quadW1 α ρ_t γ_th ζ Pi₁ y
  have hx : 0 < x := quadW1_pos hα₀ hα₁ hρ hγ hζ hPi hy
  have hd : 0 < denom1 α ρ_t γ_th ζ x := denom1_pos_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy
  have hax : α * x * ρ_t + 1 ≠ 0 := by positivity
  rw [denom1_eq_linear hρ.ne' hax] at hd
  rw [imperfectPole1_def, lt_div_iff₀ (mul_pos hρ (sub_pos.mpr hZ))]
  linarith

/-- Two-interval decomposition of the unclipped strong-user ratio event when $Z_1 \zeta > \alpha$
and $x \ne x_{\mathrm{pole},1}$. -/
theorem ratio11Imperfect_lt_iff_of_mul_gt {α ρ_t γ_th ζ Pi₁ x y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hPi : 1 ≤ Pi₁) (hZ : α < Z1 α γ_th ρ_t * ζ) (hx : 0 ≤ x) (hy : 0 < y)
    (hne : x ≠ imperfectPole1 α ρ_t γ_th ζ) :
    (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ ↔
      x < quadW1 α ρ_t γ_th ζ Pi₁ y ∨ imperfectPole1 α ρ_t γ_th ζ < x := by
  have hax : α * x * ρ_t + 1 ≠ 0 := by positivity
  have hd_lin := denom1_eq_linear (α := α) (ρ_t := ρ_t) (γ_th := γ_th) (ζ := ζ) (x := x)
    hρ.ne' hax
  have hpole_pos : 0 < ρ_t * (Z1 α γ_th ρ_t * ζ - α) := mul_pos hρ (sub_pos.mpr hZ)
  have hw_lt : quadW1 α ρ_t γ_th ζ Pi₁ y < imperfectPole1 α ρ_t γ_th ζ :=
    quadW1_lt_imperfectPole1 hα₀ hα₁ hρ hγ hζ hPi hy hZ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : 0 < denom1 α ρ_t γ_th ζ x := by
      rw [imperfectPole1_def, lt_div_iff₀ hpole_pos] at hlt
      linarith
    rw [ratio11Imperfect_lt_iff_of_denom1_pos hα₀ hα₁ hρ hγ hζ hPi hx hy hd]
    exact (or_iff_left hlt.not_gt).symm
  · have hd : denom1 α ρ_t γ_th ζ x < 0 := by
      rw [imperfectPole1_def, div_lt_iff₀ hpole_pos] at hgt
      linarith
    have hq_pos : 0 < quadA1 α ρ_t y * x ^ 2 + quadB1 α ρ_t γ_th ζ Pi₁ y * x +
        quadC1 α ρ_t γ_th ζ Pi₁ y :=
      quad_gt_zero_of_gt_posRoot (quadA1_pos hα₀ hα₁ hρ hy.le)
        (quadC1_neg hα₀ hα₁ hρ hγ hζ hPi hy) (hw_lt.trans hgt)
    have hden_neg : denom1 α ρ_t γ_th ζ x * (y * ρ_t + 1) < 0 :=
      mul_neg_of_neg_of_pos hd (by positivity)
    have hlhs : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) < Pi₁ := by
      rw [← sub_lt_zero, ratio11Imperfect_sub_eq hρ hx hy.le hα₀.le hα₁ hd.ne]
      exact div_neg_of_pos_of_neg hq_pos hden_neg
    exact iff_of_true hlhs (Or.inr hgt)

end StrongUserQuadratic

end Papers.arxiv_2308_08804

end
