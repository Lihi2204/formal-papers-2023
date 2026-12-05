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

public import Papers.arxiv_2308_08804.AsymptoticThresholds

/-!
# Monotonicity and Measurability of Untrusted NOMA Secrecy Outage Thresholds

Formalizes monotonicity of the exact, perfect-SIC, proposed-model, and asymptotic secrecy outage
thresholds $W_n(y), W_n^p(y), \max(W_n(y), W_n^p(y)), \widehat{W}_n$ in counterpart channel power
gain $y$, target secrecy factor $\Pi_n$, SIC sensitivity $\zeta$, and SIC threshold SINR
$\gamma_{\mathrm{th}}$, together with Borel measurability in $y$, underlying Remarks
`\label{remark2}`, `\label{remark1}`, and Section `\label{section7}` of `arXiv:2308.08804v1`.

## Main declarations

* `Papers.«arxiv-2308.08804».quadW1_mono_y`, `Papers.«arxiv-2308.08804».quadW2_mono_y`,
  `Papers.«arxiv-2308.08804».perfectW1_mono_y`, `Papers.«arxiv-2308.08804».perfectW2_mono_y`,
  `Papers.«arxiv-2308.08804».max_quadW1_perfectW1_mono_y`,
  `Papers.«arxiv-2308.08804».max_quadW2_perfectW2_mono_y`: monotonicity in counterpart gain $y$.
* `Papers.«arxiv-2308.08804».quadW1_mono_Pi`, `Papers.«arxiv-2308.08804».quadW2_mono_Pi`,
  `Papers.«arxiv-2308.08804».perfectW1_mono_Pi`, `Papers.«arxiv-2308.08804».perfectW2_mono_Pi`,
  `Papers.«arxiv-2308.08804».max_quadW1_perfectW1_mono_Pi`,
  `Papers.«arxiv-2308.08804».max_quadW2_perfectW2_mono_Pi`,
  `Papers.«arxiv-2308.08804».quadW1Asy_mono_Pi`,
  `Papers.«arxiv-2308.08804».quadW2Asy_mono_Pi`: monotonicity in target secrecy factor $\Pi_n$.
* `Papers.«arxiv-2308.08804».quadW1_mono_zeta`, `Papers.«arxiv-2308.08804».quadW2_mono_zeta`,
  `Papers.«arxiv-2308.08804».max_quadW1_perfectW1_mono_zeta`,
  `Papers.«arxiv-2308.08804».max_quadW2_perfectW2_mono_zeta`,
  `Papers.«arxiv-2308.08804».quadW1_mono_gammaTh`,
  `Papers.«arxiv-2308.08804».quadW2_mono_gammaTh`,
  `Papers.«arxiv-2308.08804».max_quadW1_perfectW1_mono_gammaTh`,
  `Papers.«arxiv-2308.08804».max_quadW2_perfectW2_mono_gammaTh`: monotonicity in $\zeta$ and
  $\gamma_{\mathrm{th}}$.
* `Papers.«arxiv-2308.08804».measurable_quadW1`, `Papers.«arxiv-2308.08804».measurable_quadW2`,
  `Papers.«arxiv-2308.08804».measurable_perfectW1`,
  `Papers.«arxiv-2308.08804».measurable_perfectW2`,
  `Papers.«arxiv-2308.08804».measurable_max_quadW1_perfectW1`,
  `Papers.«arxiv-2308.08804».measurable_max_quadW2_perfectW2`: Borel measurability in $y$.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Sections `\label{section5}` and `\label{section7}`):

* Remarks `\label{remark2}`, `\label{remark1}` and comparative statics in `\label{section7}`:
  threshold monotonicity and Borel measurability for Dominated Convergence and Fubini
  evaluations.

-/

public section

namespace Papers.arxiv_2308_08804

section MonotonicityAndMeasurability

private lemma quad_eq_mul_roots_mono {a b c x : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ b ^ 2 - 4 * a * c) :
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

private lemma quad_le_posRoot_of_le_zero {a b c x : ℝ} (ha : 0 < a) (hc : c < 0)
    (hx : 0 ≤ x) (hle : a * x ^ 2 + b * x + c ≤ 0) :
    x ≤ (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hdisc : 0 < b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  have hv_neg : (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) < 0 := by
    have hlt : |b| < Real.sqrt (b ^ 2 - 4 * a * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
    exact div_neg_of_neg_of_pos (by linarith [neg_le_abs b]) (by positivity)
  have hvx : 0 < x - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) :=
    sub_pos.mpr (hv_neg.trans_le hx)
  rw [quad_eq_mul_roots_mono ha.ne' hdisc.le] at hle
  have hnonpos : x - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (mul_pos ha hvx)
  exact sub_nonpos.mp hnonpos

private lemma one_add_sinr11Imperfect_pos_of_denom1_pos {α ρ_t γ_th ζ x : ℝ}
    (hα : 0 ≤ α) (hρ : 0 < ρ_t) (hx : 0 ≤ x) (hd : 0 < denom1 α ρ_t γ_th ζ x) :
    0 < 1 + sinr11Imperfect α ρ_t γ_th ζ x := by
  have h11den : (γ_th - sinr21 α ρ_t x) * ζ + ρ_t⁻¹ ≠ 0 := by
    rw [denom1_def] at hd
    exact right_ne_zero_of_mul hd.ne'
  have h11 : sinr11Imperfect α ρ_t γ_th ζ x =
      (α * x * ρ_t * (α * x * ρ_t + 1)) / denom1 α ρ_t γ_th ζ x := by
    rw [sinr11Imperfect_def, denom1_def]
    field_simp
  rw [h11, one_add_div hd.ne']
  exact div_pos (by positivity) hd

/-- Monotonicity of $W_1$ in the counterpart channel power gain $y > 0$. -/
theorem quadW1_mono_y {α ρ_t γ_th ζ Pi₁ y₁ y₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    quadW1 α ρ_t γ_th ζ Pi₁ y₁ ≤ quadW1 α ρ_t γ_th ζ Pi₁ y₂ := by
  set x := quadW1 α ρ_t γ_th ζ Pi₁ y₁
  have hx : 0 < x := quadW1_pos hα₀ hα₁ hρ hγ hζ hPi hy₁
  have hd : 0 < denom1 α ρ_t γ_th ζ x := denom1_pos_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy₁
  have hnum : 0 < 1 + sinr11Imperfect α ρ_t γ_th ζ x :=
    one_add_sinr11Imperfect_pos_of_denom1_pos hα₀.le hρ hx.le hd
  have h12 : sinr12 α ρ_t y₁ ≤ sinr12 α ρ_t y₂ := by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · exact (sinr12_strictMono hα₀ hα₁ hρ hy₁.le hlt).le
  have hden₁ : 0 < 1 + sinr12 α ρ_t y₁ := by
    linarith [sinr12_nonneg hα₀.le hα₁ hρ.le hy₁.le]
  have hle : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y₂) ≤ Pi₁ := by
    calc (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y₂)
        ≤ (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y₁) :=
          div_le_div_of_nonneg_left hnum.le hden₁ (by linarith)
      _ = Pi₁ := ratio11Imperfect_eq_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi hy₁
  exact quadW1_le_of_ratio_le hα₀ hα₁ hρ hγ hζ hPi hx.le (hy₁.trans_le hy) hd hle

/-- Monotonicity of $W_2$ in the counterpart channel power gain $y > 0$. -/
theorem quadW2_mono_y {α ρ_t γ_th ζ Pi₂ y₁ y₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    quadW2 α ρ_t γ_th ζ Pi₂ y₁ ≤ quadW2 α ρ_t γ_th ζ Pi₂ y₂ := by
  rw [quadW2_eq_quadW1, quadW2_eq_quadW1]
  exact quadW1_mono_y (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi hy₁ hy

/-- Monotonicity of $W_1$ in the target secrecy factor $\Pi_1 \ge 1$. -/
theorem quadW1_mono_Pi {α ρ_t γ_th ζ Pi₁ Pi₁' y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi₁ : 1 ≤ Pi₁) (hPi : Pi₁ ≤ Pi₁')
    (hy : 0 < y) :
    quadW1 α ρ_t γ_th ζ Pi₁ y ≤ quadW1 α ρ_t γ_th ζ Pi₁' y := by
  set x := quadW1 α ρ_t γ_th ζ Pi₁ y
  have hx : 0 < x := quadW1_pos hα₀ hα₁ hρ hγ hζ hPi₁ hy
  have hd : 0 < denom1 α ρ_t γ_th ζ x := denom1_pos_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi₁ hy
  have hle : (1 + sinr11Imperfect α ρ_t γ_th ζ x) / (1 + sinr12 α ρ_t y) ≤ Pi₁' :=
    (ratio11Imperfect_eq_at_quadW1 hα₀ hα₁ hρ hγ hζ hPi₁ hy).le.trans hPi
  exact quadW1_le_of_ratio_le hα₀ hα₁ hρ hγ hζ (hPi₁.trans hPi) hx.le hy hd hle

/-- Monotonicity of $W_2$ in the target secrecy factor $\Pi_2 \ge 1$. -/
theorem quadW2_mono_Pi {α ρ_t γ_th ζ Pi₂ Pi₂' y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi₂ : 1 ≤ Pi₂) (hPi : Pi₂ ≤ Pi₂')
    (hy : 0 < y) :
    quadW2 α ρ_t γ_th ζ Pi₂ y ≤ quadW2 α ρ_t γ_th ζ Pi₂' y := by
  rw [quadW2_eq_quadW1, quadW2_eq_quadW1]
  exact quadW1_mono_Pi (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hζ hPi₂ hPi hy

/-- Monotonicity of $W_1$ in the SIC sensitivity parameter $\zeta \ge 0$ when
$\gamma_{21}(W_1(\zeta_1)) \le \gamma_{\mathrm{th}}$. -/
theorem quadW1_mono_zeta {α ρ_t γ_th ζ₁ ζ₂ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂)
    (h21 : sinr21 α ρ_t (quadW1 α ρ_t γ_th ζ₁ Pi₁ y) ≤ γ_th) :
    quadW1 α ρ_t γ_th ζ₁ Pi₁ y ≤ quadW1 α ρ_t γ_th ζ₂ Pi₁ y := by
  set x := quadW1 α ρ_t γ_th ζ₁ Pi₁ y
  have hx : 0 < x := quadW1_pos hα₀ hα₁ hρ hγ hζ₁ hPi hy
  have hd₁ : 0 < denom1 α ρ_t γ_th ζ₁ x := denom1_pos_at_quadW1 hα₀ hα₁ hρ hγ hζ₁ hPi hy
  have hd₂ : 0 < denom1 α ρ_t γ_th ζ₂ x := by
    have heq : denom1 α ρ_t γ_th ζ₂ x =
        denom1 α ρ_t γ_th ζ₁ x +
          (ζ₂ - ζ₁) * (γ_th - sinr21 α ρ_t x) * ρ_t * (α * x * ρ_t + 1) := by
      rw [denom1_def, denom1_def]
      ring
    have hdiff : 0 ≤ (ζ₂ - ζ₁) * (γ_th - sinr21 α ρ_t x) * ρ_t * (α * x * ρ_t + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hζ) (sub_nonneg.mpr h21)) hρ.le)
        (by positivity)
    linarith
  have h11 : sinr11Imperfect α ρ_t γ_th ζ₂ x ≤ sinr11Imperfect α ρ_t γ_th ζ₁ x := by
    rw [sinr11Imperfect_def, sinr11Imperfect_def]
    have hden₁ : 0 < (γ_th - sinr21 α ρ_t x) * ζ₁ + ρ_t⁻¹ := by
      rw [denom1_def] at hd₁
      exact pos_of_mul_pos_right hd₁ (mul_pos hρ (by positivity)).le
    have hle_den : (γ_th - sinr21 α ρ_t x) * ζ₁ + ρ_t⁻¹ ≤
        (γ_th - sinr21 α ρ_t x) * ζ₂ + ρ_t⁻¹ := by
      nlinarith [sub_nonneg.mpr h21]
    exact div_le_div_of_nonneg_left (mul_nonneg hα₀.le hx.le) hden₁ hle_den
  have h12 : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁ hρ.le hy.le]
  have hle : (1 + sinr11Imperfect α ρ_t γ_th ζ₂ x) / (1 + sinr12 α ρ_t y) ≤ Pi₁ := by
    calc (1 + sinr11Imperfect α ρ_t γ_th ζ₂ x) / (1 + sinr12 α ρ_t y)
        ≤ (1 + sinr11Imperfect α ρ_t γ_th ζ₁ x) / (1 + sinr12 α ρ_t y) :=
          div_le_div_of_nonneg_right (by linarith) h12.le
      _ = Pi₁ := ratio11Imperfect_eq_at_quadW1 hα₀ hα₁ hρ hγ hζ₁ hPi hy
  exact quadW1_le_of_ratio_le hα₀ hα₁ hρ hγ (hζ₁.trans hζ) hPi hx.le hy hd₂ hle

/-- Monotonicity of $W_2$ in the SIC sensitivity parameter $\zeta \ge 0$ when
$\gamma_{12}(W_2(\zeta_1)) \le \gamma_{\mathrm{th}}$. -/
theorem quadW2_mono_zeta {α ρ_t γ_th ζ₁ ζ₂ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hPi : 1 ≤ Pi₂) (hy : 0 < y)
    (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂)
    (h12 : sinr12 α ρ_t (quadW2 α ρ_t γ_th ζ₁ Pi₂ y) ≤ γ_th) :
    quadW2 α ρ_t γ_th ζ₁ Pi₂ y ≤ quadW2 α ρ_t γ_th ζ₂ Pi₂ y := by
  rw [quadW2_eq_quadW1, quadW2_eq_quadW1]
  rw [sinr12_eq_sinr21, quadW2_eq_quadW1] at h12
  exact quadW1_mono_zeta (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hγ hPi hy hζ₁ hζ h12

/-- Monotonicity of $W_1$ in the SIC threshold SINR $\gamma_{\mathrm{th}} \ge 0$. -/
theorem quadW1_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Pi₁ y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    quadW1 α ρ_t γ₁ ζ Pi₁ y ≤ quadW1 α ρ_t γ₂ ζ Pi₁ y := by
  set x := quadW1 α ρ_t γ₁ ζ Pi₁ y
  have hx : 0 < x := quadW1_pos hα₀ hα₁ hρ hγ₁ hζ hPi hy
  have hd₁ : 0 < denom1 α ρ_t γ₁ ζ x := denom1_pos_at_quadW1 hα₀ hα₁ hρ hγ₁ hζ hPi hy
  have hd₂ : 0 < denom1 α ρ_t γ₂ ζ x := by
    have heq : denom1 α ρ_t γ₂ ζ x =
        denom1 α ρ_t γ₁ ζ x + (γ₂ - γ₁) * ζ * ρ_t * (α * x * ρ_t + 1) := by
      rw [denom1_def, denom1_def]
      ring
    have hdiff : 0 ≤ (γ₂ - γ₁) * ζ * ρ_t * (α * x * ρ_t + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hζ) hρ.le) (by positivity)
    linarith
  have h11 : sinr11Imperfect α ρ_t γ₂ ζ x ≤ sinr11Imperfect α ρ_t γ₁ ζ x := by
    rw [sinr11Imperfect_def, sinr11Imperfect_def]
    have hden₁ : 0 < (γ₁ - sinr21 α ρ_t x) * ζ + ρ_t⁻¹ := by
      rw [denom1_def] at hd₁
      exact pos_of_mul_pos_right hd₁ (mul_pos hρ (by positivity)).le
    have hle_den : (γ₁ - sinr21 α ρ_t x) * ζ + ρ_t⁻¹ ≤
        (γ₂ - sinr21 α ρ_t x) * ζ + ρ_t⁻¹ := by
      nlinarith
    exact div_le_div_of_nonneg_left (mul_nonneg hα₀.le hx.le) hden₁ hle_den
  have h12 : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁ hρ.le hy.le]
  have hle : (1 + sinr11Imperfect α ρ_t γ₂ ζ x) / (1 + sinr12 α ρ_t y) ≤ Pi₁ := by
    calc (1 + sinr11Imperfect α ρ_t γ₂ ζ x) / (1 + sinr12 α ρ_t y)
        ≤ (1 + sinr11Imperfect α ρ_t γ₁ ζ x) / (1 + sinr12 α ρ_t y) :=
          div_le_div_of_nonneg_right (by linarith) h12.le
      _ = Pi₁ := ratio11Imperfect_eq_at_quadW1 hα₀ hα₁ hρ hγ₁ hζ hPi hy
  exact quadW1_le_of_ratio_le hα₀ hα₁ hρ (hγ₁.trans hγ) hζ hPi hx.le hy hd₂ hle

/-- Monotonicity of $W_2$ in the SIC threshold SINR $\gamma_{\mathrm{th}} \ge 0$. -/
theorem quadW2_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    quadW2 α ρ_t γ₁ ζ Pi₂ y ≤ quadW2 α ρ_t γ₂ ζ Pi₂ y := by
  rw [quadW2_eq_quadW1, quadW2_eq_quadW1]
  exact quadW1_mono_gammaTh (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hζ hPi hy hγ₁ hγ

/-- Monotonicity of $\max(W_1(y), W_1^p(y))$ in $\zeta \ge 0$. -/
theorem max_quadW1_perfectW1_mono_zeta {α ρ_t γ_th ζ₁ ζ₂ Pi₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th)
    (hPi : 1 ≤ Pi₁) (hy : 0 < y) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    max (quadW1 α ρ_t γ_th ζ₁ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) ≤
      max (quadW1 α ρ_t γ_th ζ₂ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) := by
  set x := max (quadW1 α ρ_t γ_th ζ₁ Pi₁ y) (perfectW1 α ρ_t Pi₁ y)
  by_contra! hlt
  have hx : 0 ≤ x := (le_max_right _ _).trans' (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le)
  have h12 : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁.le hρ.le hy.le]
  set m₂ := max (quadW1 α ρ_t γ_th ζ₂ Pi₁ y) (perfectW1 α ρ_t Pi₁ y)
  have hm₂_nonneg : 0 ≤ m₂ := (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _)
  have hge₂ : Pi₁ ≤ (1 + sinr11Proposed α ρ_t γ_th ζ₂ x) / (1 + sinr12 α ρ_t y) := by
    by_contra! hlt₂
    exact hlt.not_ge ((ratio11Proposed_lt_iff_lt_max hα₀ hα₁ hρ hγ (hζ₁.trans hζ) hPi hx hy).mp
      hlt₂).le
  have hanti : sinr11Proposed α ρ_t γ_th ζ₂ x ≤ sinr11Proposed α ρ_t γ_th ζ₁ x :=
    sinr11Proposed_antitone_zeta hα₀.le hρ hx hζ₁ hζ
  have hge₁ : Pi₁ ≤ (1 + sinr11Proposed α ρ_t γ_th ζ₁ x) / (1 + sinr12 α ρ_t y) :=
    hge₂.trans (div_le_div_of_nonneg_right (by linarith) h12.le)
  set mid := (m₂ + x) / 2
  have hmid_gt : m₂ < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < x := by dsimp [mid]; linarith
  have hmid_nonneg : 0 ≤ mid := hm₂_nonneg.trans hmid_gt.le
  have hlt₁ : (1 + sinr11Proposed α ρ_t γ_th ζ₁ mid) / (1 + sinr12 α ρ_t y) < Pi₁ :=
    (ratio11Proposed_lt_iff_lt_max hα₀ hα₁ hρ hγ hζ₁ hPi hmid_nonneg hy).mpr hmid_lt
  have hge_mid : Pi₁ ≤ (1 + sinr11Proposed α ρ_t γ_th ζ₂ mid) / (1 + sinr12 α ρ_t y) := by
    by_contra! h
    exact hmid_gt.not_ge
      ((ratio11Proposed_lt_iff_lt_max hα₀ hα₁ hρ hγ (hζ₁.trans hζ) hPi hmid_nonneg hy).mp h).le
  have hanti_mid : sinr11Proposed α ρ_t γ_th ζ₂ mid ≤ sinr11Proposed α ρ_t γ_th ζ₁ mid :=
    sinr11Proposed_antitone_zeta hα₀.le hρ hmid_nonneg hζ₁ hζ
  have hle_mid : (1 + sinr11Proposed α ρ_t γ_th ζ₂ mid) / (1 + sinr12 α ρ_t y) ≤
      (1 + sinr11Proposed α ρ_t γ_th ζ₁ mid) / (1 + sinr12 α ρ_t y) :=
    div_le_div_of_nonneg_right (by linarith) h12.le
  linarith

/-- Monotonicity of $\max(W_2(y), W_2^p(y))$ in $\zeta \ge 0$. -/
theorem max_quadW2_perfectW2_mono_zeta {α ρ_t γ_th ζ₁ ζ₂ Pi₂ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th)
    (hPi : 1 ≤ Pi₂) (hy : 0 < y) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    max (quadW2 α ρ_t γ_th ζ₁ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) ≤
      max (quadW2 α ρ_t γ_th ζ₂ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) := by
  rw [quadW2_eq_quadW1, quadW2_eq_quadW1, perfectW2_eq_perfectW1]
  exact max_quadW1_perfectW1_mono_zeta (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hPi hy hζ₁ hζ

/-- Monotonicity of the perfect-SIC threshold $W_1^p$ in the counterpart channel gain $y \ge 0$. -/
theorem perfectW1_mono_y {α ρ_t Pi₁ y₁ y₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hPi : 0 ≤ Pi₁) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    perfectW1 α ρ_t Pi₁ y₁ ≤ perfectW1 α ρ_t Pi₁ y₂ := by
  rw [perfectW1_def, perfectW1_def]
  have h12 : sinr12 α ρ_t y₁ ≤ sinr12 α ρ_t y₂ := by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · exact (sinr12_strictMono hα₀ hα₁ hρ hy₁ hlt).le
  exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hα₀ hρ).le

/-- Monotonicity of the perfect-SIC threshold $W_2^p$ in the counterpart channel gain $y \ge 0$. -/
theorem perfectW2_mono_y {α ρ_t Pi₂ y₁ y₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hPi : 0 ≤ Pi₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    perfectW2 α ρ_t Pi₂ y₁ ≤ perfectW2 α ρ_t Pi₂ y₂ := by
  rw [perfectW2_eq_perfectW1, perfectW2_eq_perfectW1]
  exact perfectW1_mono_y (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hPi hy₁ hy

/-- Monotonicity of the perfect-SIC threshold $W_1^p$ in the target secrecy factor $\Pi_1$. -/
theorem perfectW1_mono_Pi {α ρ_t Pi₁ Pi₁' y : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hy : 0 ≤ y) (hPi : Pi₁ ≤ Pi₁') :
    perfectW1 α ρ_t Pi₁ y ≤ perfectW1 α ρ_t Pi₁' y := by
  rw [perfectW1_def, perfectW1_def]
  have h12 : 0 < 1 + sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁ hρ.le hy]
  exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hα₀ hρ).le

/-- Monotonicity of the perfect-SIC threshold $W_2^p$ in the target secrecy factor $\Pi_2$. -/
theorem perfectW2_mono_Pi {α ρ_t Pi₂ Pi₂' y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hy : 0 ≤ y) (hPi : Pi₂ ≤ Pi₂') :
    perfectW2 α ρ_t Pi₂ y ≤ perfectW2 α ρ_t Pi₂' y := by
  rw [perfectW2_eq_perfectW1, perfectW2_eq_perfectW1]
  exact perfectW1_mono_Pi (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hy hPi

/-- Monotonicity of $\max(W_1(y), W_1^p(y))$ in counterpart channel gain $y > 0$. -/
theorem max_quadW1_perfectW1_mono_y {α ρ_t γ_th ζ Pi₁ y₁ y₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    max (quadW1 α ρ_t γ_th ζ Pi₁ y₁) (perfectW1 α ρ_t Pi₁ y₁) ≤
      max (quadW1 α ρ_t γ_th ζ Pi₁ y₂) (perfectW1 α ρ_t Pi₁ y₂) :=
  max_le_max (quadW1_mono_y hα₀ hα₁ hρ hγ hζ hPi hy₁ hy)
    (perfectW1_mono_y hα₀ hα₁ hρ (zero_le_one.trans hPi) hy₁.le hy)

/-- Monotonicity of $\max(W_2(y), W_2^p(y))$ in counterpart channel gain $y > 0$. -/
theorem max_quadW2_perfectW2_mono_y {α ρ_t γ_th ζ Pi₂ y₁ y₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    max (quadW2 α ρ_t γ_th ζ Pi₂ y₁) (perfectW2 α ρ_t Pi₂ y₁) ≤
      max (quadW2 α ρ_t γ_th ζ Pi₂ y₂) (perfectW2 α ρ_t Pi₂ y₂) :=
  max_le_max (quadW2_mono_y hα₀ hα₁ hρ hγ hζ hPi hy₁ hy)
    (perfectW2_mono_y hα₀ hα₁ hρ (zero_le_one.trans hPi) hy₁.le hy)

/-- Monotonicity of $\max(W_1(y), W_1^p(y))$ in target secrecy factor $\Pi_1 \ge 1$. -/
theorem max_quadW1_perfectW1_mono_Pi {α ρ_t γ_th ζ Pi₁ Pi₁' y : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi₁ : 1 ≤ Pi₁)
    (hPi : Pi₁ ≤ Pi₁') (hy : 0 < y) :
    max (quadW1 α ρ_t γ_th ζ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) ≤
      max (quadW1 α ρ_t γ_th ζ Pi₁' y) (perfectW1 α ρ_t Pi₁' y) :=
  max_le_max (quadW1_mono_Pi hα₀ hα₁ hρ hγ hζ hPi₁ hPi hy)
    (perfectW1_mono_Pi hα₀ hα₁ hρ hy.le hPi)

/-- Monotonicity of $\max(W_2(y), W_2^p(y))$ in target secrecy factor $\Pi_2 \ge 1$. -/
theorem max_quadW2_perfectW2_mono_Pi {α ρ_t γ_th ζ Pi₂ Pi₂' y : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi₂ : 1 ≤ Pi₂)
    (hPi : Pi₂ ≤ Pi₂') (hy : 0 < y) :
    max (quadW2 α ρ_t γ_th ζ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) ≤
      max (quadW2 α ρ_t γ_th ζ Pi₂' y) (perfectW2 α ρ_t Pi₂' y) :=
  max_le_max (quadW2_mono_Pi hα₀ hα₁ hρ hγ hζ hPi₂ hPi hy)
    (perfectW2_mono_Pi hα₀ hα₁ hρ hy.le hPi)

/-- Monotonicity of $\max(W_1(y), W_1^p(y))$ in SIC threshold SINR $\gamma_{\mathrm{th}} \ge 0$. -/
theorem max_quadW1_perfectW1_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Pi₁ y : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₁) (hy : 0 < y)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    max (quadW1 α ρ_t γ₁ ζ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) ≤
      max (quadW1 α ρ_t γ₂ ζ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) :=
  max_le_max (quadW1_mono_gammaTh hα₀ hα₁ hρ hζ hPi hy hγ₁ hγ) le_rfl

/-- Monotonicity of $\max(W_2(y), W_2^p(y))$ in SIC threshold SINR $\gamma_{\mathrm{th}} \ge 0$. -/
theorem max_quadW2_perfectW2_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Pi₂ y : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hPi : 1 ≤ Pi₂) (hy : 0 < y)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    max (quadW2 α ρ_t γ₁ ζ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) ≤
      max (quadW2 α ρ_t γ₂ ζ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) :=
  max_le_max (quadW2_mono_gammaTh hα₀ hα₁ hρ hζ hPi hy hγ₁ hγ) le_rfl

/-- Monotonicity of the high-SNR asymptotic threshold $\widehat{W}_1$ in $\Pi_1 \ge 1$. -/
theorem quadW1Asy_mono_Pi {α ρ_t γ_th ζ Pi₁ Pi₁' : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi₁ : 1 ≤ Pi₁) (hPi : Pi₁ ≤ Pi₁') :
    quadW1Asy α ρ_t γ_th ζ Pi₁ ≤ quadW1Asy α ρ_t γ_th ζ Pi₁' := by
  set x := quadW1Asy α ρ_t γ_th ζ Pi₁
  have hx : 0 < x := quadW1Asy_pos hα₀ hα₁ hρ hγ hζ hPi₁
  have hax : α * x * ρ_t + 1 ≠ 0 := by positivity
  have hid : ∀ P : ℝ,
      quadA1Asy α ρ_t * x ^ 2 + quadB1Asy α ρ_t γ_th ζ P * x + quadC1Asy α ρ_t γ_th ζ P =
        ρ_t * ((1 - α) * α * ρ_t * x * (α * x * ρ_t + 1) -
          (P - 1 + α) * denom1 α ρ_t γ_th ζ x) := by
    intro P
    rw [denom1_eq_linear hρ.ne' hax, Z1_def, quadA1Asy_def, quadB1Asy_def, quadC1Asy_def]
    ring
  have hzero := quad1Asy_eq_zero_at_quadW1Asy hα₀ hα₁ hρ hγ hζ hPi₁
  have hmul : (Pi₁ - 1 + α) * denom1 α ρ_t γ_th ζ x =
      (1 - α) * α * ρ_t * x * (α * x * ρ_t + 1) := by
    have h0 := hid Pi₁
    rw [hzero] at h0
    have h0' : (1 - α) * α * ρ_t * x * (α * x * ρ_t + 1) -
        (Pi₁ - 1 + α) * denom1 α ρ_t γ_th ζ x = 0 :=
      (mul_eq_zero.mp h0.symm).resolve_left hρ.ne'
    linarith
  have hrhs : 0 < (1 - α) * α * ρ_t * x * (α * x * ρ_t + 1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hα₁) hα₀) hρ) hx) (by positivity)
  have hd : 0 < denom1 α ρ_t γ_th ζ x :=
    pos_of_mul_pos_right (hmul ▸ hrhs) (by linarith)
  have hle : quadA1Asy α ρ_t * x ^ 2 + quadB1Asy α ρ_t γ_th ζ Pi₁' * x +
      quadC1Asy α ρ_t γ_th ζ Pi₁' ≤ 0 := by
    rw [hid Pi₁']
    have hdiff : (1 - α) * α * ρ_t * x * (α * x * ρ_t + 1) -
        (Pi₁' - 1 + α) * denom1 α ρ_t γ_th ζ x = -(Pi₁' - Pi₁) * denom1 α ρ_t γ_th ζ x := by
      linarith
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos hρ.le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  rw [quadW1Asy_def]
  exact quad_le_posRoot_of_le_zero (quadA1Asy_pos hα₀ hα₁ hρ)
    (quadC1Asy_neg hα₀ hα₁.le hρ hγ hζ (hPi₁.trans hPi)) hx.le hle

/-- Monotonicity of the high-SNR asymptotic threshold $\widehat{W}_2$ in $\Pi_2 \ge 1$. -/
theorem quadW2Asy_mono_Pi {α ρ_t γ_th ζ Pi₂ Pi₂' : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ) (hPi₂ : 1 ≤ Pi₂) (hPi : Pi₂ ≤ Pi₂') :
    quadW2Asy α ρ_t γ_th ζ Pi₂ ≤ quadW2Asy α ρ_t γ_th ζ Pi₂' := by
  rw [quadW2Asy_eq_quadW1Asy, quadW2Asy_eq_quadW1Asy]
  exact quadW1Asy_mono_Pi (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hPi₂ hPi

/-- Borel measurability of `quadW1 α ρ_t γ_th ζ Pi₁` in the counterpart channel gain $y$. -/
@[fun_prop]
theorem measurable_quadW1 (α ρ_t γ_th ζ Pi₁ : ℝ) :
    Measurable (quadW1 α ρ_t γ_th ζ Pi₁) := by
  have h : quadW1 α ρ_t γ_th ζ Pi₁ = fun y ↦
      (-quadB1 α ρ_t γ_th ζ Pi₁ y +
          Real.sqrt
            (quadB1 α ρ_t γ_th ζ Pi₁ y ^ 2 - 4 * quadA1 α ρ_t y * quadC1 α ρ_t γ_th ζ Pi₁ y)) /
        (2 * quadA1 α ρ_t y) := funext (quadW1_def α ρ_t γ_th ζ Pi₁)
  rw [h]
  simp only [quadA1_def, quadB1_def, quadC1_def, K1_def]
  fun_prop

/-- Borel measurability of `quadW2 α ρ_t γ_th ζ Pi₂` in the counterpart channel gain $y$. -/
@[fun_prop]
theorem measurable_quadW2 (α ρ_t γ_th ζ Pi₂ : ℝ) :
    Measurable (quadW2 α ρ_t γ_th ζ Pi₂) := by
  have h : quadW2 α ρ_t γ_th ζ Pi₂ = quadW1 (1 - α) ρ_t γ_th ζ Pi₂ :=
    funext (quadW2_eq_quadW1 α ρ_t γ_th ζ Pi₂)
  rw [h]
  exact measurable_quadW1 (1 - α) ρ_t γ_th ζ Pi₂

/-- Borel measurability of `perfectW1 α ρ_t Pi₁` in the counterpart channel gain $y$. -/
@[fun_prop]
theorem measurable_perfectW1 (α ρ_t Pi₁ : ℝ) :
    Measurable (perfectW1 α ρ_t Pi₁) := by
  have h : perfectW1 α ρ_t Pi₁ = fun y ↦ (Pi₁ * (1 + sinr12 α ρ_t y) - 1) / (α * ρ_t) :=
    funext (perfectW1_def α ρ_t Pi₁)
  rw [h]
  fun_prop

/-- Borel measurability of `perfectW2 α ρ_t Pi₂` in the counterpart channel gain $y$. -/
@[fun_prop]
theorem measurable_perfectW2 (α ρ_t Pi₂ : ℝ) :
    Measurable (perfectW2 α ρ_t Pi₂) := by
  have h : perfectW2 α ρ_t Pi₂ = perfectW1 (1 - α) ρ_t Pi₂ :=
    funext (perfectW2_eq_perfectW1 α ρ_t Pi₂)
  rw [h]
  exact measurable_perfectW1 (1 - α) ρ_t Pi₂

/-- Borel measurability of $\max(W_1(y), W_1^p(y))$ in counterpart channel gain $y$. -/
@[fun_prop]
theorem measurable_max_quadW1_perfectW1 (α ρ_t γ_th ζ Pi₁ : ℝ) :
    Measurable fun y ↦ max (quadW1 α ρ_t γ_th ζ Pi₁ y) (perfectW1 α ρ_t Pi₁ y) :=
  (measurable_quadW1 α ρ_t γ_th ζ Pi₁).max (measurable_perfectW1 α ρ_t Pi₁)

/-- Borel measurability of $\max(W_2(y), W_2^p(y))$ in counterpart channel gain $y$. -/
@[fun_prop]
theorem measurable_max_quadW2_perfectW2 (α ρ_t γ_th ζ Pi₂ : ℝ) :
    Measurable fun y ↦ max (quadW2 α ρ_t γ_th ζ Pi₂ y) (perfectW2 α ρ_t Pi₂ y) :=
  (measurable_quadW2 α ρ_t γ_th ζ Pi₂).max (measurable_perfectW2 α ρ_t Pi₂)

end MonotonicityAndMeasurability

end Papers.arxiv_2308_08804

end
