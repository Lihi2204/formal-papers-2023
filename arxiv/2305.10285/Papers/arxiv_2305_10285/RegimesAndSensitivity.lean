module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader El Makouri, Abdallah Slaoui,
   Rachid Ahl Laamara, "Monitored non-adiabatic and coherent-controlled quantum unital Otto heat
   engines: First four cumulants", arXiv:2305.10285 (v1), https://arxiv.org/abs/2305.10285v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10285/README.md.
-/

public import Papers.arxiv_2305_10285.EfficiencyAndRegimes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Efficiency Sensitivity, Work Crossings, Critical Thresholds, and Relative Fluctuations

Formalizes the analytical regime comparisons, parameter sensitivity results, critical positive-work
thresholds, variance orderings, and relative-fluctuation reversals of Sections II.E and II.J of
El Makouri, Slaoui, and Ahl Laamara (`arXiv:2305.10285v1`), together with Figures 2
(`Efficiencyandtworkk.pdf`) and 6 (`AVSK0.20.7.pdf`):

* **Efficiency perturbation & sensitivity** (`.tex:340`):
  `symEta_otto_gap_anti_theta`, `symEta_otto_gap_strictAnti_theta`, `hasDerivAt_symEta_delta`,
  and `abs_deriv_symEta_delta_strictAnti_theta` prove that increasing the flip probability `θ`
  both closes the gap `(1 - ν₁ / ν₂) - symEta` to Otto efficiency and diminishes the magnitude
  of `∂symEta/∂δ`.
* **Work crossing at `δ = 1/2`, `θ`-reversal, and `δ`-non-monotonicity** (`.tex:309, 609, 614`):
  `avgW_sym_at_half`, `avgW_sym_anti_theta_above_half`, `avgW_sym_antimono_delta_le_half`,
  `avgW_sym_antimono_delta_of_theta_le_half`, `avgW_sym_antimono_delta_of_half_le_theta`,
  `avgW_sym_min_at_five_sixths`, `erratum_avgW_delta_nonmonotone_counterexample`, and
  `avgW_sym_neg_beta_max_at_one`.
* **Critical `δ_c` thresholds** (`AVSK0.20.7.pdf`, `.tex:609`):
  `symDeltaCrit02`, `symDeltaCrit07`, `avgW_sym_pos_iff_theta_02`, `avgW_sym_pos_iff_theta_07`,
  `symDeltaCrit_ordering`, and numerical brackets matching `0.10685` and `0.31125`.
* **Variance comparison, RF symmetries, RF reversal, and divergence** (`.tex:611–614`):
  `varW_theta07_gt_theta02`, `varW_neg_beta`, `rfW_neg_beta`, `rfW_sym_zero_eq_one`,
  `rfW_theta07_vs_theta02`, and `rfW_tendsto_atTop_at_crit`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Section II.E (lines 309, 340), Section II.J (lines 606–623),
  Figure 2 (`Efficiencyandtworkk.pdf`), and Figure 6 (`AVSK0.20.7.pdf`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10285

/-! ### Private hyperbolic-tangent helpers -/

private lemma tanh_neg_eq' (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
    neg_div]

private lemma tanh_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  refine div_pos ?_ (Real.cosh_pos x)
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tanh_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.tanh_zero]
  · exact (tanh_pos' hpos).le

private lemma tanh_nonpos' {x : ℝ} (hx : x ≤ 0) : Real.tanh x ≤ 0 := by
  have h := tanh_nonneg' (neg_nonneg.mpr hx)
  rw [tanh_neg_eq'] at h
  linarith

private lemma tanh_neg' {x : ℝ} (hx : x < 0) : Real.tanh x < 0 := by
  have h := tanh_pos' (neg_pos.mpr hx)
  rw [tanh_neg_eq'] at h
  linarith

private lemma tanh_ne_zero' {x : ℝ} (hx : x ≠ 0) : Real.tanh x ≠ 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact (tanh_neg' h).ne
  · exact (hx rfl).elim
  · exact (tanh_pos' h).ne'

private lemma tanh_sq_lt_one' (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  linarith [Real.cosh_sq_sub_sinh_sq x]

/-! ### 1. Efficiency perturbation & sensitivity wrt `δ` (Sec. II.E `.tex:340`) -/

/-- Exact separation of the `θ`-dependence in the Otto efficiency deficit
`(1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ`. -/
theorem symEta_otto_gap_eq {ν₁ ν₂ δ θ : ℝ} (hν₂ : ν₂ ≠ 0) (hδ : 1 - 2 * δ ≠ 0) (hθ : θ ≠ 0) :
    (1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ =
      (ν₁ / ν₂) * (2 * δ * (1 - δ) / (1 - 2 * δ) * θ⁻¹ - 2 * δ) := by
  rw [symEta_def]
  field_simp [hν₂, hδ, hθ]
  ring

/-- The Otto efficiency gap `(1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ` is non-increasing in `θ` for
`0 ≤ δ < 1 / 2`, `0 < θ₁ ≤ θ₂`, `0 ≤ ν₁`, and `0 < ν₂`. -/
theorem symEta_otto_gap_anti_theta {ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂)
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    (1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ₂ ≤ (1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ₁ := by
  linarith [symEta_mono_theta hδ0 hδ hθ₁ hθ hν₁ hν₂]

/-- Strictly positive gap improvement: for `0 < δ < 1 / 2`, `0 < ν₁`, `0 < ν₂`, and
`0 < θ₁ < θ₂`, increasing `θ` strictly reduces `(1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ`. -/
theorem symEta_otto_gap_strictAnti_theta {ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    (1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ₂ < (1 - ν₁ / ν₂) - symEta ν₁ ν₂ δ θ₁ := by
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hθ₂ : 0 < θ₂ := hθ₁.trans hθ
  rw [symEta_otto_gap_eq hν₂.ne' h12δ.ne' hθ₁.ne',
    symEta_otto_gap_eq hν₂.ne' h12δ.ne' hθ₂.ne']
  have hinv : θ₂⁻¹ < θ₁⁻¹ := (inv_lt_inv₀ hθ₂ hθ₁).mpr hθ
  have hcoeff : 0 < 2 * δ * (1 - δ) / (1 - 2 * δ) := by positivity
  have hν : 0 < ν₁ / ν₂ := div_pos hν₁ hν₂
  have hmul : 2 * δ * (1 - δ) / (1 - 2 * δ) * θ₂⁻¹ <
      2 * δ * (1 - δ) / (1 - 2 * δ) * θ₁⁻¹ := mul_lt_mul_of_pos_left hinv hcoeff
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hmul _) hν

/-- Symmetric efficiency `symEta ν₁ ν₂ δ θ` is strictly increasing in `θ` for
`0 < δ < 1 / 2`, `0 < ν₁`, `0 < ν₂`, and `0 < θ₁ < θ₂`. -/
theorem symEta_strictMono_theta {ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    symEta ν₁ ν₂ δ θ₁ < symEta ν₁ ν₂ δ θ₂ := by
  linarith [symEta_otto_gap_strictAnti_theta hδ0 hδ hθ₁ hθ hν₁ hν₂]

/-- Explicit derivative of symmetric efficiency `δ ↦ symEta ν₁ ν₂ δ θ` with respect to the
adiabatic parameter `δ` whenever `θ ≠ 0`, `ν₂ ≠ 0`, and `1 - 2 * δ ≠ 0`. -/
theorem hasDerivAt_symEta_delta (ν₁ ν₂ θ : ℝ) {δ : ℝ}
    (hθ : θ ≠ 0) (hν₂ : ν₂ ≠ 0) (hδ : 1 - 2 * δ ≠ 0) :
    HasDerivAt (fun x ↦ symEta ν₁ ν₂ x θ)
      (-2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ * (1 - 2 * δ) ^ 2)) δ := by
  have hf : HasDerivAt (fun x ↦ θ + 2 * x * (1 - 2 * θ) * (1 - x))
      (0 + ((2 * 1 * (1 - 2 * θ)) * (1 - δ) + 2 * δ * (1 - 2 * θ) * (0 - 1))) δ :=
    (hasDerivAt_const δ θ).add
      ((((hasDerivAt_id δ).const_mul (2 : ℝ)).mul_const (1 - 2 * θ)).mul
        ((hasDerivAt_const δ (1 : ℝ)).sub (hasDerivAt_id δ)))
  have hg : HasDerivAt (fun x ↦ (1 - 2 * x) * θ) ((0 - 2 * 1) * θ) δ :=
    ((hasDerivAt_const δ (1 : ℝ)).sub ((hasDerivAt_id δ).const_mul (2 : ℝ))).mul_const θ
  have hquot : HasDerivAt (fun x ↦ (θ + 2 * x * (1 - 2 * θ) * (1 - x)) / ((1 - 2 * x) * θ))
      (((0 + ((2 * 1 * (1 - 2 * θ)) * (1 - δ) + 2 * δ * (1 - 2 * θ) * (0 - 1))) *
        ((1 - 2 * δ) * θ) -
        (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) * ((0 - 2 * 1) * θ)) /
        ((1 - 2 * δ) * θ) ^ 2) δ :=
    hf.div hg (mul_ne_zero hδ hθ)
  have hfull := (hasDerivAt_const δ (1 : ℝ)).sub (hquot.const_mul (ν₁ / ν₂))
  simp_rw [symEta_def]
  convert hfull using 1
  field_simp [hθ, hν₂, hδ]
  ring

/-- The signed derivative `∂(symEta)/∂δ` strictly increases (becomes less negative on `[0, 1]`)
as `θ` increases, for all `0 < θ₁ < θ₂`, `0 < ν₁`, `0 < ν₂`, and `δ ≠ 1 / 2`. -/
theorem deriv_symEta_delta_strictMono_theta {ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ : δ ≠ 1 / 2) (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    -2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₁) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₁ * (1 - 2 * δ) ^ 2) <
      -2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₂) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₂ * (1 - 2 * δ) ^ 2) := by
  have h12δ : 1 - 2 * δ ≠ 0 := fun h ↦ hδ (by linarith)
  have hsq : 0 < (1 - 2 * δ) ^ 2 := sq_pos_of_ne_zero h12δ
  have hθ₂ : 0 < θ₂ := hθ₁.trans hθ
  have hrewrite (θ : ℝ) (hθp : θ ≠ 0) :
      -2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ) * (1 - 2 * δ) ^ 2) /
          (ν₂ * θ * (1 - 2 * δ) ^ 2) =
        -(2 * ν₁ / ν₂) * ((1 - 2 * δ + 2 * δ ^ 2) / (1 - 2 * δ) ^ 2 * θ⁻¹ - 1) := by
    field_simp [hν₂.ne', hθp, h12δ]
    ring
  rw [hrewrite θ₁ hθ₁.ne', hrewrite θ₂ hθ₂.ne']
  have hnum : 0 < 1 - 2 * δ + 2 * δ ^ 2 := by
    have : 1 - 2 * δ + 2 * δ ^ 2 = (1 - 2 * δ) ^ 2 / 2 + 1 / 2 := by ring
    linarith [half_pos hsq]
  have hinv : θ₂⁻¹ < θ₁⁻¹ := (inv_lt_inv₀ hθ₂ hθ₁).mpr hθ
  have hcoeff : 0 < (1 - 2 * δ + 2 * δ ^ 2) / (1 - 2 * δ) ^ 2 := div_pos hnum hsq
  have hinner : (1 - 2 * δ + 2 * δ ^ 2) / (1 - 2 * δ) ^ 2 * θ₂⁻¹ - 1 <
      (1 - 2 * δ + 2 * δ ^ 2) / (1 - 2 * δ) ^ 2 * θ₁⁻¹ - 1 :=
    sub_lt_sub_right (mul_lt_mul_of_pos_left hinv hcoeff) 1
  have hν : 0 < 2 * ν₁ / ν₂ := div_pos (by positivity) hν₂
  nlinarith

/-- Efficiency perturbation sensitivity (Sec. II.E `.tex:340`): for `0 ≤ δ ≤ 1` (`δ ≠ 1 / 2`),
`0 < θ₁ < θ₂ ≤ 1`, `0 < ν₁`, and `0 < ν₂`, the magnitude `|∂(symEta)/∂δ|` strictly decreases as
`θ` increases, so efficiency becomes less perturbed by non-adiabatic transitions `δ` at larger
`θ`. -/
theorem abs_deriv_symEta_delta_strictAnti_theta {ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : δ ≠ 1 / 2)
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) (hθ₂ : θ₂ ≤ 1) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    |(-2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₂) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₂ * (1 - 2 * δ) ^ 2))| <
      |(-2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₁) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₁ * (1 - 2 * δ) ^ 2))| := by
  have h12δ : 1 - 2 * δ ≠ 0 := fun h ↦ hδ (by linarith)
  have hsq : 0 < (1 - 2 * δ) ^ 2 := sq_pos_of_ne_zero h12δ
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h1θ₂ : 0 ≤ 1 - θ₂ := sub_nonneg.mpr hθ₂
  have hθ₂pos : 0 < θ₂ := hθ₁.trans hθ
  have hnonneg2 :
      -2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₂) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₂ * (1 - 2 * δ) ^ 2) ≤ 0 := by
    have hnum : 0 ≤ 2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₂) * (1 - 2 * δ) ^ 2) := by positivity
    have hden : 0 < ν₂ * θ₂ * (1 - 2 * δ) ^ 2 := by positivity
    rw [show -2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₂) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₂ * (1 - 2 * δ) ^ 2) =
        -(2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₂) * (1 - 2 * δ) ^ 2) /
          (ν₂ * θ₂ * (1 - 2 * δ) ^ 2)) by ring]
    exact neg_nonpos.mpr (div_nonneg hnum hden.le)
  have h1θ₁ : 0 < 1 - θ₁ := by linarith
  have hnonpos1 :
      -2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₁) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₁ * (1 - 2 * δ) ^ 2) ≤ 0 := by
    have hnum : 0 ≤ 2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₁) * (1 - 2 * δ) ^ 2) := by positivity
    have hden : 0 < ν₂ * θ₁ * (1 - 2 * δ) ^ 2 := by positivity
    rw [show -2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₁) * (1 - 2 * δ) ^ 2) /
        (ν₂ * θ₁ * (1 - 2 * δ) ^ 2) =
        -(2 * ν₁ * (2 * δ * (1 - δ) + (1 - θ₁) * (1 - 2 * δ) ^ 2) /
          (ν₂ * θ₁ * (1 - 2 * δ) ^ 2)) by ring]
    exact neg_nonpos.mpr (div_nonneg hnum hden.le)
  rw [abs_of_nonpos hnonneg2, abs_of_nonpos hnonpos1]
  linarith [deriv_symEta_delta_strictMono_theta hδ hθ₁ hθ hν₁ hν₂]

/-! ### 2. Work crossing at `δ = 1/2`, `θ`-reversal, and `δ`-non-monotonicity -/

/-- Crossing identity at `δ = 1 / 2`: symmetric work `avgW β ν₁ ν₂ (1/2) (1/2) θ` equals
`-ν₁ * tanh(β ν₁)`, independent of both `θ` and `ν₂` (Fig. 2b `Efficiencyandtworkk.pdf`). -/
theorem avgW_sym_at_half (β ν₁ ν₂ θ : ℝ) :
    avgW β ν₁ ν₂ (1 / 2) (1 / 2) θ = -ν₁ * Real.tanh (β * ν₁) := by
  rw [avgW_def]
  ring

/-- Exact `θ`-difference identity for symmetric extracted work. -/
theorem avgW_sym_sub_theta_eq (β ν₁ ν₂ δ θ₁ θ₂ : ℝ) :
    avgW β ν₁ ν₂ δ δ θ₂ - avgW β ν₁ ν₂ δ δ θ₁ =
      2 * (θ₂ - θ₁) * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁) := by
  rw [avgW_def, avgW_def]
  ring

/-- Above the crossing point `1 / 2 < δ` (at `0 < β`, `0 < ν₁`, `0 < ν₂`), increasing `θ`
strictly diminishes symmetric work `avgW` (refuting unguarded global `θ`-enhancement in
`.tex:309`). -/
theorem avgW_sym_anti_theta_above_half {β ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ : 1 / 2 < δ) (hθ : θ₁ < θ₂) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    avgW β ν₁ ν₂ δ δ θ₂ < avgW β ν₁ ν₂ δ δ θ₁ := by
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos' (mul_pos hβ hν₁)
  have h12δ : 1 - 2 * δ < 0 := by linarith
  have h2δ1 : 0 < 2 * δ - 1 := by linarith
  have hgap : 0 < ν₂ - (1 - 2 * δ) * ν₁ := by
    have : ν₂ - (1 - 2 * δ) * ν₁ = ν₂ + (2 * δ - 1) * ν₁ := by ring
    rw [this]
    positivity
  have hpos :
      0 < 2 * (θ₂ - θ₁) * (2 * δ - 1) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁) := by
    have hθd : 0 < θ₂ - θ₁ := sub_pos.mpr hθ
    positivity
  have hdiff := avgW_sym_sub_theta_eq β ν₁ ν₂ δ θ₁ θ₂
  linarith

/-- Non-strict `θ`-antitonicity of symmetric work for `1 / 2 ≤ δ`, `0 ≤ β`, `0 ≤ ν₁`, `0 ≤ ν₂`. -/
theorem avgW_sym_antimono_theta_above_half {β ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ : 1 / 2 ≤ δ) (hθ : θ₁ ≤ θ₂) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) :
    avgW β ν₁ ν₂ δ δ θ₂ ≤ avgW β ν₁ ν₂ δ δ θ₁ := by
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg' (mul_nonneg hβ hν₁)
  have h2δ1 : 0 ≤ 2 * δ - 1 := by linarith
  have hgap : 0 ≤ ν₂ - (1 - 2 * δ) * ν₁ := by
    have : ν₂ - (1 - 2 * δ) * ν₁ = ν₂ + (2 * δ - 1) * ν₁ := by ring
    rw [this]
    positivity
  have hnonneg :
      0 ≤ 2 * (θ₂ - θ₁) * (2 * δ - 1) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁) := by
    have hθd : 0 ≤ θ₂ - θ₁ := sub_nonneg.mpr hθ
    positivity
  have hdiff := avgW_sym_sub_theta_eq β ν₁ ν₂ δ θ₁ θ₂
  linarith

/-- Concrete Figure 2 (`β = 1 / 2`) and Figure 6 (`β = 7 / 10`) witnesses (`ν₁ = 1, ν₂ = 2`,
`δ = 3 / 5 > 1 / 2`) showing `avgW(θ = 7/10) < avgW(θ = 1/5)`, reversing the `δ < 1 / 2` order
of `.tex:309`. -/
theorem avgW_sym_theta_reversal_witness :
    avgW (1 / 2) 1 2 (3 / 5) (3 / 5) (7 / 10) <
        avgW (1 / 2) 1 2 (3 / 5) (3 / 5) (1 / 5) ∧
      avgW (7 / 10) 1 2 (3 / 5) (3 / 5) (7 / 10) <
        avgW (7 / 10) 1 2 (3 / 5) (3 / 5) (1 / 5) :=
  ⟨avgW_sym_anti_theta_above_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    avgW_sym_anti_theta_above_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- Exact `δ`-difference factorization for symmetric extracted work. -/
theorem avgW_sym_sub_delta_eq (β ν₁ ν₂ δ₁ δ₂ θ : ℝ) :
    avgW β ν₁ ν₂ δ₁ δ₁ θ - avgW β ν₁ ν₂ δ₂ δ₂ θ =
      4 * (δ₂ - δ₁) * (θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁) *
        Real.tanh (β * ν₁) := by
  rw [avgW_def, avgW_def]
  ring

/-- On `0 ≤ δ ≤ 1 / 2`, symmetric work is non-increasing in `δ` for all `0 ≤ θ ≤ 1`, `0 ≤ β`,
and `0 ≤ ν₁ ≤ ν₂`. -/
theorem avgW_sym_antimono_delta_le_half {β ν₁ ν₂ δ₁ δ₂ θ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) :
    avgW β ν₁ ν₂ δ₂ δ₂ θ ≤ avgW β ν₁ ν₂ δ₁ δ₁ θ := by
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg' (mul_nonneg hβ hν₁)
  have hdecomp : θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁ =
      θ * (ν₂ - ν₁) + (θ * (δ₁ + δ₂) + (1 - θ) * (1 - δ₁ - δ₂)) * ν₁ := by ring
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have h1δ : 0 ≤ 1 - δ₁ - δ₂ := by linarith
  have hνd : 0 ≤ ν₂ - ν₁ := sub_nonneg.mpr hν
  have hδd : 0 ≤ δ₂ - δ₁ := sub_nonneg.mpr hδ
  have hδsum : 0 ≤ δ₁ + δ₂ := by linarith
  have hfac : 0 ≤ θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁ := by
    rw [hdecomp]
    positivity
  have hprod : 0 ≤ 4 * (δ₂ - δ₁) * (θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁) *
      Real.tanh (β * ν₁) := by positivity
  linarith [avgW_sym_sub_delta_eq β ν₁ ν₂ δ₁ δ₂ θ]

/-- Extension of `δ`-antitonicity to `δ₁ ≤ δ₂ ≤ 1` (in particular `[0, 1]`) when `θ ≤ 1 / 2`,
`0 ≤ β`, `0 ≤ ν₁`, and `(1 - 2 * θ) * ν₁ ≤ θ * ν₂`. -/
theorem avgW_sym_antimono_delta_of_theta_le_half {β ν₁ ν₂ δ₁ δ₂ θ : ℝ}
    (hδ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ 1)
    (hθ1 : θ ≤ 1 / 2) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁)
    (hgap : (1 - 2 * θ) * ν₁ ≤ θ * ν₂) :
    avgW β ν₁ ν₂ δ₂ δ₂ θ ≤ avgW β ν₁ ν₂ δ₁ δ₁ θ := by
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg' (mul_nonneg hβ hν₁)
  have h12θ : 0 ≤ 1 - 2 * θ := by linarith
  have hbound : 0 ≤ 1 - δ₁ - δ₂ + 1 := by linarith
  have hmul : 0 ≤ (1 - 2 * θ) * (1 - δ₁ - δ₂ + 1) * ν₁ := by positivity
  have hfac : 0 ≤ θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁ := by linarith
  have hδd : 0 ≤ δ₂ - δ₁ := sub_nonneg.mpr hδ
  have hprod : 0 ≤ 4 * (δ₂ - δ₁) * (θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁) *
      Real.tanh (β * ν₁) := by positivity
  linarith [avgW_sym_sub_delta_eq β ν₁ ν₂ δ₁ δ₂ θ]

/-- Extension of `δ`-antitonicity to all `0 ≤ δ₁ ≤ δ₂` (in particular `[0, 1]`) when
`1 / 2 ≤ θ ≤ 1`, `0 ≤ β`, and `0 ≤ ν₁ ≤ ν₂`. -/
theorem avgW_sym_antimono_delta_of_half_le_theta {β ν₁ ν₂ δ₁ δ₂ θ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂)
    (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) :
    avgW β ν₁ ν₂ δ₂ δ₂ θ ≤ avgW β ν₁ ν₂ δ₁ δ₁ θ := by
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg' (mul_nonneg hβ hν₁)
  have h2θ1 : 0 ≤ 2 * θ - 1 := by linarith
  have hbound : 0 ≤ 1 - (1 - δ₁ - δ₂) := by linarith
  have hmul : 0 ≤ (2 * θ - 1) * (1 - (1 - δ₁ - δ₂)) * ν₁ := by positivity
  have hdecomp : θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁ =
      θ * (ν₂ - ν₁) + (1 - θ) * ν₁ + (2 * θ - 1) * (1 - (1 - δ₁ - δ₂)) * ν₁ := by ring
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hνd : 0 ≤ ν₂ - ν₁ := sub_nonneg.mpr hν
  have hfac : 0 ≤ θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁ := by
    rw [hdecomp]
    positivity
  have hδd : 0 ≤ δ₂ - δ₁ := sub_nonneg.mpr hδ
  have hprod : 0 ≤ 4 * (δ₂ - δ₁) * (θ * ν₂ + (1 - 2 * θ) * (1 - δ₁ - δ₂) * ν₁) *
      Real.tanh (β * ν₁) := by positivity
  linarith [avgW_sym_sub_delta_eq β ν₁ ν₂ δ₁ δ₂ θ]

/-- Quadratic completion around `δ = 5 / 6` at `θ = 1 / 5, ν₁ = 1, ν₂ = 2`. -/
theorem avgW_sym_five_sixths_sub (β δ : ℝ) :
    avgW β 1 2 (5 / 6) (5 / 6) (1 / 5) - avgW β 1 2 δ δ (1 / 5) =
      -(12 / 5) * (δ - 5 / 6) ^ 2 * Real.tanh β := by
  rw [avgW_def, avgW_def]
  simp only [mul_one]
  ring

/-- At `θ = 1 / 5, ν₁ = 1, ν₂ = 2` and `β ≥ 0`, `avgW` achieves its global minimum at
`δ = 5 / 6` (not at `δ = 1`). -/
theorem avgW_sym_min_at_five_sixths {β δ : ℝ} (hβ : 0 ≤ β) :
    avgW β 1 2 (5 / 6) (5 / 6) (1 / 5) ≤ avgW β 1 2 δ δ (1 / 5) := by
  have ht : 0 ≤ Real.tanh β := tanh_nonneg' hβ
  have hsq : 0 ≤ (12 / 5) * (δ - 5 / 6) ^ 2 * Real.tanh β := by positivity
  linarith [avgW_sym_five_sixths_sub β δ]

/-- Strict global minimum at `δ = 5 / 6` when `β > 0` and `δ ≠ 5 / 6`. -/
theorem avgW_sym_strictMin_at_five_sixths {β δ : ℝ} (hβ : 0 < β) (hδ : δ ≠ 5 / 6) :
    avgW β 1 2 (5 / 6) (5 / 6) (1 / 5) < avgW β 1 2 δ δ (1 / 5) := by
  have ht : 0 < Real.tanh β := tanh_pos' hβ
  have hsq : 0 < (δ - 5 / 6) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hδ)
  have hpos : 0 < (12 / 5) * (δ - 5 / 6) ^ 2 * Real.tanh β := by positivity
  linarith [avgW_sym_five_sixths_sub β δ]

/-- At `θ = 1 / 5, ν₁ = 1, ν₂ = 2` and `β ≤ 0`, `avgW` achieves its global maximum at
`δ = 5 / 6` (strictly exceeding `δ = 1` whenever `β < 0`). -/
theorem avgW_sym_max_at_five_sixths_neg_beta {β δ : ℝ} (hβ : β ≤ 0) :
    avgW β 1 2 δ δ (1 / 5) ≤ avgW β 1 2 (5 / 6) (5 / 6) (1 / 5) := by
  have ht : Real.tanh β ≤ 0 := tanh_nonpos' hβ
  have hsq : 0 ≤ (12 / 5) * (δ - 5 / 6) ^ 2 := by positivity
  have hnonpos : (12 / 5) * (δ - 5 / 6) ^ 2 * Real.tanh β ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsq ht
  linarith [avgW_sym_five_sixths_sub β δ]

/-- Counterexample refuting unguarded `δ`-monotonicity claims in `.tex:309, 609` (both Figure 2
`β = 1/2` and Figure 6 `β = 7/10`) and `.tex:614` (`β = -7/10` maximum at `δ = 1` or `"θ = 1"`):
at `θ = 1/5, ν₁ = 1, ν₂ = 2`, `avgW` has an interior extremum at `δ = 5/6 < 1`. -/
theorem erratum_avgW_delta_nonmonotone_counterexample :
    (∀ β : ℝ, 0 < β →
      avgW β 1 2 (5 / 6) (5 / 6) (1 / 5) < avgW β 1 2 1 1 (1 / 5)) ∧
    (∀ β : ℝ, β < 0 →
      avgW β 1 2 1 1 (1 / 5) < avgW β 1 2 (5 / 6) (5 / 6) (1 / 5)) ∧
    avgW (1 / 2) 1 2 (5 / 6) (5 / 6) (1 / 5) < avgW (1 / 2) 1 2 1 1 (1 / 5) ∧
    avgW (7 / 10) 1 2 (5 / 6) (5 / 6) (1 / 5) < avgW (7 / 10) 1 2 1 1 (1 / 5) ∧
    avgW (-(7 / 10)) 1 2 1 1 (1 / 5) < avgW (-(7 / 10)) 1 2 (5 / 6) (5 / 6) (1 / 5) := by
  have hpos : ∀ β : ℝ, 0 < β →
      avgW β 1 2 (5 / 6) (5 / 6) (1 / 5) < avgW β 1 2 1 1 (1 / 5) :=
    fun β hβ ↦ avgW_sym_strictMin_at_five_sixths hβ (by norm_num)
  have hneg : ∀ β : ℝ, β < 0 →
      avgW β 1 2 1 1 (1 / 5) < avgW β 1 2 (5 / 6) (5 / 6) (1 / 5) := by
    intro β hβ
    have hlt := hpos (-β) (neg_pos.mpr hβ)
    have hfl1 := (neg_beta_flip (-β) 1 2 (5 / 6) (5 / 6) (1 / 5)).2.2
    have hfl2 := (neg_beta_flip (-β) 1 2 1 1 (1 / 5)).2.2
    rw [neg_neg] at hfl1 hfl2
    linarith
  exact ⟨hpos, hneg, hpos (1 / 2) (by norm_num), hpos (7 / 10) (by norm_num),
    hneg (-(7 / 10)) (by norm_num)⟩

/-- In contrast to `θ = 1 / 5`, at `θ = 7 / 10, ν₁ = 1, ν₂ = 2` and `β ≤ 0`, `avgW` is
monotonically maximized on `[0, 1]` at the endpoint `δ = 1`. -/
theorem avgW_sym_neg_beta_max_at_one {β δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ : β ≤ 0) :
    avgW β 1 2 δ δ (7 / 10) ≤ avgW β 1 2 1 1 (7 / 10) := by
  have hanti := avgW_sym_antimono_delta_of_half_le_theta (β := -β) (ν₁ := 1) (ν₂ := 2)
    (θ := 7 / 10) hδ0 hδ1 (by norm_num) (by norm_num) (neg_nonneg.mpr hβ)
    zero_le_one (by norm_num)
  have hfl1 := (neg_beta_flip β 1 2 δ δ (7 / 10)).2.2
  have hfl2 := (neg_beta_flip β 1 2 1 1 (7 / 10)).2.2
  linarith

/-- Strict maximization at `δ = 1` for `θ = 7 / 10, ν₁ = 1, ν₂ = 2` when `δ < 1` and `β < 0`. -/
theorem avgW_sym_neg_beta_strictMax_at_one {β δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hβ : β < 0) :
    avgW β 1 2 δ δ (7 / 10) < avgW β 1 2 1 1 (7 / 10) := by
  have ht : Real.tanh β < 0 := tanh_neg' hβ
  have hdiff := avgW_sym_sub_delta_eq β 1 2 δ 1 (7 / 10)
  simp only [mul_one] at hdiff
  have hfac : 0 < (7 / 10 : ℝ) * 2 + (1 - 2 * (7 / 10)) * (1 - δ - 1) := by
    nlinarith
  have hδd : 0 < 1 - δ := sub_pos.mpr hδ1
  have hprod : 4 * (1 - δ) * ((7 / 10 : ℝ) * 2 + (1 - 2 * (7 / 10)) * (1 - δ - 1)) *
      Real.tanh β < 0 := by
    have ha : 0 < 4 * (1 - δ) * ((7 / 10 : ℝ) * 2 + (1 - 2 * (7 / 10)) * (1 - δ - 1)) := by
      positivity
    exact mul_neg_of_pos_of_neg ha ht
  linarith

/-! ### 3. Critical `δ_c` thresholds (`AVSK0.20.7.pdf`, `.tex:609`) -/

/-- Critical adiabatic parameter `δ_c(θ = 0.2) = (5 - √19) / 6 ≈ 0.10685` at `ν₁ = 1, ν₂ = 2`. -/
@[expose] def symDeltaCrit02 : ℝ := (5 - Real.sqrt 19) / 6

/-- Definitional expansion of `symDeltaCrit02`. -/
lemma symDeltaCrit02_def : symDeltaCrit02 = (5 - Real.sqrt 19) / 6 := rfl

/-- Critical adiabatic parameter `δ_c(θ = 0.7) = (√39 - 5) / 4 ≈ 0.31125` at `ν₁ = 1, ν₂ = 2`. -/
@[expose] def symDeltaCrit07 : ℝ := (Real.sqrt 39 - 5) / 4

/-- Definitional expansion of `symDeltaCrit07`. -/
lemma symDeltaCrit07_def : symDeltaCrit07 = (Real.sqrt 39 - 5) / 4 := rfl

/-- Tight rational bracket `0.1068 < symDeltaCrit02 < 0.1069` matching `.tex:609`'s `0.10685`. -/
theorem symDeltaCrit02_bounds :
    1068 / 10000 < symDeltaCrit02 ∧ symDeltaCrit02 < 1069 / 10000 := by
  have hlo : (43586 / 10000 : ℝ) < Real.sqrt 19 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 19 < (43592 / 10000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [symDeltaCrit02_def]
  constructor <;> linarith

/-- Tight rational bracket `0.3112 < symDeltaCrit07 < 0.3113` matching `.tex:609`'s `0.31125`. -/
theorem symDeltaCrit07_bounds :
    3112 / 10000 < symDeltaCrit07 ∧ symDeltaCrit07 < 3113 / 10000 := by
  have hlo : (62448 / 10000 : ℝ) < Real.sqrt 39 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 39 < (62452 / 10000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [symDeltaCrit07_def]
  constructor <;> linarith

/-- Ordering `0 < symDeltaCrit02 < symDeltaCrit07 < 1 / 2` of the positive-work thresholds. -/
theorem symDeltaCrit_ordering :
    0 < symDeltaCrit02 ∧ symDeltaCrit02 < symDeltaCrit07 ∧ symDeltaCrit07 < 1 / 2 := by
  have ⟨h2l, h2u⟩ := symDeltaCrit02_bounds
  have ⟨h7l, h7u⟩ := symDeltaCrit07_bounds
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Closed-form quadratic expression for `avgW β 1 2 δ δ (1 / 5)`. -/
theorem avgW_sym_theta02_eq (β δ : ℝ) :
    avgW β 1 2 δ δ (1 / 5) = (2 / 5) * (6 * δ ^ 2 - 10 * δ + 1) * Real.tanh β := by
  rw [avgW_def]
  simp only [mul_one]
  ring

/-- Closed-form quadratic expression for `avgW β 1 2 δ δ (7 / 10)`. -/
theorem avgW_sym_theta07_eq (β δ : ℝ) :
    avgW β 1 2 δ δ (7 / 10) = -(1 / 5) * (8 * δ ^ 2 + 20 * δ - 7) * Real.tanh β := by
  rw [avgW_def]
  simp only [mul_one]
  ring

private lemma quad02_at_crit :
    6 * symDeltaCrit02 ^ 2 - 10 * symDeltaCrit02 + 1 = 0 := by
  rw [symDeltaCrit02_def]
  have hsq : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  calc
    6 * ((5 - Real.sqrt 19) / 6) ^ 2 - 10 * ((5 - Real.sqrt 19) / 6) + 1
        = (Real.sqrt 19 ^ 2 - 19) / 6 := by ring
    _ = 0 := by rw [hsq]; ring

private lemma quad07_at_crit :
    8 * symDeltaCrit07 ^ 2 + 20 * symDeltaCrit07 - 7 = 0 := by
  rw [symDeltaCrit07_def]
  have hsq : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  calc
    8 * ((Real.sqrt 39 - 5) / 4) ^ 2 + 20 * ((Real.sqrt 39 - 5) / 4) - 7
        = (Real.sqrt 39 ^ 2 - 39) / 2 := by ring
    _ = 0 := by rw [hsq]; ring

private lemma quad02_factor (δ : ℝ) :
    6 * δ ^ 2 - 10 * δ + 1 =
      6 * (symDeltaCrit02 - δ) * ((5 + Real.sqrt 19) / 6 - δ) := by
  rw [symDeltaCrit02_def]
  have hsq : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  calc
    6 * δ ^ 2 - 10 * δ + 1
        = 6 * δ ^ 2 - 10 * δ + (25 - Real.sqrt 19 ^ 2) / 6 := by rw [hsq]; ring
    _ = 6 * ((5 - Real.sqrt 19) / 6 - δ) * ((5 + Real.sqrt 19) / 6 - δ) := by ring

private lemma quad07_factor (δ : ℝ) :
    -(8 * δ ^ 2 + 20 * δ - 7) =
      8 * (symDeltaCrit07 - δ) * (δ + (5 + Real.sqrt 39) / 4) := by
  rw [symDeltaCrit07_def]
  have hsq : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  calc
    -(8 * δ ^ 2 + 20 * δ - 7)
        = -8 * δ ^ 2 - 20 * δ + (Real.sqrt 39 ^ 2 - 25) / 2 := by rw [hsq]; ring
    _ = 8 * ((Real.sqrt 39 - 5) / 4 - δ) * (δ + (5 + Real.sqrt 39) / 4) := by ring

/-- Average work vanishes at `δ = symDeltaCrit02` when `θ = 1 / 5, ν₁ = 1, ν₂ = 2`. -/
theorem avgW_sym_eq_zero_at_crit02 (β : ℝ) :
    avgW β 1 2 symDeltaCrit02 symDeltaCrit02 (1 / 5) = 0 := by
  rw [avgW_sym_theta02_eq, quad02_at_crit, mul_zero, zero_mul]

/-- Average work vanishes at `δ = symDeltaCrit07` when `θ = 7 / 10, ν₁ = 1, ν₂ = 2`. -/
theorem avgW_sym_eq_zero_at_crit07 (β : ℝ) :
    avgW β 1 2 symDeltaCrit07 symDeltaCrit07 (7 / 10) = 0 := by
  rw [avgW_sym_theta07_eq, quad07_at_crit, mul_zero, zero_mul]

/-- Sharp positive-work threshold for `θ = 1 / 5, ν₁ = 1, ν₂ = 2, β > 0` for all `δ ≤ 1`. -/
theorem avgW_sym_pos_iff_theta_02_of_le_one {β δ : ℝ}
    (hδ1 : δ ≤ 1) (hβ : 0 < β) :
    0 < avgW β 1 2 δ δ (1 / 5) ↔ δ < symDeltaCrit02 := by
  rw [avgW_sym_theta02_eq, quad02_factor]
  have ht : 0 < Real.tanh β := tanh_pos' hβ
  have hsqrt : (4 : ℝ) < Real.sqrt 19 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hroot : 0 < (5 + Real.sqrt 19) / 6 - δ := by linarith
  have hfac : 0 < (2 / 5) * (6 * ((5 + Real.sqrt 19) / 6 - δ)) * Real.tanh β := by positivity
  have hid :
      (2 / 5) * (6 * (symDeltaCrit02 - δ) * ((5 + Real.sqrt 19) / 6 - δ)) * Real.tanh β =
        (symDeltaCrit02 - δ) * ((2 / 5) * (6 * ((5 + Real.sqrt 19) / 6 - δ)) * Real.tanh β) := by
    ring
  rw [hid, mul_pos_iff_of_pos_right hfac, sub_pos]

/-- Positive-work threshold for `θ = 1 / 5, ν₁ = 1, ν₂ = 2, β > 0` on `0 ≤ δ ≤ 1`:
`0 < avgW β 1 2 δ δ (1 / 5) ↔ δ < symDeltaCrit02`. -/
theorem avgW_sym_pos_iff_theta_02 {β δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hβ : 0 < β) :
    0 < avgW β 1 2 δ δ (1 / 5) ↔ δ < symDeltaCrit02 :=
  avgW_sym_pos_iff_theta_02_of_le_one hδ.2 hβ

/-- Sharp positive-work threshold for `θ = 7 / 10, ν₁ = 1, ν₂ = 2, β > 0` for all `0 ≤ δ`. -/
theorem avgW_sym_pos_iff_theta_07_of_nonneg {β δ : ℝ}
    (hδ0 : 0 ≤ δ) (hβ : 0 < β) :
    0 < avgW β 1 2 δ δ (7 / 10) ↔ δ < symDeltaCrit07 := by
  rw [avgW_sym_theta07_eq]
  have hneg : -(1 / 5 : ℝ) * (8 * δ ^ 2 + 20 * δ - 7) * Real.tanh β =
      (1 / 5) * (-(8 * δ ^ 2 + 20 * δ - 7)) * Real.tanh β := by ring
  rw [hneg, quad07_factor]
  have ht : 0 < Real.tanh β := tanh_pos' hβ
  have hsqrt : 0 < Real.sqrt 39 := Real.sqrt_pos.mpr (by norm_num)
  have hroot : 0 < δ + (5 + Real.sqrt 39) / 4 := by positivity
  have hfac : 0 < (1 / 5) * (8 * (δ + (5 + Real.sqrt 39) / 4)) * Real.tanh β := by positivity
  have hid :
      (1 / 5) * (8 * (symDeltaCrit07 - δ) * (δ + (5 + Real.sqrt 39) / 4)) * Real.tanh β =
        (symDeltaCrit07 - δ) * ((1 / 5) * (8 * (δ + (5 + Real.sqrt 39) / 4)) * Real.tanh β) := by
    ring
  rw [hid, mul_pos_iff_of_pos_right hfac, sub_pos]

/-- Positive-work threshold for `θ = 7 / 10, ν₁ = 1, ν₂ = 2, β > 0` on `0 ≤ δ ≤ 1`:
`0 < avgW β 1 2 δ δ (7 / 10) ↔ δ < symDeltaCrit07`. -/
theorem avgW_sym_pos_iff_theta_07 {β δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hβ : 0 < β) :
    0 < avgW β 1 2 δ δ (7 / 10) ↔ δ < symDeltaCrit07 :=
  avgW_sym_pos_iff_theta_07_of_nonneg hδ.1 hβ

/-! ### 4. Variance comparison, RF symmetries, RF reversal, and divergence at `δ_c` -/

/-- Exact Bernstein sum-of-squares decomposition of
`varW β 1 2 δ δ (7 / 10) - varW β 1 2 δ δ (1 / 5) - 1 / 5` on `[0, 1]`. -/
theorem varW_theta07_sub_theta02_bernstein (β δ : ℝ) :
    varW β 1 2 δ δ (7 / 10) - varW β 1 2 δ δ (1 / 5) - 1 / 5 =
      (1 - Real.tanh β ^ 2) * (9 / 5 + 8 * δ + 8 * δ ^ 2) +
        Real.tanh β ^ 2 *
          (16 * δ * (1 - δ) ^ 3 + (312 / 5) * δ ^ 2 * (1 - δ) ^ 2 +
            (224 / 5) * δ ^ 3 * (1 - δ) + (8 / 5) * δ ^ 4) := by
  rw [varW_def, varW_def]
  simp only [mul_one]
  generalize Real.tanh β = t
  ring

/-- Uniform variance ordering (`.tex:611`, `AVSK0.20.7.pdf`): for ALL `0 ≤ δ ≤ 1` and ALL `β : ℝ`,
`varW(θ = 0.7) - varW(θ = 0.2) ≥ 1 / 5`, hence `varW(θ = 0.2) < varW(θ = 0.7)`. -/
theorem varW_theta07_gt_theta02 {β δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 / 5 ≤ varW β 1 2 δ δ (7 / 10) - varW β 1 2 δ δ (1 / 5) ∧
      varW β 1 2 δ δ (1 / 5) < varW β 1 2 δ δ (7 / 10) := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have ht2_0 : 0 ≤ Real.tanh β ^ 2 := sq_nonneg _
  have ht2_lt : Real.tanh β ^ 2 < 1 := tanh_sq_lt_one' β
  have h1t2 : 0 < 1 - Real.tanh β ^ 2 := sub_pos.mpr ht2_lt
  have hpoly0 : 0 < 9 / 5 + 8 * δ + 8 * δ ^ 2 := by positivity
  have hpoly1 :
      0 ≤ 16 * δ * (1 - δ) ^ 3 + (312 / 5) * δ ^ 2 * (1 - δ) ^ 2 +
        (224 / 5) * δ ^ 3 * (1 - δ) + (8 / 5) * δ ^ 4 := by positivity
  have hdiff := varW_theta07_sub_theta02_bernstein β δ
  have hstrict : 0 < varW β 1 2 δ δ (7 / 10) - varW β 1 2 δ δ (1 / 5) - 1 / 5 := by
    rw [hdiff]
    exact add_pos_of_pos_of_nonneg (mul_pos h1t2 hpoly0) (mul_nonneg ht2_0 hpoly1)
  exact ⟨by linarith, by linarith⟩

/-- Invariance of work variance `varW` under inverse-temperature sign reversal `β ↦ -β`. -/
theorem varW_neg_beta (β ν₁ ν₂ δ ζ θ : ℝ) :
    varW (-β) ν₁ ν₂ δ ζ θ = varW β ν₁ ν₂ δ ζ θ := by
  rw [varW_def, varW_def, neg_mul, tanh_neg_eq', neg_sq]

/-- Invariance of the relative fluctuation of work `varW / avgW ^ 2` under `β ↦ -β`
(`.tex:614`). -/
theorem rfW_neg_beta (β ν₁ ν₂ δ ζ θ : ℝ) :
    varW (-β) ν₁ ν₂ δ ζ θ / avgW (-β) ν₁ ν₂ δ ζ θ ^ 2 =
      varW β ν₁ ν₂ δ ζ θ / avgW β ν₁ ν₂ δ ζ θ ^ 2 := by
  rw [varW_neg_beta, (neg_beta_flip β ν₁ ν₂ δ ζ θ).2.2, neg_sq]

/-- Closed-form relative fluctuation at `δ = ζ = 0`: `(1 - θ tanh²(βν₁)) / (θ tanh²(βν₁))`. -/
theorem rfW_sym_zero_eq {β ν₁ ν₂ θ : ℝ} (h0 : avgW β ν₁ ν₂ 0 0 θ ≠ 0) :
    varW β ν₁ ν₂ 0 0 θ / avgW β ν₁ ν₂ 0 0 θ ^ 2 =
      (1 - θ * Real.tanh (β * ν₁) ^ 2) / (θ * Real.tanh (β * ν₁) ^ 2) := by
  have h0' := h0
  rw [avgW_def] at h0
  have hθ : θ ≠ 0 := fun h ↦ h0 (by simp [h])
  have ht : Real.tanh (β * ν₁) ≠ 0 := fun h ↦ h0 (by simp [h])
  have hden1 : avgW β ν₁ ν₂ 0 0 θ ^ 2 ≠ 0 := pow_ne_zero 2 h0'
  have hden2 : θ * Real.tanh (β * ν₁) ^ 2 ≠ 0 := mul_ne_zero hθ (pow_ne_zero 2 ht)
  rw [div_eq_div_iff hden1 hden2, varW_def, avgW_def]
  generalize Real.tanh (β * ν₁) = t at *
  ring

/-- Closed-form relative fluctuation at `δ = ζ = 1`: `(1 - θ tanh²(βν₁)) / (θ tanh²(βν₁))`. -/
theorem rfW_sym_one_eq {β ν₁ ν₂ θ : ℝ} (h1 : avgW β ν₁ ν₂ 1 1 θ ≠ 0) :
    varW β ν₁ ν₂ 1 1 θ / avgW β ν₁ ν₂ 1 1 θ ^ 2 =
      (1 - θ * Real.tanh (β * ν₁) ^ 2) / (θ * Real.tanh (β * ν₁) ^ 2) := by
  have h1' := h1
  rw [avgW_def] at h1
  have hθ : θ ≠ 0 := fun h ↦ h1 (by rw [h]; ring_nf)
  have ht : Real.tanh (β * ν₁) ≠ 0 := fun h ↦ h1 (by simp [h])
  have hden1 : avgW β ν₁ ν₂ 1 1 θ ^ 2 ≠ 0 := pow_ne_zero 2 h1'
  have hden2 : θ * Real.tanh (β * ν₁) ^ 2 ≠ 0 := mul_ne_zero hθ (pow_ne_zero 2 ht)
  rw [div_eq_div_iff hden1 hden2, varW_def, avgW_def]
  generalize Real.tanh (β * ν₁) = t at *
  ring

/-- Endpoint RF equality `RF(δ = ζ = 0) = RF(δ = ζ = 1)` (`.tex:614`): both equal
`(1 - θ tanh²(βν₁)) / (θ tanh²(βν₁))`, independent of `ν₂` whenever `avgW(0,0) ≠ 0` and
`avgW(1,1) ≠ 0`. -/
theorem rfW_sym_zero_eq_one {β ν₁ ν₂ θ : ℝ}
    (h0 : avgW β ν₁ ν₂ 0 0 θ ≠ 0) (h1 : avgW β ν₁ ν₂ 1 1 θ ≠ 0) :
    varW β ν₁ ν₂ 0 0 θ / avgW β ν₁ ν₂ 0 0 θ ^ 2 =
        varW β ν₁ ν₂ 1 1 θ / avgW β ν₁ ν₂ 1 1 θ ^ 2 ∧
      varW β ν₁ ν₂ 0 0 θ / avgW β ν₁ ν₂ 0 0 θ ^ 2 =
        (1 - θ * Real.tanh (β * ν₁) ^ 2) / (θ * Real.tanh (β * ν₁) ^ 2) := by
  have hz := rfW_sym_zero_eq h0
  have ho := rfW_sym_one_eq h1
  exact ⟨hz.trans ho.symm, hz⟩

/-- Explicit-parameter version of `rfW_sym_zero_eq_one` for `θ ≠ 0`, `β * ν₁ ≠ 0`, `ν₁ ≠ ν₂`,
and `ν₁ + ν₂ ≠ 0`. -/
theorem rfW_sym_zero_eq_one_of_ne {β ν₁ ν₂ θ : ℝ}
    (hθ : θ ≠ 0) (hβν : β * ν₁ ≠ 0) (hνne : ν₁ ≠ ν₂) (hνsum : ν₁ + ν₂ ≠ 0) :
    varW β ν₁ ν₂ 0 0 θ / avgW β ν₁ ν₂ 0 0 θ ^ 2 =
        varW β ν₁ ν₂ 1 1 θ / avgW β ν₁ ν₂ 1 1 θ ^ 2 ∧
      varW β ν₁ ν₂ 0 0 θ / avgW β ν₁ ν₂ 0 0 θ ^ 2 =
        (1 - θ * Real.tanh (β * ν₁) ^ 2) / (θ * Real.tanh (β * ν₁) ^ 2) := by
  have ht : Real.tanh (β * ν₁) ≠ 0 := tanh_ne_zero' hβν
  have h0 : avgW β ν₁ ν₂ 0 0 θ ≠ 0 := by
    rw [avgW_def]
    have heq : 2 * ((1 - 2 * (0 : ℝ)) * θ * ν₂ -
        (θ + (1 - 2 * θ) * (0 + 0 - 2 * 0 * 0)) * ν₁) * Real.tanh (β * ν₁) =
        2 * θ * (ν₂ - ν₁) * Real.tanh (β * ν₁) := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hθ) (sub_ne_zero.mpr hνne.symm)) ht
  have h1 : avgW β ν₁ ν₂ 1 1 θ ≠ 0 := by
    rw [avgW_def]
    have heq : 2 * ((1 - 2 * (1 : ℝ)) * θ * ν₂ -
        (θ + (1 - 2 * θ) * (1 + 1 - 2 * 1 * 1)) * ν₁) * Real.tanh (β * ν₁) =
        -2 * θ * (ν₁ + ν₂) * Real.tanh (β * ν₁) := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hθ) hνsum) ht
  exact rfW_sym_zero_eq_one h0 h1

private lemma rfW_sym_12_eq_general {β δ θ : ℝ} (hβ : β ≠ 0)
    (ha : 2 * ((1 - 2 * δ) * θ * 2 - (θ + (1 - 2 * θ) * (2 * δ - 2 * δ ^ 2))) ≠ 0) :
    varW β 1 2 δ δ θ / avgW β 1 2 δ δ θ ^ 2 =
      (4 * (2 * δ - 2 * δ ^ 2 + θ * (1 - 2 * δ) ^ 2) + 16 * θ * (2 * δ - 1) + 16 * θ) /
        ((2 * ((1 - 2 * δ) * θ * 2 - (θ + (1 - 2 * θ) * (2 * δ - 2 * δ ^ 2)))) ^ 2 *
          Real.tanh β ^ 2) - 1 := by
  have ht : Real.tanh β ≠ 0 := tanh_ne_zero' hβ
  have hden1 : avgW β 1 2 δ δ θ ^ 2 ≠ 0 := by
    simp only [avgW_def, mul_one]
    have h1 : 2 * ((1 - 2 * δ) * θ * 2 - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ))) *
        Real.tanh β =
        2 * ((1 - 2 * δ) * θ * 2 - (θ + (1 - 2 * θ) * (2 * δ - 2 * δ ^ 2))) *
          Real.tanh β := by ring
    rw [h1]
    exact pow_ne_zero 2 (mul_ne_zero ha ht)
  have hden2 :
      (2 * ((1 - 2 * δ) * θ * 2 - (θ + (1 - 2 * θ) * (2 * δ - 2 * δ ^ 2)))) ^ 2 *
        Real.tanh β ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 ht)
  rw [eq_sub_iff_add_eq, div_add_one hden1, div_eq_div_iff hden1 hden2, varW_def, avgW_def]
  simp only [mul_one]
  generalize Real.tanh β = t
  ring

private lemma rfW_sym_12_sub_general {β δ θ₁ θ₂ : ℝ} (hβ : β ≠ 0)
    (ha1 : 2 * ((1 - 2 * δ) * θ₁ * 2 - (θ₁ + (1 - 2 * θ₁) * (2 * δ - 2 * δ ^ 2))) ≠ 0)
    (ha2 : 2 * ((1 - 2 * δ) * θ₂ * 2 - (θ₂ + (1 - 2 * θ₂) * (2 * δ - 2 * δ ^ 2))) ≠ 0) :
    varW β 1 2 δ δ θ₁ / avgW β 1 2 δ δ θ₁ ^ 2 -
        varW β 1 2 δ δ θ₂ / avgW β 1 2 δ δ θ₂ ^ 2 =
      ((4 * (2 * δ - 2 * δ ^ 2 + θ₁ * (1 - 2 * δ) ^ 2) + 16 * θ₁ * (2 * δ - 1) + 16 * θ₁) /
          (2 * ((1 - 2 * δ) * θ₁ * 2 - (θ₁ + (1 - 2 * θ₁) * (2 * δ - 2 * δ ^ 2)))) ^ 2 -
        (4 * (2 * δ - 2 * δ ^ 2 + θ₂ * (1 - 2 * δ) ^ 2) + 16 * θ₂ * (2 * δ - 1) + 16 * θ₂) /
          (2 * ((1 - 2 * δ) * θ₂ * 2 - (θ₂ + (1 - 2 * θ₂) * (2 * δ - 2 * δ ^ 2)))) ^ 2) /
        Real.tanh β ^ 2 := by
  rw [rfW_sym_12_eq_general hβ ha1, rfW_sym_12_eq_general hβ ha2,
    sub_sub_sub_cancel_right, ← div_div, ← div_div, ← sub_div]

/-- Algebraic RF difference identity at `δ = 0`: the `-1` terms cancel, leaving
`(25 / 7) / tanh(β)²`. -/
theorem rfW_theta02_sub_theta07_at_zero {β : ℝ} (hβ : β ≠ 0) :
    varW β 1 2 0 0 (1 / 5) / avgW β 1 2 0 0 (1 / 5) ^ 2 -
        varW β 1 2 0 0 (7 / 10) / avgW β 1 2 0 0 (7 / 10) ^ 2 =
      (25 / 7 : ℝ) / Real.tanh β ^ 2 := by
  rw [rfW_sym_12_sub_general hβ (by norm_num) (by norm_num)]
  norm_num

/-- Algebraic RF difference identity at `δ = 1 / 20`: the `-1` terms cancel, leaving
`(337000 / 10609 - 235500 / 89401) / tanh(β)²`. -/
theorem rfW_theta02_sub_theta07_at_one_twentieth {β : ℝ} (hβ : β ≠ 0) :
    varW β 1 2 (1 / 20) (1 / 20) (1 / 5) / avgW β 1 2 (1 / 20) (1 / 20) (1 / 5) ^ 2 -
        varW β 1 2 (1 / 20) (1 / 20) (7 / 10) / avgW β 1 2 (1 / 20) (1 / 20) (7 / 10) ^ 2 =
      ((337000 / 10609 - 235500 / 89401 : ℝ)) / Real.tanh β ^ 2 := by
  rw [rfW_sym_12_sub_general hβ (by norm_num) (by norm_num)]
  norm_num

/-- Algebraic RF difference identity at `δ = 1 / 4` (inside `(symDeltaCrit02, symDeltaCrit07)`):
the `-1` terms cancel, reversing the sign to `(1900 / 27) / tanh(β)²`. -/
theorem rfW_theta07_sub_theta02_at_quarter {β : ℝ} (hβ : β ≠ 0) :
    varW β 1 2 (1 / 4) (1 / 4) (7 / 10) / avgW β 1 2 (1 / 4) (1 / 4) (7 / 10) ^ 2 -
        varW β 1 2 (1 / 4) (1 / 4) (1 / 5) / avgW β 1 2 (1 / 4) (1 / 4) (1 / 5) ^ 2 =
      (1900 / 27 : ℝ) / Real.tanh β ^ 2 := by
  rw [rfW_sym_12_sub_general hβ (by norm_num) (by norm_num)]
  norm_num

/-- Algebraic RF difference identity at `δ = 3 / 20` (inside `(symDeltaCrit02, symDeltaCrit07)`):
the `-1` terms cancel, leaving `(593000 / 5329 - 359500 / 36481) / tanh(β)²`. -/
theorem rfW_theta02_sub_theta07_at_three_twentieths {β : ℝ} (hβ : β ≠ 0) :
    varW β 1 2 (3 / 20) (3 / 20) (1 / 5) / avgW β 1 2 (3 / 20) (3 / 20) (1 / 5) ^ 2 -
        varW β 1 2 (3 / 20) (3 / 20) (7 / 10) / avgW β 1 2 (3 / 20) (3 / 20) (7 / 10) ^ 2 =
      ((593000 / 5329 - 359500 / 36481 : ℝ)) / Real.tanh β ^ 2 := by
  rw [rfW_sym_12_sub_general hβ (by norm_num) (by norm_num)]
  norm_num

/-- Relative-fluctuation comparison and order reversal between `θ = 0.7` and `θ = 0.2`
(Figure 6(b) `AVSK0.20.7.pdf`, `.tex:611–614`), holding uniformly for ALL `β ≠ 0`:
* On the entire positive-work interval `[0, symDeltaCrit02)` for `θ = 0.2`,
  `RF(θ = 0.7) < RF(θ = 0.2)`.
* Inside `(symDeltaCrit02, symDeltaCrit07)`, both orderings occur:
  `RF(θ = 0.7) < RF(θ = 0.2)` at `δ = 3 / 20` and `RF(θ = 0.2) < RF(θ = 0.7)` at `δ = 1 / 4`. -/
theorem rfW_theta07_vs_theta02 {β : ℝ} (hβ : β ≠ 0) :
    (∀ δ : ℝ, 0 ≤ δ → δ < symDeltaCrit02 →
      varW β 1 2 δ δ (7 / 10) / avgW β 1 2 δ δ (7 / 10) ^ 2 <
        varW β 1 2 δ δ (1 / 5) / avgW β 1 2 δ δ (1 / 5) ^ 2) ∧
    (symDeltaCrit02 < 3 / 20 ∧ 3 / 20 < symDeltaCrit07 ∧
      varW β 1 2 (3 / 20) (3 / 20) (7 / 10) / avgW β 1 2 (3 / 20) (3 / 20) (7 / 10) ^ 2 <
        varW β 1 2 (3 / 20) (3 / 20) (1 / 5) / avgW β 1 2 (3 / 20) (3 / 20) (1 / 5) ^ 2) ∧
    (symDeltaCrit02 < 1 / 4 ∧ 1 / 4 < symDeltaCrit07 ∧
      varW β 1 2 (1 / 4) (1 / 4) (1 / 5) / avgW β 1 2 (1 / 4) (1 / 4) (1 / 5) ^ 2 <
        varW β 1 2 (1 / 4) (1 / 4) (7 / 10) / avgW β 1 2 (1 / 4) (1 / 4) (7 / 10) ^ 2) := by
  have ht2 : 0 < Real.tanh β ^ 2 := sq_pos_of_ne_zero (tanh_ne_zero' hβ)
  have ⟨_, h2u⟩ := symDeltaCrit02_bounds
  have ⟨h7l, _⟩ := symDeltaCrit07_bounds
  refine ⟨?_, ⟨by linarith, by linarith, ?_⟩, ⟨by linarith, by linarith, ?_⟩⟩
  · intro δ hδ0 hδc
    have hδ_lt11 : δ < 11 / 100 := by linarith
    have hδ_lt07 : δ < symDeltaCrit07 := hδc.trans symDeltaCrit_ordering.2.1
    have hsqrt19 : (4 : ℝ) < Real.sqrt 19 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hq1_pos : 0 < 6 * δ ^ 2 - 10 * δ + 1 := by
      rw [quad02_factor]
      have h1 : 0 < symDeltaCrit02 - δ := sub_pos.mpr hδc
      have h2 : 0 < (5 + Real.sqrt 19) / 6 - δ := by linarith
      positivity
    have hsqrt39 : 0 < Real.sqrt 39 := Real.sqrt_pos.mpr (by norm_num)
    have hq2_neg : 0 < -(8 * δ ^ 2 + 20 * δ - 7) := by
      rw [quad07_factor]
      have h1 : 0 < symDeltaCrit07 - δ := sub_pos.mpr hδ_lt07
      have h2 : 0 < δ + (5 + Real.sqrt 39) / 4 := by positivity
      positivity
    have hq1 : 6 * δ ^ 2 - 10 * δ + 1 ≠ 0 := hq1_pos.ne'
    have hq2 : 8 * δ ^ 2 + 20 * δ - 7 ≠ 0 := fun h ↦ by linarith
    have ha1_eq :
        2 * ((1 - 2 * δ) * (1 / 5) * 2 - (1 / 5 + (1 - 2 * (1 / 5)) * (2 * δ - 2 * δ ^ 2))) =
          (2 / 5) * (6 * δ ^ 2 - 10 * δ + 1) := by ring
    have ha2_eq :
        2 * ((1 - 2 * δ) * (7 / 10) * 2 - (7 / 10 + (1 - 2 * (7 / 10)) * (2 * δ - 2 * δ ^ 2))) =
          -(1 / 5) * (8 * δ ^ 2 + 20 * δ - 7) := by ring
    have ha1 :
        2 * ((1 - 2 * δ) * (1 / 5) * 2 - (1 / 5 + (1 - 2 * (1 / 5)) * (2 * δ - 2 * δ ^ 2))) ≠
          0 := by rw [ha1_eq]; exact mul_ne_zero (by norm_num) hq1
    have ha2 :
        2 * ((1 - 2 * δ) * (7 / 10) * 2 - (7 / 10 + (1 - 2 * (7 / 10)) * (2 * δ - 2 * δ ^ 2))) ≠
          0 := by rw [ha2_eq]; exact mul_ne_zero (by norm_num) hq2
    have hda1 : ((2 / 5) * (6 * δ ^ 2 - 10 * δ + 1)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by norm_num) hq1)
    have hda2 : (-(1 / 5) * (8 * δ ^ 2 + 20 * δ - 7)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by norm_num) hq2)
    have hden :
        0 < (6 * δ ^ 2 - 10 * δ + 1) ^ 2 * (8 * δ ^ 2 + 20 * δ - 7) ^ 2 *
          Real.tanh β ^ 2 :=
      mul_pos (mul_pos (sq_pos_of_ne_zero hq1) (sq_pos_of_ne_zero hq2)) ht2
    have hdiff :
        varW β 1 2 δ δ (1 / 5) / avgW β 1 2 δ δ (1 / 5) ^ 2 -
            varW β 1 2 δ δ (7 / 10) / avgW β 1 2 δ δ (7 / 10) ^ 2 =
          25 * (2 * δ + 1) *
              (7 + 104 * δ - 926 * δ ^ 2 + 1308 * δ ^ 3 - 208 * δ ^ 4 - 96 * δ ^ 5) /
            ((6 * δ ^ 2 - 10 * δ + 1) ^ 2 * (8 * δ ^ 2 + 20 * δ - 7) ^ 2 *
              Real.tanh β ^ 2) := by
      rw [rfW_sym_12_sub_general hβ ha1 ha2, ha1_eq, ha2_eq,
        div_sub_div _ _ hda1 hda2, div_div,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hda1 hda2) ht2.ne') hden.ne']
      ring
    have hδ2 : δ ^ 2 ≤ 1 / 25 := by nlinarith
    have hδ4 : δ ^ 4 ≤ 1 / 625 := by
      have hsq4 : δ ^ 4 = (δ ^ 2) ^ 2 := by ring
      nlinarith
    have hδ5 : δ ^ 5 ≤ 1 / 625 := by
      have hsq5 : δ ^ 5 = δ ^ 4 * δ := by ring
      nlinarith
    have hpoly : 0 < 7 + 104 * δ - 926 * δ ^ 2 + 1308 * δ ^ 3 - 208 * δ ^ 4 - 96 * δ ^ 5 := by
      have h1 : 0 ≤ δ * (104 - 926 * δ) := mul_nonneg hδ0 (by linarith)
      have h2 : 0 ≤ 1308 * δ ^ 3 := by positivity
      linarith
    have hpos :
        0 < 25 * (2 * δ + 1) *
            (7 + 104 * δ - 926 * δ ^ 2 + 1308 * δ ^ 3 - 208 * δ ^ 4 - 96 * δ ^ 5) /
          ((6 * δ ^ 2 - 10 * δ + 1) ^ 2 * (8 * δ ^ 2 + 20 * δ - 7) ^ 2 *
            Real.tanh β ^ 2) := by
      have hnum :
          0 < 25 * (2 * δ + 1) *
            (7 + 104 * δ - 926 * δ ^ 2 + 1308 * δ ^ 3 - 208 * δ ^ 4 - 96 * δ ^ 5) := by
        positivity
      exact div_pos hnum hden
    linarith
  · have hpos : 0 < ((593000 / 5329 - 359500 / 36481 : ℝ)) / Real.tanh β ^ 2 :=
      div_pos (by norm_num) ht2
    linarith [rfW_theta02_sub_theta07_at_three_twentieths hβ]
  · have hpos : 0 < (1900 / 27 : ℝ) / Real.tanh β ^ 2 := div_pos (by norm_num) ht2
    linarith [rfW_theta07_sub_theta02_at_quarter hβ]

/-- Instantiation of `rfW_theta07_vs_theta02` at the paper's benchmark inverse temperatures
`β = 7 / 10` (`AVSK0.20.7.pdf`), `β = -(7 / 10)` (`.tex:614`), and `β = Real.log 3 / 2`. -/
theorem rfW_theta07_vs_theta02_benchmarks :
    (varW (7 / 10) 1 2 0 0 (7 / 10) / avgW (7 / 10) 1 2 0 0 (7 / 10) ^ 2 <
        varW (7 / 10) 1 2 0 0 (1 / 5) / avgW (7 / 10) 1 2 0 0 (1 / 5) ^ 2 ∧
      varW (7 / 10) 1 2 (1 / 4) (1 / 4) (1 / 5) /
          avgW (7 / 10) 1 2 (1 / 4) (1 / 4) (1 / 5) ^ 2 <
        varW (7 / 10) 1 2 (1 / 4) (1 / 4) (7 / 10) /
          avgW (7 / 10) 1 2 (1 / 4) (1 / 4) (7 / 10) ^ 2) ∧
    (varW (-(7 / 10)) 1 2 0 0 (7 / 10) / avgW (-(7 / 10)) 1 2 0 0 (7 / 10) ^ 2 <
        varW (-(7 / 10)) 1 2 0 0 (1 / 5) / avgW (-(7 / 10)) 1 2 0 0 (1 / 5) ^ 2 ∧
      varW (-(7 / 10)) 1 2 (1 / 4) (1 / 4) (1 / 5) /
          avgW (-(7 / 10)) 1 2 (1 / 4) (1 / 4) (1 / 5) ^ 2 <
        varW (-(7 / 10)) 1 2 (1 / 4) (1 / 4) (7 / 10) /
          avgW (-(7 / 10)) 1 2 (1 / 4) (1 / 4) (7 / 10) ^ 2) ∧
    (varW (Real.log 3 / 2) 1 2 0 0 (7 / 10) / avgW (Real.log 3 / 2) 1 2 0 0 (7 / 10) ^ 2 <
        varW (Real.log 3 / 2) 1 2 0 0 (1 / 5) / avgW (Real.log 3 / 2) 1 2 0 0 (1 / 5) ^ 2 ∧
      varW (Real.log 3 / 2) 1 2 (1 / 4) (1 / 4) (1 / 5) /
          avgW (Real.log 3 / 2) 1 2 (1 / 4) (1 / 4) (1 / 5) ^ 2 <
        varW (Real.log 3 / 2) 1 2 (1 / 4) (1 / 4) (7 / 10) /
          avgW (Real.log 3 / 2) 1 2 (1 / 4) (1 / 4) (7 / 10) ^ 2) := by
  have h1 := rfW_theta07_vs_theta02 (β := 7 / 10) (by norm_num)
  have h2 := rfW_theta07_vs_theta02 (β := -(7 / 10)) (by norm_num)
  have hlog : Real.log 3 / 2 ≠ 0 := by
    have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have h3 := rfW_theta07_vs_theta02 hlog
  exact ⟨⟨h1.1 0 le_rfl symDeltaCrit_ordering.1, h1.2.2.2.2⟩,
    ⟨h2.1 0 le_rfl symDeltaCrit_ordering.1, h2.2.2.2.2⟩,
    ⟨h3.1 0 le_rfl symDeltaCrit_ordering.1, h3.2.2.2.2⟩⟩

/-- At `δ = symDeltaCrit02`, `varW` equals the strictly positive second moment `m₂W(δ_c) > 0`. -/
theorem varW_at_crit02_pos (β : ℝ) :
    0 < varW β 1 2 symDeltaCrit02 symDeltaCrit02 (1 / 5) := by
  have hid :
      varW β 1 2 symDeltaCrit02 symDeltaCrit02 (1 / 5) =
        (4 / 5) * (1 + 14 * symDeltaCrit02 - 6 * symDeltaCrit02 ^ 2) -
          avgW β 1 2 symDeltaCrit02 symDeltaCrit02 (1 / 5) ^ 2 := by
    simp only [varW_def, avgW_def, mul_one]
    generalize Real.tanh β = t
    ring
  rw [hid, avgW_sym_eq_zero_at_crit02, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  have ⟨hlo, _⟩ := symDeltaCrit02_bounds
  have hq : 1 + 14 * symDeltaCrit02 - 6 * symDeltaCrit02 ^ 2 = 2 + 4 * symDeltaCrit02 := by
    linarith [quad02_at_crit]
  rw [hq]
  linarith

/-- At `δ = symDeltaCrit07`, `varW` equals the strictly positive second moment `m₂W(δ_c) > 0`. -/
theorem varW_at_crit07_pos (β : ℝ) :
    0 < varW β 1 2 symDeltaCrit07 symDeltaCrit07 (7 / 10) := by
  have hid :
      varW β 1 2 symDeltaCrit07 symDeltaCrit07 (7 / 10) =
        (2 / 5) * (7 + 48 * symDeltaCrit07 + 8 * symDeltaCrit07 ^ 2) -
          avgW β 1 2 symDeltaCrit07 symDeltaCrit07 (7 / 10) ^ 2 := by
    simp only [varW_def, avgW_def, mul_one]
    generalize Real.tanh β = t
    ring
  rw [hid, avgW_sym_eq_zero_at_crit07, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  have ⟨hlo, _⟩ := symDeltaCrit07_bounds
  have hq : 7 + 48 * symDeltaCrit07 + 8 * symDeltaCrit07 ^ 2 = 14 + 28 * symDeltaCrit07 := by
    linarith [quad07_at_crit]
  rw [hq]
  linarith

/-- Divergence of the work relative fluctuation to `+∞` at `δ_c(0.2) = symDeltaCrit02` for any
`β ≠ 0` (`.tex:611`, `AVSK0.20.7.pdf` panel (b)). -/
theorem rfW_tendsto_atTop_at_crit02 {β : ℝ} (hβ : β ≠ 0) :
    Filter.Tendsto
      (fun δ ↦ varW β 1 2 δ δ (1 / 5) / avgW β 1 2 δ δ (1 / 5) ^ 2)
      (nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ) Filter.atTop := by
  have hcont_v : Continuous (fun δ ↦ varW β 1 2 δ δ (1 / 5)) := by
    simp_rw [varW_def]
    fun_prop
  have hcont_a : Continuous (fun δ ↦ avgW β 1 2 δ δ (1 / 5) ^ 2) := by
    simp_rw [avgW_def]
    fun_prop
  have ht_v : Filter.Tendsto (fun δ ↦ varW β 1 2 δ δ (1 / 5))
      (nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ)
      (nhds (varW β 1 2 symDeltaCrit02 symDeltaCrit02 (1 / 5))) :=
    hcont_v.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht_a0 : Filter.Tendsto (fun δ ↦ avgW β 1 2 δ δ (1 / 5) ^ 2)
      (nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ) (nhds 0) := by
    have h0 : avgW β 1 2 symDeltaCrit02 symDeltaCrit02 (1 / 5) ^ 2 = 0 := by
      rw [avgW_sym_eq_zero_at_crit02, zero_pow (by norm_num : 2 ≠ 0)]
    rw [← h0]
    exact hcont_a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ in nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ,
      avgW β 1 2 δ δ (1 / 5) ^ 2 ∈ Set.Ioi 0 := by
    have hmem_compl : ∀ᶠ δ in nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ,
        δ ≠ symDeltaCrit02 := self_mem_nhdsWithin
    have hmem_lt : ∀ᶠ δ in nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ, δ < 1 := by
      have hlt : symDeltaCrit02 < 1 := by
        linarith [symDeltaCrit_ordering.2.1, symDeltaCrit_ordering.2.2]
      exact nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)
    filter_upwards [hmem_compl, hmem_lt] with δ hne hlt1
    have ht : Real.tanh β ≠ 0 := tanh_ne_zero' hβ
    have hsqrt : (4 : ℝ) < Real.sqrt 19 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hroot : (5 + Real.sqrt 19) / 6 - δ ≠ 0 := by linarith
    have hq : 6 * δ ^ 2 - 10 * δ + 1 ≠ 0 := by
      rw [quad02_factor]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hne))) hroot
    have ha : avgW β 1 2 δ δ (1 / 5) ≠ 0 := by
      rw [avgW_sym_theta02_eq]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hq) ht
    exact sq_pos_of_ne_zero ha
  have ht_a : Filter.Tendsto (fun δ ↦ avgW β 1 2 δ δ (1 / 5) ^ 2)
      (nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_a0, hev⟩
  have ht_inv : Filter.Tendsto (fun δ ↦ (avgW β 1 2 δ δ (1 / 5) ^ 2)⁻¹)
      (nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp ht_a
  simpa [div_eq_mul_inv] using
    Filter.Tendsto.pos_mul_atTop (varW_at_crit02_pos β) ht_v ht_inv

/-- Divergence of the work relative fluctuation to `+∞` at `δ_c(0.7) = symDeltaCrit07` for any
`β ≠ 0` (`.tex:611`, `AVSK0.20.7.pdf` panel (b)). -/
theorem rfW_tendsto_atTop_at_crit07 {β : ℝ} (hβ : β ≠ 0) :
    Filter.Tendsto
      (fun δ ↦ varW β 1 2 δ δ (7 / 10) / avgW β 1 2 δ δ (7 / 10) ^ 2)
      (nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ) Filter.atTop := by
  have hcont_v : Continuous (fun δ ↦ varW β 1 2 δ δ (7 / 10)) := by
    simp_rw [varW_def]
    fun_prop
  have hcont_a : Continuous (fun δ ↦ avgW β 1 2 δ δ (7 / 10) ^ 2) := by
    simp_rw [avgW_def]
    fun_prop
  have ht_v : Filter.Tendsto (fun δ ↦ varW β 1 2 δ δ (7 / 10))
      (nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ)
      (nhds (varW β 1 2 symDeltaCrit07 symDeltaCrit07 (7 / 10))) :=
    hcont_v.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht_a0 : Filter.Tendsto (fun δ ↦ avgW β 1 2 δ δ (7 / 10) ^ 2)
      (nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ) (nhds 0) := by
    have h0 : avgW β 1 2 symDeltaCrit07 symDeltaCrit07 (7 / 10) ^ 2 = 0 := by
      rw [avgW_sym_eq_zero_at_crit07, zero_pow (by norm_num : 2 ≠ 0)]
    rw [← h0]
    exact hcont_a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ in nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ,
      avgW β 1 2 δ δ (7 / 10) ^ 2 ∈ Set.Ioi 0 := by
    have hmem_compl : ∀ᶠ δ in nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ,
        δ ≠ symDeltaCrit07 := self_mem_nhdsWithin
    have hmem_gt : ∀ᶠ δ in nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ, 0 < δ := by
      have hgt : 0 < symDeltaCrit07 := symDeltaCrit_ordering.1.trans symDeltaCrit_ordering.2.1
      exact nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)
    filter_upwards [hmem_compl, hmem_gt] with δ hne hgt0
    have ht : Real.tanh β ≠ 0 := tanh_ne_zero' hβ
    have hsqrt : 0 < Real.sqrt 39 := Real.sqrt_pos.mpr (by norm_num)
    have hroot : δ + (5 + Real.sqrt 39) / 4 ≠ 0 := by positivity
    have hq : -(8 * δ ^ 2 + 20 * δ - 7) ≠ 0 := by
      rw [quad07_factor]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hne))) hroot
    have hq' : 8 * δ ^ 2 + 20 * δ - 7 ≠ 0 := fun h ↦ hq (by simp [h])
    have ha : avgW β 1 2 δ δ (7 / 10) ≠ 0 := by
      rw [avgW_sym_theta07_eq]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hq') ht
    exact sq_pos_of_ne_zero ha
  have ht_a : Filter.Tendsto (fun δ ↦ avgW β 1 2 δ δ (7 / 10) ^ 2)
      (nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_a0, hev⟩
  have ht_inv : Filter.Tendsto (fun δ ↦ (avgW β 1 2 δ δ (7 / 10) ^ 2)⁻¹)
      (nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp ht_a
  simpa [div_eq_mul_inv] using
    Filter.Tendsto.pos_mul_atTop (varW_at_crit07_pos β) ht_v ht_inv

/-- Combined RF divergence theorem at both positive-work thresholds `symDeltaCrit02`
(`θ = 0.2`) and `symDeltaCrit07` (`θ = 0.7`) for all `β ≠ 0`. -/
theorem rfW_tendsto_atTop_at_crit {β : ℝ} (hβ : β ≠ 0) :
    Filter.Tendsto
        (fun δ ↦ varW β 1 2 δ δ (1 / 5) / avgW β 1 2 δ δ (1 / 5) ^ 2)
        (nhdsWithin symDeltaCrit02 {symDeltaCrit02}ᶜ) Filter.atTop ∧
      Filter.Tendsto
        (fun δ ↦ varW β 1 2 δ δ (7 / 10) / avgW β 1 2 δ δ (7 / 10) ^ 2)
        (nhdsWithin symDeltaCrit07 {symDeltaCrit07}ᶜ) Filter.atTop :=
  ⟨rfW_tendsto_atTop_at_crit02 hβ, rfW_tendsto_atTop_at_crit07 hβ⟩

end Papers.arxiv_2305_10285
