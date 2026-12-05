module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny, Mikołaj Sierżęga, "A sharp
   Harnack bound for a nonlocal heat equation", arXiv:2303.08186,
   https://arxiv.org/abs/2303.08186. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny and Mikołaj Sierżęga,
"A sharp Harnack bound for a nonlocal heat equation", arXiv:2303.08186 (v1),
https://arxiv.org/abs/2303.08186. Original paper copyright (c) 2023 Mateusz Dembny,
Mikołaj Sierżęga, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2303_08186/README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeat.Defs

/-!
# Fractional Cauchy–Poisson Kernel Ratio Bounds and Sharp Harnack Multipliers

This module formalizes the kernel-ratio inequalities, critical-point analysis, sharp double-sided
Harnack multipliers, and time-shift monotonicity for the one-dimensional Cauchy–Poisson fractional
heat kernel `cauchyHeatKernel1D` in Mateusz Dembny and Mikołaj Sierżęga, *"A sharp Harnack bound
for a nonlocal heat equation"*, `arXiv:2303.08186v1`:

1. **One-sided fractional kernel ratio inequality**: lower bound on
   `(σ₂ / σ₁) * (k(x₂ - y, σ₂) / k(x₁ - y, σ₁))` for `0 < σ₁ < σ₂`, equivalent rational lower
   bound on `k(x₂ - y, σ₂) / k(x₁ - y, σ₁)`, and characterization of equality (`x₁ = x₂ ∧ y = x₁`,
   confirming strict inequality for all `y : ℝ` whenever `x₁ ≠ x₂`).
2. **Auxiliary fractional inequality**: comparison
   `(α + β + γ) / (α + β - γ) ≥ (α - β - γ) / (α - β + γ)` for `0 ≤ α`, `0 ≤ γ`, and
   `|β| + γ < α`.
3. **Discriminant, constants `C_*`, `C^*`, and globally smooth multipliers `M_*`, `M^*`**:
   `fracHarnackDiscr`, `fracHarnackConstLower`, `fracHarnackConstUpper`,
   `fracHarnackMultiplierLower`, and `fracHarnackMultiplierUpper`, together with reciprocal
   duality, symmetry under `(x₁, σ₁) ↔ (x₂, σ₂)`, rationalization identities
   `(σ₂ / σ₁) * C_* = M_*` and `(σ₂ / σ₁) * C^* = M^*` for `x₁ ≠ x₂`, ordering `C_* ≤ C^*` and
   `M_* ≤ M^*`, and diagonal specializations `min (σ₁ / σ₂) (σ₂ / σ₁)` and
   `max (σ₁ / σ₂) (σ₂ / σ₁)`.
4. **Critical points `x_*`, `x^*` and global kernel-ratio extrema**: `fracHarnackPointLower` and
   `fracHarnackPointUpper`, nonvanishing of `x₂ - x_*` and `x₂ - x^*`, critical-point ratio
   representations of `C_*`, `C^*` and exact attainment of the kernel ratio for `x₁ ≠ x₂`, and
   global pointwise bounds and `sInf`/`sSup` identities for all `x₁, x₂ ∈ ℝ` and `0 < σ₁, σ₂`.
5. **Radical quotient form and shift monotonicity on `[0, min t₁ t₂)`**: radical quotient
   representation `fracHarnackMultiplierUpper_eq_sqrt_add_div_sub`, antitonicity of the shifted
   lower multiplier and monotonicity of the shifted upper multiplier on `Ico 0 (min t₁ t₂)`, and
   `sSup`/`sInf` evaluations over `Ioo 0 (min t₁ t₂)`.

## Main declarations

* `Papers.arxiv_2303_08186.cauchyHeatKernel1D_ratio_ge`,
  `Papers.arxiv_2303_08186.cauchyHeatKernel1D_ratio_ge_inv_one_add`,
  `Papers.arxiv_2303_08186.cauchyHeatKernel1D_ratio_eq_iff`
* `Papers.arxiv_2303_08186.div_add_add_ge_div_sub_sub`
* `Papers.arxiv_2303_08186.fracHarnackDiscr`,
  `Papers.arxiv_2303_08186.fracHarnackConstLower`,
  `Papers.arxiv_2303_08186.fracHarnackConstUpper`,
  `Papers.arxiv_2303_08186.fracHarnackMultiplierLower`,
  `Papers.arxiv_2303_08186.fracHarnackMultiplierUpper`
* `Papers.arxiv_2303_08186.mul_fracHarnackConstLower_eq`,
  `Papers.arxiv_2303_08186.mul_fracHarnackConstUpper_eq`,
  `Papers.arxiv_2303_08186.fracHarnackConstLower_le_constUpper`,
  `Papers.arxiv_2303_08186.fracHarnackMultiplierLower_le_upper`
* `Papers.arxiv_2303_08186.fracHarnackPointLower`,
  `Papers.arxiv_2303_08186.fracHarnackPointUpper`,
  `Papers.arxiv_2303_08186.fracHarnackConstLower_eq_point_ratio`,
  `Papers.arxiv_2303_08186.fracHarnackConstUpper_eq_point_ratio`,
  `Papers.arxiv_2303_08186.cauchyHeatKernel1D_ratio_pointLower`,
  `Papers.arxiv_2303_08186.cauchyHeatKernel1D_ratio_pointUpper`
* `Papers.arxiv_2303_08186.fracHarnackMultiplierLower_le_cauchyHeatKernel1D_ratio`,
  `Papers.arxiv_2303_08186.cauchyHeatKernel1D_ratio_le_fracHarnackMultiplierUpper`,
  `Papers.arxiv_2303_08186.csInf_cauchyHeatKernel1D_ratio`,
  `Papers.arxiv_2303_08186.csSup_cauchyHeatKernel1D_ratio`
* `Papers.arxiv_2303_08186.fracHarnackMultiplierUpper_eq_sqrt_add_div_sub`,
  `Papers.arxiv_2303_08186.antitoneOn_fracHarnackMultiplierLower_shift`,
  `Papers.arxiv_2303_08186.monotoneOn_fracHarnackMultiplierUpper_shift`,
  `Papers.arxiv_2303_08186.csSup_fracHarnackMultiplierLower_Ioo`,
  `Papers.arxiv_2303_08186.csInf_fracHarnackMultiplierUpper_Ioo`

## Source correspondence

* Section 2 (`main.tex`, `arXiv:2303.08186v1`, lines 329–363, 388): `\label{bound}`,
  `cauchyHeatKernel1D_ratio_ge`, `cauchyHeatKernel1D_ratio_ge_inv_one_add`,
  `cauchyHeatKernel1D_ratio_eq_iff`, `cauchyHeatKernel1D_ratio_gt_of_ne`.
* Section 2 (`main.tex`, `arXiv:2303.08186v1`, lines 404–429, 446–613): `\label{FLY}`,
  `div_add_add_ge_div_sub_sub`, `fracHarnackDiscr`,
  `fracHarnackConstLower`, `fracHarnackConstUpper`, `fracHarnackMultiplierLower`,
  `fracHarnackMultiplierUpper`, `fracHarnackPointLower`, `fracHarnackPointUpper`,
  `fracHarnackMultiplierLower_le_cauchyHeatKernel1D_ratio`,
  `cauchyHeatKernel1D_ratio_le_fracHarnackMultiplierUpper`, `csInf_cauchyHeatKernel1D_ratio`,
  `csSup_cauchyHeatKernel1D_ratio`, `fracHarnackMultiplierUpper_eq_sqrt_add_div_sub`,
  `antitoneOn_fracHarnackMultiplierLower_shift`, `monotoneOn_fracHarnackMultiplierUpper_shift`,
  `csSup_fracHarnackMultiplierLower_Ioo`, `csInf_fracHarnackMultiplierUpper_Ioo`.

## Formalization Notes

* **Temporal prefactor in lines 408, 427, 459, 548, 602, and 606 (`arXiv:2303.08186v1`)**: On
  line 471, the kernel ratio is written as
  `k(x₂ - y, t₂ - τ) / k(x₁ - y, t₁ - τ) =`
  `((t₁ - τ) / (t₂ - τ)) * ((1 + |ω - ρ|²) / (1 + |ω + ρ|²))`,
  and on line 536 at a critical point `ŷ(τ) ∈ {x_*(τ), x^*(τ)}`,
  `(1 + |ω - ρ|²) / (1 + |ω + ρ|²) = ((t₂ - τ)² / (t₁ - τ)²) * ((x₁ - ŷ(τ)) / (x₂ - ŷ(τ)))`.
  Multiplying these two identities yields
  `((t₂ - τ) / (t₁ - τ)) * ((x₁ - ŷ(τ)) / (x₂ - ŷ(τ)))`, whereas line 548 writes the inverted
  prefactor `(t₁ - τ) / (t₂ - τ)`, propagating `t₁ / t₂` in place of `t₂ / t₁` to lines 408,
  427, 459, 602, and 606 (`cauchyHeatKernel1D_ratio_pointUpper_gt_inv_mul` verifies that for
  every `x₁ ≠ x₂` and `0 < σ₁ < σ₂`, the critical-point kernel ratio exceeds
  `(σ₁ / σ₂) * C^*`). All statements here use the repaired prefactor `σ₂ / σ₁` (`t₂ / t₁`).
* **Coincident spatial points `x₁ = x₂` (lines 412–415 and 522–525, `arXiv:2303.08186v1`)**:
  When `x₁ = x₂`, the unrationalized expressions `C_*` (for `t₂ ≥ t₁`) and `C^*` (for `t₂ ≤ t₁`)
  have `0 / 0` form, and when `t₁ ≠ t₂` the ratio `y ↦ k(x₁ - y, t₂ - τ) / k(x₁ - y, t₁ - τ)`
  varies between `(t₁ - τ) / (t₂ - τ)` at `y = x₁` and `(t₂ - τ) / (t₁ - τ)` as `|y| → ∞`, rather
  than remaining constant at `(t₁ - τ) / (t₂ - τ)` as noted on line 524. Rationalizing
  `(σ₂ / σ₁) * C_*` and `(σ₂ / σ₁) * C^*` gives `fracHarnackMultiplierLower` and
  `fracHarnackMultiplierUpper`, which extend smoothly across `x₁ = x₂` with values
  `min (σ₁ / σ₂) (σ₂ / σ₁)` and `max (σ₁ / σ₂) (σ₂ / σ₁)` and equal the exact spatial `sInf` and
  `sSup` of the kernel ratio for all `x₁, x₂ ∈ ℝ` and `0 < σ₁, σ₂`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08186

open PaperLib.PDE

open Filter Set
open scoped Topology

/-! ### 1. One-sided fractional kernel ratio inequality -/

section OneSidedRatioInequality

/-- Algebraic quotient form of the Cauchy–Poisson kernel ratio for `σ₁ ≠ 0` and `σ₂ ≠ 0`. -/
theorem cauchyHeatKernel1D_ratio_eq {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (x₁ x₂ y : ℝ) :
    cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁ =
      (σ₂ / σ₁) * ((σ₁ ^ 2 + (x₁ - y) ^ 2) / (σ₂ ^ 2 + (x₂ - y) ^ 2)) := by
  have hden₁ : σ₁ ^ 2 + (x₁ - y) ^ 2 ≠ 0 := by positivity
  have hden₂ : σ₂ ^ 2 + (x₂ - y) ^ 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [cauchyHeatKernel1D_eq_div hσ₂, cauchyHeatKernel1D_eq_div hσ₁]
  field_simp

private lemma pi_mul_cauchyHeatKernel1D_eq {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    Real.pi * σ * cauchyHeatKernel1D z σ = 1 / (1 + |z| ^ 2 / σ ^ 2) := by
  rw [cauchyHeatKernel1D_def, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero Real.pi_ne_zero hσ),
    one_mul, one_div]

private lemma one_sided_ratio_num_eq (σ₁ σ₂ x₁ x₂ y : ℝ) :
    σ₂ ^ 2 * (σ₁ ^ 2 + (x₁ - y) ^ 2) * ((σ₂ - σ₁) ^ 2 + (x₂ - x₁) ^ 2) -
        σ₁ ^ 2 * (σ₂ ^ 2 + (x₂ - y) ^ 2) * (σ₂ - σ₁) ^ 2 =
      ((σ₂ - σ₁) ^ 2 * (x₁ - y) - σ₁ ^ 2 * (x₂ - x₁)) ^ 2 +
        2 * σ₁ * (σ₂ - σ₁) ^ 3 * (x₁ - y) ^ 2 +
        2 * σ₁ ^ 3 * (σ₂ - σ₁) * (x₂ - x₁) ^ 2 +
        σ₂ ^ 2 * (x₂ - x₁) ^ 2 * (x₁ - y) ^ 2 := by ring

private lemma scaled_cauchyHeatKernel1D_ratio_eq {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (x₁ x₂ y : ℝ) :
    (σ₂ / σ₁) * (cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁) =
      (σ₂ ^ 2 * (σ₁ ^ 2 + (x₁ - y) ^ 2)) / (σ₁ ^ 2 * (σ₂ ^ 2 + (x₂ - y) ^ 2)) := by
  rw [cauchyHeatKernel1D_ratio_eq hσ₁ hσ₂]
  field_simp [hσ₁]

/-- **One-sided fractional Cauchy–Poisson kernel ratio inequality** for `0 < σ₁ < σ₂`:
`(σ₂ / σ₁) * (k(x₂ - y, σ₂) / k(x₁ - y, σ₁)) ≥ π * (σ₂ - σ₁) * k(x₂ - x₁, σ₂ - σ₁)`. -/
theorem cauchyHeatKernel1D_ratio_ge {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (x₁ x₂ y : ℝ) :
    (σ₂ / σ₁) * (cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁) ≥
      Real.pi * (σ₂ - σ₁) * cauchyHeatKernel1D (x₂ - x₁) (σ₂ - σ₁) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hdiff : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [scaled_cauchyHeatKernel1D_ratio_eq hσ₁.ne' hσ₂.ne', cauchyHeatKernel1D_eq_div hdiff.ne',
    show Real.pi * (σ₂ - σ₁) * ((σ₂ - σ₁) / (Real.pi * ((σ₂ - σ₁) ^ 2 + (x₂ - x₁) ^ 2))) =
      (σ₂ - σ₁) ^ 2 / ((σ₂ - σ₁) ^ 2 + (x₂ - x₁) ^ 2) by field_simp,
    ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnn :
      0 ≤ ((σ₂ - σ₁) ^ 2 * (x₁ - y) - σ₁ ^ 2 * (x₂ - x₁)) ^ 2 +
        2 * σ₁ * (σ₂ - σ₁) ^ 3 * (x₁ - y) ^ 2 + 2 * σ₁ ^ 3 * (σ₂ - σ₁) * (x₂ - x₁) ^ 2 +
        σ₂ ^ 2 * (x₂ - x₁) ^ 2 * (x₁ - y) ^ 2 := by positivity
  linarith [one_sided_ratio_num_eq σ₁ σ₂ x₁ x₂ y]

/-- **One-sided fractional Cauchy–Poisson kernel ratio inequality (rational form)** for
`0 < σ₁ < σ₂`:
`k(x₂ - y, σ₂) / k(x₁ - y, σ₁) ≥ (σ₁ / σ₂) * (1 / (1 + |x₂ - x₁|² / (σ₂ - σ₁)²))`. -/
theorem cauchyHeatKernel1D_ratio_ge_inv_one_add {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (x₁ x₂ y : ℝ) :
    cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁ ≥
      (σ₁ / σ₂) * (1 / (1 + |x₂ - x₁| ^ 2 / (σ₂ - σ₁) ^ 2)) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hrat := cauchyHeatKernel1D_ratio_ge hσ₁ hσ x₁ x₂ y
  rw [pi_mul_cauchyHeatKernel1D_eq (sub_pos.mpr hσ).ne'] at hrat
  have hmul := mul_le_mul_of_nonneg_left hrat.le (div_nonneg hσ₁.le hσ₂.le)
  have hcancel : (σ₁ / σ₂) * (σ₂ / σ₁) = 1 := by field_simp [hσ₁.ne', hσ₂.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- **Equality characterization for `cauchyHeatKernel1D_ratio_ge`**: for `0 < σ₁ < σ₂`, equality
holds at `(x₁, x₂, y)` if and only if `x₁ = x₂` and `y = x₁`. -/
theorem cauchyHeatKernel1D_ratio_eq_iff {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (x₁ x₂ y : ℝ) :
    (σ₂ / σ₁) * (cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁) =
        Real.pi * (σ₂ - σ₁) * cauchyHeatKernel1D (x₂ - x₁) (σ₂ - σ₁) ↔
      x₁ = x₂ ∧ y = x₁ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hdiff : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [scaled_cauchyHeatKernel1D_ratio_eq hσ₁.ne' hσ₂.ne', cauchyHeatKernel1D_eq_div hdiff.ne',
    show Real.pi * (σ₂ - σ₁) * ((σ₂ - σ₁) / (Real.pi * ((σ₂ - σ₁) ^ 2 + (x₂ - x₁) ^ 2))) =
      (σ₂ - σ₁) ^ 2 / ((σ₂ - σ₁) ^ 2 + (x₂ - x₁) ^ 2) by field_simp,
    div_eq_div_iff (by positivity) (by positivity)]
  refine ⟨fun heq ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; ring⟩
  have hzero :
      ((σ₂ - σ₁) ^ 2 * (x₁ - y) - σ₁ ^ 2 * (x₂ - x₁)) ^ 2 +
        2 * σ₁ * (σ₂ - σ₁) ^ 3 * (x₁ - y) ^ 2 + 2 * σ₁ ^ 3 * (σ₂ - σ₁) * (x₂ - x₁) ^ 2 +
        σ₂ ^ 2 * (x₂ - x₁) ^ 2 * (x₁ - y) ^ 2 = 0 := by
    linarith [one_sided_ratio_num_eq σ₁ σ₂ x₁ x₂ y]
  have ht1 : 0 ≤ ((σ₂ - σ₁) ^ 2 * (x₁ - y) - σ₁ ^ 2 * (x₂ - x₁)) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ 2 * σ₁ * (σ₂ - σ₁) ^ 3 * (x₁ - y) ^ 2 := by positivity
  have ht3 : 0 ≤ 2 * σ₁ ^ 3 * (σ₂ - σ₁) * (x₂ - x₁) ^ 2 := by positivity
  have ht4 : 0 ≤ σ₂ ^ 2 * (x₂ - x₁) ^ 2 * (x₁ - y) ^ 2 := by positivity
  have hc2 : 0 < 2 * σ₁ * (σ₂ - σ₁) ^ 3 := by positivity
  have hc3 : 0 < 2 * σ₁ ^ 3 * (σ₂ - σ₁) := by positivity
  have hx12_zero : 2 * σ₁ ^ 3 * (σ₂ - σ₁) * (x₂ - x₁) ^ 2 = 0 := by linarith
  have hy1_zero : 2 * σ₁ * (σ₂ - σ₁) ^ 3 * (x₁ - y) ^ 2 = 0 := by linarith
  have hx12 : x₂ - x₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx12_zero).resolve_left hc3.ne')
  have hy1 : x₁ - y = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy1_zero).resolve_left hc2.ne')
  exact ⟨by linarith, by linarith⟩

/-- Strictness of the one-sided fractional kernel ratio inequality off the spatial diagonal: for
`x₁ ≠ x₂` and `0 < σ₁ < σ₂`, equality never holds at any `y : ℝ`. -/
theorem cauchyHeatKernel1D_ratio_gt_of_ne {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ : σ₁ < σ₂) (y : ℝ) :
    (σ₂ / σ₁) * (cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁) >
      Real.pi * (σ₂ - σ₁) * cauchyHeatKernel1D (x₂ - x₁) (σ₂ - σ₁) :=
  lt_of_le_of_ne (cauchyHeatKernel1D_ratio_ge hσ₁ hσ x₁ x₂ y) fun h ↦
    hx ((cauchyHeatKernel1D_ratio_eq_iff hσ₁ hσ x₁ x₂ y).mp h.symm).1

end OneSidedRatioInequality

/-! ### 2. Auxiliary fractional comparison inequality -/

section AuxiliaryInequality

/-- Fractional comparison inequality `(α + β + γ) / (α + β - γ) ≥ (α - β - γ) / (α - β + γ)`
for `0 ≤ α`, `0 ≤ γ`, and `|β| + γ < α`. -/
theorem div_add_add_ge_div_sub_sub {α β γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (h : |β| + γ < α) :
    (α + β + γ) / (α + β - γ) ≥ (α - β - γ) / (α - β + γ) := by
  have hb₁ : -|β| ≤ β := neg_abs_le β
  have hb₂ : β ≤ |β| := le_abs_self β
  have hden₁ : 0 < α + β - γ := by linarith
  have hden₂ : 0 < α - β + γ := by linarith
  rw [ge_iff_le, div_le_div_iff₀ hden₂ hden₁]
  have hid : (α + β + γ) * (α - β + γ) - (α - β - γ) * (α + β - γ) = 4 * α * γ := by ring
  have hnn : 0 ≤ 4 * α * γ := by positivity
  linarith

end AuxiliaryInequality

/-! ### 3. Discriminant, constants `C_*`, `C^*`, and smooth multipliers `M_*`, `M^*` -/

section DiscriminantAndMultipliers

/-- Space-time discriminant `κ₀ = (|x₂ - x₁|² + |σ₂ - σ₁|²) * (|x₂ - x₁|² + |σ₂ + σ₁|²)`
governing the critical points and extremal values of the Cauchy–Poisson kernel ratio. -/
def fracHarnackDiscr (x₁ x₂ σ₁ σ₂ : ℝ) : ℝ :=
  (|x₂ - x₁| ^ 2 + |σ₂ - σ₁| ^ 2) * (|x₂ - x₁| ^ 2 + |σ₂ + σ₁| ^ 2)

/-- Unfolding identity for `fracHarnackDiscr`. -/
theorem fracHarnackDiscr_def (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackDiscr x₁ x₂ σ₁ σ₂ =
      (|x₂ - x₁| ^ 2 + |σ₂ - σ₁| ^ 2) * (|x₂ - x₁| ^ 2 + |σ₂ + σ₁| ^ 2) := by rfl

/-- Polynomial form of `fracHarnackDiscr` without absolute values inside the squares. -/
theorem fracHarnackDiscr_eq_sq (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackDiscr x₁ x₂ σ₁ σ₂ =
      ((x₂ - x₁) ^ 2 + (σ₂ - σ₁) ^ 2) * ((x₂ - x₁) ^ 2 + (σ₂ + σ₁) ^ 2) := by
  simp [fracHarnackDiscr_def, sq_abs]

/-- Nonnegativity of `fracHarnackDiscr` for all `x₁, x₂, σ₁, σ₂ : ℝ`. -/
theorem fracHarnackDiscr_nonneg (x₁ x₂ σ₁ σ₂ : ℝ) :
    0 ≤ fracHarnackDiscr x₁ x₂ σ₁ σ₂ := by
  rw [fracHarnackDiscr_def]; positivity

/-- Symmetry of `fracHarnackDiscr` under simultaneous exchange `(x₁, σ₁) ↔ (x₂, σ₂)`. -/
theorem fracHarnackDiscr_symm (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackDiscr x₂ x₁ σ₂ σ₁ = fracHarnackDiscr x₁ x₂ σ₁ σ₂ := by
  rw [fracHarnackDiscr_eq_sq, fracHarnackDiscr_eq_sq]; ring

/-- For `0 < σ₁` and `0 < σ₂`, `fracHarnackDiscr x₁ x₂ σ₁ σ₂ = 0` holds iff `x₁ = x₂` and
`σ₁ = σ₂`. -/
theorem fracHarnackDiscr_eq_zero_iff {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x₁ x₂ : ℝ) :
    fracHarnackDiscr x₁ x₂ σ₁ σ₂ = 0 ↔ x₁ = x₂ ∧ σ₁ = σ₂ := by
  have hpos : 0 < (x₂ - x₁) ^ 2 + (σ₂ + σ₁) ^ 2 := by positivity
  rw [fracHarnackDiscr_eq_sq, mul_eq_zero, or_iff_left hpos.ne']
  refine ⟨fun h ↦ ?_, fun ⟨hx, hσ⟩ ↦ by subst hx; subst hσ; ring⟩
  have hx0 : (x₂ - x₁) ^ 2 = 0 := by nlinarith [sq_nonneg (x₂ - x₁), sq_nonneg (σ₂ - σ₁)]
  have hσ0 : (σ₂ - σ₁) ^ 2 = 0 := by linarith
  exact ⟨by linarith [sq_eq_zero_iff.mp hx0], by linarith [sq_eq_zero_iff.mp hσ0]⟩

/-- Exact polynomial identity
`(√κ)² - ((σ₂² - σ₁²) + |x₂ - x₁|²)² = 4 * |x₂ - x₁|² * σ₁²`. -/
theorem sq_sqrt_fracHarnackDiscr_sub_add_sq (x₁ x₂ σ₁ σ₂ : ℝ) :
    (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂)) ^ 2 - ((σ₂ ^ 2 - σ₁ ^ 2) + |x₂ - x₁| ^ 2) ^ 2 =
      4 * |x₂ - x₁| ^ 2 * σ₁ ^ 2 := by
  rw [Real.sq_sqrt (fracHarnackDiscr_nonneg x₁ x₂ σ₁ σ₂), fracHarnackDiscr_eq_sq, sq_abs]; ring

/-- Exact polynomial identity
`(√κ)² - ((σ₂² - σ₁²) - |x₂ - x₁|²)² = 4 * |x₂ - x₁|² * σ₂²`. -/
theorem sq_sqrt_fracHarnackDiscr_sub_sub_sq (x₁ x₂ σ₁ σ₂ : ℝ) :
    (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂)) ^ 2 - ((σ₂ ^ 2 - σ₁ ^ 2) - |x₂ - x₁| ^ 2) ^ 2 =
      4 * |x₂ - x₁| ^ 2 * σ₂ ^ 2 := by
  rw [Real.sq_sqrt (fracHarnackDiscr_nonneg x₁ x₂ σ₁ σ₂), fracHarnackDiscr_eq_sq, sq_abs]; ring

/-- Strict lower bound `|σ₂² - σ₁²| + |x₂ - x₁|² < √(fracHarnackDiscr x₁ x₂ σ₁ σ₂)` for
`x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem sqrt_fracHarnackDiscr_gt {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    |σ₂ ^ 2 - σ₁ ^ 2| + |x₂ - x₁| ^ 2 < Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) := by
  have hdx : 0 < |x₂ - x₁| ^ 2 := sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hx.symm))
  have hs_nn : 0 ≤ Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) := Real.sqrt_nonneg _
  have hlhs_nn : 0 ≤ |σ₂ ^ 2 - σ₁ ^ 2| + |x₂ - x₁| ^ 2 := by positivity
  have hsq_lt :
      (|σ₂ ^ 2 - σ₁ ^ 2| + |x₂ - x₁| ^ 2) ^ 2 <
        (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂)) ^ 2 := by
    rcases le_or_gt 0 (σ₂ ^ 2 - σ₁ ^ 2) with hdiff | hdiff
    · rw [abs_of_nonneg hdiff]
      have hpos : 0 < 4 * |x₂ - x₁| ^ 2 * σ₁ ^ 2 := by positivity
      linarith [sq_sqrt_fracHarnackDiscr_sub_add_sq x₁ x₂ σ₁ σ₂]
    · rw [abs_of_neg hdiff,
        show (-(σ₂ ^ 2 - σ₁ ^ 2) + |x₂ - x₁| ^ 2) ^ 2 =
          ((σ₂ ^ 2 - σ₁ ^ 2) - |x₂ - x₁| ^ 2) ^ 2 by ring]
      have hpos : 0 < 4 * |x₂ - x₁| ^ 2 * σ₂ ^ 2 := by positivity
      linarith [sq_sqrt_fracHarnackDiscr_sub_sub_sq x₁ x₂ σ₁ σ₂]
  nlinarith

private lemma fracHarnackConstLower_den_pos {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    0 < Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - (σ₂ - σ₁) * (σ₂ + σ₁) + |x₂ - x₁| ^ 2 := by
  have hgt := sqrt_fracHarnackDiscr_gt hx hσ₁ hσ₂
  have hle : (σ₂ - σ₁) * (σ₂ + σ₁) ≤ |σ₂ ^ 2 - σ₁ ^ 2| := by
    rw [show (σ₂ - σ₁) * (σ₂ + σ₁) = σ₂ ^ 2 - σ₁ ^ 2 by ring]; exact le_abs_self _
  linarith [sq_nonneg |x₂ - x₁|]

private lemma fracHarnackConstUpper_den_pos {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    0 < Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + (σ₂ - σ₁) * (σ₂ + σ₁) - |x₂ - x₁| ^ 2 := by
  have hgt := sqrt_fracHarnackDiscr_gt hx hσ₁ hσ₂
  have hle : -|σ₂ ^ 2 - σ₁ ^ 2| ≤ (σ₂ - σ₁) * (σ₂ + σ₁) := by
    rw [show (σ₂ - σ₁) * (σ₂ + σ₁) = σ₂ ^ 2 - σ₁ ^ 2 by ring]; exact neg_abs_le _
  linarith

/-- Lower fractional Harnack quotient constant
`C_* = (√κ - (σ₂ - σ₁)(σ₂ + σ₁) - |x₂ - x₁|²) / (√κ - (σ₂ - σ₁)(σ₂ + σ₁) + |x₂ - x₁|²)`. -/
def fracHarnackConstLower (x₁ x₂ σ₁ σ₂ : ℝ) : ℝ :=
  (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - (σ₂ - σ₁) * (σ₂ + σ₁) - |x₂ - x₁| ^ 2) /
    (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - (σ₂ - σ₁) * (σ₂ + σ₁) + |x₂ - x₁| ^ 2)

/-- Unfolding identity for `fracHarnackConstLower`. -/
theorem fracHarnackConstLower_def (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackConstLower x₁ x₂ σ₁ σ₂ =
      (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - (σ₂ - σ₁) * (σ₂ + σ₁) - |x₂ - x₁| ^ 2) /
        (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - (σ₂ - σ₁) * (σ₂ + σ₁) + |x₂ - x₁| ^ 2) := by
  rfl

/-- Upper fractional Harnack quotient constant
`C^* = (√κ + (σ₂ - σ₁)(σ₂ + σ₁) + |x₂ - x₁|²) / (√κ + (σ₂ - σ₁)(σ₂ + σ₁) - |x₂ - x₁|²)`. -/
def fracHarnackConstUpper (x₁ x₂ σ₁ σ₂ : ℝ) : ℝ :=
  (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + (σ₂ - σ₁) * (σ₂ + σ₁) + |x₂ - x₁| ^ 2) /
    (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + (σ₂ - σ₁) * (σ₂ + σ₁) - |x₂ - x₁| ^ 2)

/-- Unfolding identity for `fracHarnackConstUpper`. -/
theorem fracHarnackConstUpper_def (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackConstUpper x₁ x₂ σ₁ σ₂ =
      (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + (σ₂ - σ₁) * (σ₂ + σ₁) + |x₂ - x₁| ^ 2) /
        (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + (σ₂ - σ₁) * (σ₂ + σ₁) - |x₂ - x₁| ^ 2) := by
  rfl

/-- Globally smooth sharp lower fractional Harnack multiplier
`M_* = 2 σ₁ σ₂ / (√κ + |x₂ - x₁|² + σ₁² + σ₂²)`. -/
def fracHarnackMultiplierLower (x₁ x₂ σ₁ σ₂ : ℝ) : ℝ :=
  2 * σ₁ * σ₂ /
    (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2)

/-- Unfolding identity for `fracHarnackMultiplierLower`. -/
theorem fracHarnackMultiplierLower_def (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ =
      2 * σ₁ * σ₂ /
        (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) := by rfl

/-- Strict positivity of `fracHarnackMultiplierLower` for `0 < σ₁` and `0 < σ₂`. -/
theorem fracHarnackMultiplierLower_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x₁ x₂ : ℝ) :
    0 < fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ := by
  rw [fracHarnackMultiplierLower_def]; positivity

/-- Globally smooth sharp upper fractional Harnack multiplier
`M^* = (√κ + |x₂ - x₁|² + σ₁² + σ₂²) / (2 σ₁ σ₂)`. -/
def fracHarnackMultiplierUpper (x₁ x₂ σ₁ σ₂ : ℝ) : ℝ :=
  (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) / (2 * σ₁ * σ₂)

/-- Unfolding identity for `fracHarnackMultiplierUpper`. -/
theorem fracHarnackMultiplierUpper_def (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ =
      (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) /
        (2 * σ₁ * σ₂) := by rfl

/-- Strict positivity of `fracHarnackMultiplierUpper` for `0 < σ₁` and `0 < σ₂`. -/
theorem fracHarnackMultiplierUpper_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x₁ x₂ : ℝ) :
    0 < fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ := by
  rw [fracHarnackMultiplierUpper_def]; positivity

/-- Reciprocal duality `M_* * M^* = 1` for `0 < σ₁` and `0 < σ₂`. -/
theorem fracHarnackMultiplierLower_mul_upper {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x₁ x₂ : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ * fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ = 1 := by
  have hden₁ :
      Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 ≠ 0 := by
    positivity
  have hden₂ : 2 * σ₁ * σ₂ ≠ 0 := by positivity
  rw [fracHarnackMultiplierLower_def, fracHarnackMultiplierUpper_def]
  field_simp

/-- Symmetry of `fracHarnackMultiplierLower` under simultaneous exchange `(x₁, σ₁) ↔ (x₂, σ₂)`. -/
theorem fracHarnackMultiplierLower_swap (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackMultiplierLower x₂ x₁ σ₂ σ₁ = fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ := by
  rw [fracHarnackMultiplierLower_def, fracHarnackMultiplierLower_def, fracHarnackDiscr_symm,
    abs_sub_comm]
  ring

/-- Symmetry of `fracHarnackMultiplierUpper` under simultaneous exchange `(x₁, σ₁) ↔ (x₂, σ₂)`. -/
theorem fracHarnackMultiplierUpper_swap (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackMultiplierUpper x₂ x₁ σ₂ σ₁ = fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ := by
  rw [fracHarnackMultiplierUpper_def, fracHarnackMultiplierUpper_def, fracHarnackDiscr_symm,
    abs_sub_comm]
  ring

/-- Rationalization identity `(σ₂ / σ₁) * C_* = M_*` for `x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem mul_fracHarnackConstLower_eq {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    (σ₂ / σ₁) * fracHarnackConstLower x₁ x₂ σ₁ σ₂ =
      fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ := by
  have hden₁ := fracHarnackConstLower_den_pos hx hσ₁ hσ₂
  have hden₂ :
      0 < Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 := by
    positivity
  rw [fracHarnackConstLower_def, fracHarnackMultiplierLower_def, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hσ₁.ne' hden₁.ne') hden₂.ne']
  linear_combination σ₂ * sq_sqrt_fracHarnackDiscr_sub_add_sq x₁ x₂ σ₁ σ₂

/-- Rationalization identity `(σ₂ / σ₁) * C^* = M^*` for `x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem mul_fracHarnackConstUpper_eq {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    (σ₂ / σ₁) * fracHarnackConstUpper x₁ x₂ σ₁ σ₂ =
      fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ := by
  have hden₁ := fracHarnackConstUpper_den_pos hx hσ₁ hσ₂
  have hden₂ : 0 < 2 * σ₁ * σ₂ := by positivity
  rw [fracHarnackConstUpper_def, fracHarnackMultiplierUpper_def, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hσ₁.ne' hden₁.ne') hden₂.ne']
  linear_combination -σ₁ * sq_sqrt_fracHarnackDiscr_sub_sub_sq x₁ x₂ σ₁ σ₂

/-- Strict positivity of `fracHarnackConstLower` for `x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem fracHarnackConstLower_pos {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    0 < fracHarnackConstLower x₁ x₂ σ₁ σ₂ := by
  have hmul : 0 < (σ₂ / σ₁) * fracHarnackConstLower x₁ x₂ σ₁ σ₂ := by
    rw [mul_fracHarnackConstLower_eq hx hσ₁ hσ₂]
    exact fracHarnackMultiplierLower_pos hσ₁ hσ₂ x₁ x₂
  exact pos_of_mul_pos_right hmul (div_nonneg hσ₂.le hσ₁.le)

/-- Strict positivity of `fracHarnackConstUpper` for `x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem fracHarnackConstUpper_pos {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    0 < fracHarnackConstUpper x₁ x₂ σ₁ σ₂ := by
  have hmul : 0 < (σ₂ / σ₁) * fracHarnackConstUpper x₁ x₂ σ₁ σ₂ := by
    rw [mul_fracHarnackConstUpper_eq hx hσ₁ hσ₂]
    exact fracHarnackMultiplierUpper_pos hσ₁ hσ₂ x₁ x₂
  exact pos_of_mul_pos_right hmul (div_nonneg hσ₂.le hσ₁.le)

/-- Ordering `C_* ≤ C^*` for `x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem fracHarnackConstLower_le_constUpper {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    fracHarnackConstLower x₁ x₂ σ₁ σ₂ ≤ fracHarnackConstUpper x₁ x₂ σ₁ σ₂ := by
  rw [fracHarnackConstLower_def, fracHarnackConstUpper_def]
  refine (div_add_add_ge_div_sub_sub (Real.sqrt_nonneg _) (sq_nonneg _) ?_).le
  rw [show (σ₂ - σ₁) * (σ₂ + σ₁) = σ₂ ^ 2 - σ₁ ^ 2 by ring]
  exact sqrt_fracHarnackDiscr_gt hx hσ₁ hσ₂

/-- Global ordering `M_* ≤ M^*` for all `x₁, x₂ : ℝ` and `0 < σ₁, σ₂`. -/
theorem fracHarnackMultiplierLower_le_upper {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x₁ x₂ : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ ≤ fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ := by
  set S := Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2
  have h2σ : 0 < 2 * σ₁ * σ₂ := by positivity
  have hS_ge : 2 * σ₁ * σ₂ ≤ S := by
    dsimp only [S]
    linarith [Real.sqrt_nonneg (fracHarnackDiscr x₁ x₂ σ₁ σ₂), sq_nonneg |x₂ - x₁|,
      sq_nonneg (σ₁ - σ₂)]
  rw [fracHarnackMultiplierLower_def, fracHarnackMultiplierUpper_def,
    div_le_div_iff₀ (h2σ.trans_le hS_ge) h2σ]
  nlinarith

private lemma sqrt_fracHarnackDiscr_self_left (x₁ σ₁ σ₂ : ℝ) :
    Real.sqrt (fracHarnackDiscr x₁ x₁ σ₁ σ₂) = |σ₂ ^ 2 - σ₁ ^ 2| := by
  rw [fracHarnackDiscr_eq_sq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, zero_add,
    show (σ₂ - σ₁) ^ 2 * (σ₂ + σ₁) ^ 2 = (σ₂ ^ 2 - σ₁ ^ 2) ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- Diagonal specialization `fracHarnackMultiplierLower x₁ x₁ σ₁ σ₂ = min (σ₁ / σ₂) (σ₂ / σ₁)`
for `0 < σ₁` and `0 < σ₂`. -/
@[simp]
theorem fracHarnackMultiplierLower_self_left {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x₁ : ℝ) :
    fracHarnackMultiplierLower x₁ x₁ σ₁ σ₂ = min (σ₁ / σ₂) (σ₂ / σ₁) := by
  rw [fracHarnackMultiplierLower_def, sqrt_fracHarnackDiscr_self_left, sub_self, abs_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero]
  rcases le_total σ₁ σ₂ with hle | hle
  · rw [abs_of_nonneg (by nlinarith), min_eq_left ((div_le_div_iff₀ hσ₂ hσ₁).mpr (by nlinarith)),
      show σ₂ ^ 2 - σ₁ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 = 2 * σ₂ ^ 2 by ring]
    field_simp [hσ₂.ne']
  · rw [abs_of_nonpos (by nlinarith), min_eq_right ((div_le_div_iff₀ hσ₁ hσ₂).mpr (by nlinarith)),
      show -(σ₂ ^ 2 - σ₁ ^ 2) + σ₁ ^ 2 + σ₂ ^ 2 = 2 * σ₁ ^ 2 by ring]
    field_simp [hσ₁.ne']

/-- Diagonal specialization `fracHarnackMultiplierUpper x₁ x₁ σ₁ σ₂ = max (σ₁ / σ₂) (σ₂ / σ₁)`
for `0 < σ₁` and `0 < σ₂`. -/
@[simp]
theorem fracHarnackMultiplierUpper_self_left {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x₁ : ℝ) :
    fracHarnackMultiplierUpper x₁ x₁ σ₁ σ₂ = max (σ₁ / σ₂) (σ₂ / σ₁) := by
  rw [fracHarnackMultiplierUpper_def, sqrt_fracHarnackDiscr_self_left, sub_self, abs_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero]
  rcases le_total σ₁ σ₂ with hle | hle
  · rw [abs_of_nonneg (by nlinarith), max_eq_right ((div_le_div_iff₀ hσ₂ hσ₁).mpr (by nlinarith)),
      show σ₂ ^ 2 - σ₁ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 = 2 * σ₂ ^ 2 by ring]
    field_simp [hσ₁.ne', hσ₂.ne']
  · rw [abs_of_nonpos (by nlinarith), max_eq_left ((div_le_div_iff₀ hσ₁ hσ₂).mpr (by nlinarith)),
      show -(σ₂ ^ 2 - σ₁ ^ 2) + σ₁ ^ 2 + σ₂ ^ 2 = 2 * σ₁ ^ 2 by ring]
    field_simp [hσ₁.ne', hσ₂.ne']

end DiscriminantAndMultipliers

/-! ### 4. Critical points `x_*`, `x^*` and global kernel-ratio optimization -/

section CriticalPointsAndExtrema

/-- Spatial critical point `x_* = (x₂² - x₁² + σ₂² - σ₁² - √κ) / (2 (x₂ - x₁))` at which the
Cauchy–Poisson kernel ratio attains its global minimum when `x₁ ≠ x₂`. -/
def fracHarnackPointLower (x₁ x₂ σ₁ σ₂ : ℝ) : ℝ :=
  (x₂ ^ 2 - x₁ ^ 2 + σ₂ ^ 2 - σ₁ ^ 2 - Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂)) /
    (2 * (x₂ - x₁))

/-- Unfolding identity for `fracHarnackPointLower`. -/
theorem fracHarnackPointLower_def (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackPointLower x₁ x₂ σ₁ σ₂ =
      (x₂ ^ 2 - x₁ ^ 2 + σ₂ ^ 2 - σ₁ ^ 2 - Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂)) /
        (2 * (x₂ - x₁)) := by rfl

/-- Spatial critical point `x^* = (x₂² - x₁² + σ₂² - σ₁² + √κ) / (2 (x₂ - x₁))` at which the
Cauchy–Poisson kernel ratio attains its global maximum when `x₁ ≠ x₂`. -/
def fracHarnackPointUpper (x₁ x₂ σ₁ σ₂ : ℝ) : ℝ :=
  (x₂ ^ 2 - x₁ ^ 2 + σ₂ ^ 2 - σ₁ ^ 2 + Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂)) /
    (2 * (x₂ - x₁))

/-- Unfolding identity for `fracHarnackPointUpper`. -/
theorem fracHarnackPointUpper_def (x₁ x₂ σ₁ σ₂ : ℝ) :
    fracHarnackPointUpper x₁ x₂ σ₁ σ₂ =
      (x₂ ^ 2 - x₁ ^ 2 + σ₂ ^ 2 - σ₁ ^ 2 + Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂)) /
        (2 * (x₂ - x₁)) := by rfl

private lemma sub_fracHarnackPointLower_left {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (σ₁ σ₂ : ℝ) :
    x₁ - fracHarnackPointLower x₁ x₂ σ₁ σ₂ =
      (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - (σ₂ - σ₁) * (σ₂ + σ₁) - |x₂ - x₁| ^ 2) /
        (2 * (x₂ - x₁)) := by
  have hx21 : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [fracHarnackPointLower_def, sq_abs]; field_simp [hx21]; ring

private lemma sub_fracHarnackPointLower_right {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (σ₁ σ₂ : ℝ) :
    x₂ - fracHarnackPointLower x₁ x₂ σ₁ σ₂ =
      (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - (σ₂ - σ₁) * (σ₂ + σ₁) + |x₂ - x₁| ^ 2) /
        (2 * (x₂ - x₁)) := by
  have hx21 : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [fracHarnackPointLower_def, sq_abs]; field_simp [hx21]; ring

private lemma sub_fracHarnackPointUpper_left {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (σ₁ σ₂ : ℝ) :
    x₁ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂ =
      -(Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + (σ₂ - σ₁) * (σ₂ + σ₁) + |x₂ - x₁| ^ 2) /
        (2 * (x₂ - x₁)) := by
  have hx21 : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [fracHarnackPointUpper_def, sq_abs]; field_simp [hx21]; ring

private lemma sub_fracHarnackPointUpper_right {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (σ₁ σ₂ : ℝ) :
    x₂ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂ =
      -(Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + (σ₂ - σ₁) * (σ₂ + σ₁) - |x₂ - x₁| ^ 2) /
        (2 * (x₂ - x₁)) := by
  have hx21 : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [fracHarnackPointUpper_def, sq_abs]; field_simp [hx21]; ring

/-- Nonvanishing `x₂ - x_* ≠ 0` of the denominator in `C_* = (x₁ - x_*) / (x₂ - x_*)` for
`x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem sub_fracHarnackPointLower_ne_zero {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    x₂ - fracHarnackPointLower x₁ x₂ σ₁ σ₂ ≠ 0 := by
  rw [sub_fracHarnackPointLower_right hx]
  exact div_ne_zero (fracHarnackConstLower_den_pos hx hσ₁ hσ₂).ne'
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm))

/-- Nonvanishing `x₂ - x^* ≠ 0` of the denominator in `C^* = (x₁ - x^*) / (x₂ - x^*)` for
`x₁ ≠ x₂`, `0 < σ₁`, and `0 < σ₂`. -/
theorem sub_fracHarnackPointUpper_ne_zero {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    x₂ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂ ≠ 0 := by
  rw [sub_fracHarnackPointUpper_right hx]
  exact div_ne_zero (neg_ne_zero.mpr (fracHarnackConstUpper_den_pos hx hσ₁ hσ₂).ne')
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm))

/-- Critical-point ratio representation `C_* = (x₁ - x_*) / (x₂ - x_*)` for `x₁ ≠ x₂`,
`0 < σ₁`, and `0 < σ₂`. -/
theorem fracHarnackConstLower_eq_point_ratio {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    fracHarnackConstLower x₁ x₂ σ₁ σ₂ =
      (x₁ - fracHarnackPointLower x₁ x₂ σ₁ σ₂) / (x₂ - fracHarnackPointLower x₁ x₂ σ₁ σ₂) := by
  have hx21 : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [fracHarnackConstLower_def,
    div_eq_div_iff (fracHarnackConstLower_den_pos hx hσ₁ hσ₂).ne'
      (sub_fracHarnackPointLower_ne_zero hx hσ₁ hσ₂),
    sub_fracHarnackPointLower_left hx, sub_fracHarnackPointLower_right hx]
  field_simp [hx21]

/-- Critical-point ratio representation `C^* = (x₁ - x^*) / (x₂ - x^*)` for `x₁ ≠ x₂`,
`0 < σ₁`, and `0 < σ₂`. -/
theorem fracHarnackConstUpper_eq_point_ratio {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    fracHarnackConstUpper x₁ x₂ σ₁ σ₂ =
      (x₁ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂) / (x₂ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂) := by
  have hx21 : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [fracHarnackConstUpper_def,
    div_eq_div_iff (fracHarnackConstUpper_den_pos hx hσ₁ hσ₂).ne'
      (sub_fracHarnackPointUpper_ne_zero hx hσ₁ hσ₂),
    sub_fracHarnackPointUpper_left hx, sub_fracHarnackPointUpper_right hx]
  field_simp [hx21]

private lemma critical_quadratic_pointLower {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (σ₁ σ₂ : ℝ) :
    let y := fracHarnackPointLower x₁ x₂ σ₁ σ₂
    (x₂ - y) * (x₁ - y) * (x₂ - x₁) + (x₁ - y) * σ₂ ^ 2 - (x₂ - y) * σ₁ ^ 2 = 0 := by
  dsimp only; rw [fracHarnackPointLower_def]; field_simp [sub_ne_zero.mpr hx.symm]
  linear_combination
    (Real.sq_sqrt (fracHarnackDiscr_nonneg x₁ x₂ σ₁ σ₂)).trans (fracHarnackDiscr_eq_sq x₁ x₂ σ₁ σ₂)

private lemma critical_quadratic_pointUpper {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (σ₁ σ₂ : ℝ) :
    let y := fracHarnackPointUpper x₁ x₂ σ₁ σ₂
    (x₂ - y) * (x₁ - y) * (x₂ - x₁) + (x₁ - y) * σ₂ ^ 2 - (x₂ - y) * σ₁ ^ 2 = 0 := by
  dsimp only; rw [fracHarnackPointUpper_def]; field_simp [sub_ne_zero.mpr hx.symm]
  linear_combination
    (Real.sq_sqrt (fracHarnackDiscr_nonneg x₁ x₂ σ₁ σ₂)).trans (fracHarnackDiscr_eq_sq x₁ x₂ σ₁ σ₂)

/-- Evaluation of the Cauchy–Poisson kernel ratio at the lower critical point `x_*` for `x₁ ≠ x₂`,
`0 < σ₁`, and `0 < σ₂`: `k(x₂ - x_*, σ₂) / k(x₁ - x_*, σ₁) = (σ₂ / σ₁) * C_*`. -/
theorem cauchyHeatKernel1D_ratio_pointLower {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    cauchyHeatKernel1D (x₂ - fracHarnackPointLower x₁ x₂ σ₁ σ₂) σ₂ /
        cauchyHeatKernel1D (x₁ - fracHarnackPointLower x₁ x₂ σ₁ σ₂) σ₁ =
      (σ₂ / σ₁) * fracHarnackConstLower x₁ x₂ σ₁ σ₂ := by
  set y := fracHarnackPointLower x₁ x₂ σ₁ σ₂
  have hy2 : x₂ - y ≠ 0 := sub_fracHarnackPointLower_ne_zero hx hσ₁ hσ₂
  have hden₂ : σ₂ ^ 2 + (x₂ - y) ^ 2 ≠ 0 := by positivity
  have hquad := critical_quadratic_pointLower hx σ₁ σ₂
  dsimp only [y] at hquad
  rw [cauchyHeatKernel1D_ratio_eq hσ₁.ne' hσ₂.ne',
    fracHarnackConstLower_eq_point_ratio hx hσ₁ hσ₂]
  congr 1; rw [div_eq_div_iff hden₂ hy2]; linear_combination -hquad

/-- Evaluation of the Cauchy–Poisson kernel ratio at the upper critical point `x^*` for `x₁ ≠ x₂`,
`0 < σ₁`, and `0 < σ₂`: `k(x₂ - x^*, σ₂) / k(x₁ - x^*, σ₁) = (σ₂ / σ₁) * C^*`. -/
theorem cauchyHeatKernel1D_ratio_pointUpper {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) :
    cauchyHeatKernel1D (x₂ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂) σ₂ /
        cauchyHeatKernel1D (x₁ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂) σ₁ =
      (σ₂ / σ₁) * fracHarnackConstUpper x₁ x₂ σ₁ σ₂ := by
  set y := fracHarnackPointUpper x₁ x₂ σ₁ σ₂
  have hy2 : x₂ - y ≠ 0 := sub_fracHarnackPointUpper_ne_zero hx hσ₁ hσ₂
  have hden₂ : σ₂ ^ 2 + (x₂ - y) ^ 2 ≠ 0 := by positivity
  have hquad := critical_quadratic_pointUpper hx σ₁ σ₂
  dsimp only [y] at hquad
  rw [cauchyHeatKernel1D_ratio_eq hσ₁.ne' hσ₂.ne',
    fracHarnackConstUpper_eq_point_ratio hx hσ₁ hσ₂]
  congr 1; rw [div_eq_div_iff hden₂ hy2]; linear_combination -hquad

/-- Whenever `x₁ ≠ x₂` and `0 < σ₁ < σ₂`, the Cauchy–Poisson kernel ratio at `x^*` strictly
exceeds the inverted-prefactor expression `(σ₁ / σ₂) * C^*`. -/
theorem cauchyHeatKernel1D_ratio_pointUpper_gt_inv_mul {x₁ x₂ σ₁ σ₂ : ℝ} (hx : x₁ ≠ x₂)
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) :
    (σ₁ / σ₂) * fracHarnackConstUpper x₁ x₂ σ₁ σ₂ <
      cauchyHeatKernel1D (x₂ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂) σ₂ /
        cauchyHeatKernel1D (x₁ - fracHarnackPointUpper x₁ x₂ σ₁ σ₂) σ₁ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  rw [cauchyHeatKernel1D_ratio_pointUpper hx hσ₁ hσ₂]
  have hdiv : σ₁ / σ₂ < σ₂ / σ₁ := (div_lt_div_iff₀ hσ₂ hσ₁).mpr (by nlinarith)
  exact mul_lt_mul_of_pos_right hdiv (fracHarnackConstUpper_pos hx hσ₁ hσ₂)

/-- **Sharp global upper bound on the Cauchy–Poisson kernel ratio**: for all `x₁, x₂, y : ℝ` and
`0 < σ₁, σ₂`, `k(x₂ - y, σ₂) / k(x₁ - y, σ₁) ≤ M^*(x₁, x₂, σ₁, σ₂)`. -/
theorem cauchyHeatKernel1D_ratio_le_fracHarnackMultiplierUpper {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (x₁ x₂ y : ℝ) :
    cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁ ≤
      fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ := by
  set S := Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2
  set A := Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) - ((σ₂ ^ 2 - σ₁ ^ 2) - |x₂ - x₁| ^ 2)
  set C := σ₂ ^ 2 * (Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) + ((σ₂ ^ 2 - σ₁ ^ 2) - |x₂ - x₁| ^ 2))
  set Q := S * (σ₂ ^ 2 + (x₂ - y) ^ 2) - 2 * σ₂ ^ 2 * (σ₁ ^ 2 + (x₁ - y) ^ 2)
  have hsub_id := sq_sqrt_fracHarnackDiscr_sub_sub_sq x₁ x₂ σ₁ σ₂
  have hAC : A * C = 4 * σ₂ ^ 4 * (x₂ - x₁) ^ 2 := by
    dsimp only [A, C]; rw [← sq_abs (x₂ - x₁)]; linear_combination σ₂ ^ 2 * hsub_id
  have hQ_expand : Q = A * (x₂ - y) ^ 2 + 4 * σ₂ ^ 2 * (x₂ - x₁) * (x₂ - y) + C := by
    dsimp only [Q, S, A, C]; rw [sq_abs]; ring
  have hAQ : A * Q = (A * (x₂ - y) + 2 * σ₂ ^ 2 * (x₂ - x₁)) ^ 2 := by
    rw [hQ_expand]; linear_combination hAC
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    nlinarith [Real.sqrt_nonneg (fracHarnackDiscr x₁ x₂ σ₁ σ₂), hsub_id,
      sq_nonneg (|x₂ - x₁| * σ₂)]
  have hQ_nn : 0 ≤ Q := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hdx0 : 4 * σ₂ ^ 4 * (x₂ - x₁) ^ 2 = 0 := by rw [← hAC, ← hA0, zero_mul]
      have hx_eq : x₂ - x₁ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hdx0).resolve_left (by positivity))
      have hsqrt : Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) = σ₂ ^ 2 - σ₁ ^ 2 := by
        dsimp only [A] at hA0
        rw [hx_eq, abs_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hA0
        linarith
      have hC_nn : 0 ≤ C := by
        dsimp only [C]
        rw [hsqrt, hx_eq, abs_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
        nlinarith [Real.sqrt_nonneg (fracHarnackDiscr x₁ x₂ σ₁ σ₂)]
      rw [hQ_expand, ← hA0, hx_eq]; linarith
    · exact nonneg_of_mul_nonneg_right (hAQ ▸ sq_nonneg _) hA_pos
  rw [cauchyHeatKernel1D_ratio_eq hσ₁.ne' hσ₂.ne', fracHarnackMultiplierUpper_def,
    show (σ₂ / σ₁) * ((σ₁ ^ 2 + (x₁ - y) ^ 2) / (σ₂ ^ 2 + (x₂ - y) ^ 2)) =
      (2 * σ₂ ^ 2 * (σ₁ ^ 2 + (x₁ - y) ^ 2)) / (2 * σ₁ * σ₂ * (σ₂ ^ 2 + (x₂ - y) ^ 2)) by
      field_simp [hσ₁.ne', hσ₂.ne'],
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul_nn : 0 ≤ 2 * σ₁ * σ₂ * Q := mul_nonneg (by positivity) hQ_nn
  have hid :
      2 * σ₁ * σ₂ * Q =
        S * (2 * σ₁ * σ₂ * (σ₂ ^ 2 + (x₂ - y) ^ 2)) -
          2 * σ₂ ^ 2 * (σ₁ ^ 2 + (x₁ - y) ^ 2) * (2 * σ₁ * σ₂) := by dsimp only [Q]; ring
  dsimp only [S] at hid; linarith

/-- **Sharp global lower bound on the Cauchy–Poisson kernel ratio**: for all `x₁, x₂, y : ℝ` and
`0 < σ₁, σ₂`, `M_*(x₁, x₂, σ₁, σ₂) ≤ k(x₂ - y, σ₂) / k(x₁ - y, σ₁)`. -/
theorem fracHarnackMultiplierLower_le_cauchyHeatKernel1D_ratio {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (x₁ x₂ y : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ ≤
      cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁ := by
  have hup := cauchyHeatKernel1D_ratio_le_fracHarnackMultiplierUpper hσ₂ hσ₁ x₂ x₁ y
  rw [fracHarnackMultiplierUpper_swap] at hup
  have hk₁ : 0 < cauchyHeatKernel1D (x₁ - y) σ₁ := cauchyHeatKernel1D_pos hσ₁ _
  have hk₂ : 0 < cauchyHeatKernel1D (x₂ - y) σ₂ := cauchyHeatKernel1D_pos hσ₂ _
  rw [div_le_iff₀ hk₂] at hup
  rw [le_div_iff₀ hk₁]
  have hmul := mul_le_mul_of_nonneg_left hup (fracHarnackMultiplierLower_pos hσ₁ hσ₂ x₁ x₂).le
  rwa [← mul_assoc, fracHarnackMultiplierLower_mul_upper hσ₁ hσ₂ x₁ x₂, one_mul] at hmul

private lemma exists_cauchyHeatKernel1D_ratio_diag_close {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℝ, |cauchyHeatKernel1D (x₁ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁ - σ₂ / σ₁| < ε := by
  set K := (σ₂ / σ₁) * |σ₁ ^ 2 - σ₂ ^ 2| / ε
  have hK_nn : 0 ≤ K := by positivity
  set t := K + 1
  have ht_sq : K < σ₂ ^ 2 + t ^ 2 := by dsimp only [t]; nlinarith [sq_pos_of_pos hσ₂]
  have hmul_lt : (σ₂ / σ₁) * |σ₁ ^ 2 - σ₂ ^ 2| < (σ₂ ^ 2 + t ^ 2) * ε := by
    have hm := mul_lt_mul_of_pos_right ht_sq hε
    rwa [div_mul_cancel₀ _ hε.ne'] at hm
  refine ⟨x₁ - t, ?_⟩
  rw [cauchyHeatKernel1D_ratio_eq hσ₁.ne' hσ₂.ne', show x₁ - (x₁ - t) = t by ring,
    show (σ₂ / σ₁) * ((σ₁ ^ 2 + t ^ 2) / (σ₂ ^ 2 + t ^ 2)) - σ₂ / σ₁ =
      ((σ₂ / σ₁) * (σ₁ ^ 2 - σ₂ ^ 2)) / (σ₂ ^ 2 + t ^ 2) by field_simp [hσ₁.ne']; ring,
    abs_div, abs_mul, abs_of_pos (div_pos hσ₂ hσ₁), abs_of_pos (by positivity : 0 < σ₂ ^ 2 + t ^ 2)]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

private lemma cauchyHeatKernel1D_ratio_self_eq {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (x₁ : ℝ) :
    cauchyHeatKernel1D (x₁ - x₁) σ₂ / cauchyHeatKernel1D (x₁ - x₁) σ₁ = σ₁ / σ₂ := by
  rw [cauchyHeatKernel1D_ratio_eq hσ₁ hσ₂ x₁ x₁ x₁, sub_self]; field_simp; ring

/-- **Exact spatial infimum of the Cauchy–Poisson kernel ratio**: for all `x₁, x₂ : ℝ` and
`0 < σ₁, σ₂`, `sInf {k(x₂ - y, σ₂) / k(x₁ - y, σ₁) | y : ℝ} = M_*(x₁, x₂, σ₁, σ₂)`. -/
theorem csInf_cauchyHeatKernel1D_ratio {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x₁ x₂ : ℝ) :
    sInf (Set.range fun y ↦
        cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁) =
      fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ := by
  set R : ℝ → ℝ := fun y ↦ cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁
  have hbdd : BddBelow (Set.range R) :=
    ⟨fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂,
      forall_mem_range.mpr (fracHarnackMultiplierLower_le_cauchyHeatKernel1D_ratio hσ₁ hσ₂ x₁ x₂)⟩
  have hge : fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ ≤ sInf (Set.range R) :=
    le_csInf ⟨R 0, 0, rfl⟩
      (forall_mem_range.mpr (fracHarnackMultiplierLower_le_cauchyHeatKernel1D_ratio hσ₁ hσ₂ x₁ x₂))
  refine le_antisymm ?_ hge
  by_cases hx : x₁ = x₂
  · subst hx
    rw [fracHarnackMultiplierLower_self_left hσ₁ hσ₂]
    have hle₁ : sInf (Set.range R) ≤ σ₁ / σ₂ :=
      cauchyHeatKernel1D_ratio_self_eq hσ₁.ne' hσ₂.ne' x₁ ▸ csInf_le hbdd ⟨x₁, rfl⟩
    rcases le_or_gt (σ₁ / σ₂) (σ₂ / σ₁) with hcmp | hcmp
    · rwa [min_eq_left hcmp]
    · rw [min_eq_right hcmp.le]
      by_contra! hlt
      obtain ⟨y, hy⟩ := exists_cauchyHeatKernel1D_ratio_diag_close hσ₁ hσ₂ x₁ (sub_pos.mpr hlt)
      linarith [(abs_lt.mp hy).2, csInf_le hbdd ⟨y, rfl⟩]
  · have hpt : R (fracHarnackPointLower x₁ x₂ σ₁ σ₂) = fracHarnackMultiplierLower x₁ x₂ σ₁ σ₂ :=
      (cauchyHeatKernel1D_ratio_pointLower hx hσ₁ hσ₂).trans
        (mul_fracHarnackConstLower_eq hx hσ₁ hσ₂)
    exact hpt ▸ csInf_le hbdd ⟨fracHarnackPointLower x₁ x₂ σ₁ σ₂, rfl⟩

/-- **Exact spatial supremum of the Cauchy–Poisson kernel ratio**: for all `x₁, x₂ : ℝ` and
`0 < σ₁, σ₂`, `sSup {k(x₂ - y, σ₂) / k(x₁ - y, σ₁) | y : ℝ} = M^*(x₁, x₂, σ₁, σ₂)`. -/
theorem csSup_cauchyHeatKernel1D_ratio {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x₁ x₂ : ℝ) :
    sSup (Set.range fun y ↦
        cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁) =
      fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ := by
  set R : ℝ → ℝ := fun y ↦ cauchyHeatKernel1D (x₂ - y) σ₂ / cauchyHeatKernel1D (x₁ - y) σ₁
  have hbdd : BddAbove (Set.range R) :=
    ⟨fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂,
      forall_mem_range.mpr (cauchyHeatKernel1D_ratio_le_fracHarnackMultiplierUpper hσ₁ hσ₂ x₁ x₂)⟩
  have hle : sSup (Set.range R) ≤ fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ :=
    csSup_le ⟨R 0, 0, rfl⟩
      (forall_mem_range.mpr (cauchyHeatKernel1D_ratio_le_fracHarnackMultiplierUpper hσ₁ hσ₂ x₁ x₂))
  refine le_antisymm hle ?_
  by_cases hx : x₁ = x₂
  · subst hx
    rw [fracHarnackMultiplierUpper_self_left hσ₁ hσ₂]
    have hge₁ : σ₁ / σ₂ ≤ sSup (Set.range R) :=
      cauchyHeatKernel1D_ratio_self_eq hσ₁.ne' hσ₂.ne' x₁ ▸ le_csSup hbdd ⟨x₁, rfl⟩
    rcases le_or_gt (σ₂ / σ₁) (σ₁ / σ₂) with hcmp | hcmp
    · rwa [max_eq_left hcmp]
    · rw [max_eq_right hcmp.le]
      by_contra! hlt
      obtain ⟨y, hy⟩ := exists_cauchyHeatKernel1D_ratio_diag_close hσ₁ hσ₂ x₁ (sub_pos.mpr hlt)
      linarith [(abs_lt.mp hy).1, le_csSup hbdd ⟨y, rfl⟩]
  · have hpt : R (fracHarnackPointUpper x₁ x₂ σ₁ σ₂) = fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ :=
      (cauchyHeatKernel1D_ratio_pointUpper hx hσ₁ hσ₂).trans
        (mul_fracHarnackConstUpper_eq hx hσ₁ hσ₂)
    exact hpt ▸ le_csSup hbdd ⟨fracHarnackPointUpper x₁ x₂ σ₁ σ₂, rfl⟩

end CriticalPointsAndExtrema

/-! ### 5. Radical quotient representation and time-shift monotonicity -/

section ShiftMonotonicity

/-- Radical quotient representation of `fracHarnackMultiplierUpper` for `0 < σ₁` and `0 < σ₂`:
`M^* = (√(|x₂ - x₁|² + (σ₁ + σ₂)²) + √(|x₂ - x₁|² + (σ₂ - σ₁)²)) /
  (√(|x₂ - x₁|² + (σ₁ + σ₂)²) - √(|x₂ - x₁|² + (σ₂ - σ₁)²))`. -/
theorem fracHarnackMultiplierUpper_eq_sqrt_add_div_sub {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x₁ x₂ : ℝ) :
    fracHarnackMultiplierUpper x₁ x₂ σ₁ σ₂ =
      (Real.sqrt (|x₂ - x₁| ^ 2 + (σ₁ + σ₂) ^ 2) +
          Real.sqrt (|x₂ - x₁| ^ 2 + (σ₂ - σ₁) ^ 2)) /
        (Real.sqrt (|x₂ - x₁| ^ 2 + (σ₁ + σ₂) ^ 2) -
          Real.sqrt (|x₂ - x₁| ^ 2 + (σ₂ - σ₁) ^ 2)) := by
  set P := Real.sqrt (|x₂ - x₁| ^ 2 + (σ₁ + σ₂) ^ 2)
  set Q := Real.sqrt (|x₂ - x₁| ^ 2 + (σ₂ - σ₁) ^ 2)
  have hP_sq : P ^ 2 = |x₂ - x₁| ^ 2 + (σ₁ + σ₂) ^ 2 := Real.sq_sqrt (by positivity)
  have hQ_sq : Q ^ 2 = |x₂ - x₁| ^ 2 + (σ₂ - σ₁) ^ 2 := Real.sq_sqrt (by positivity)
  have hPQ_diff : P ^ 2 - Q ^ 2 = 4 * σ₁ * σ₂ := by linarith
  have hP_pos : 0 < P := Real.sqrt_pos.mpr (by positivity)
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hsub_pos : 0 < P - Q := by nlinarith
  have hprod : P * Q = Real.sqrt (fracHarnackDiscr x₁ x₂ σ₁ σ₂) := by
    dsimp only [P, Q]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; rw [fracHarnackDiscr_eq_sq, sq_abs]; ring
  have hsum : |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 = (P ^ 2 + Q ^ 2) / 2 := by linarith
  have h2σ : 2 * σ₁ * σ₂ = (P ^ 2 - Q ^ 2) / 2 := by linarith
  rw [fracHarnackMultiplierUpper_def, div_eq_div_iff (by positivity) hsub_pos.ne', ← hprod,
    show P * Q + |x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2 = P * Q + (|x₂ - x₁| ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) by
      ring,
    hsum, h2σ]
  ring

/-- Monotonicity of the time-shifted upper multiplier
`τ ↦ fracHarnackMultiplierUpper x₁ x₂ (t₁ - τ) (t₂ - τ)` on `Ico 0 (min t₁ t₂)`. -/
theorem monotoneOn_fracHarnackMultiplierUpper_shift (x₁ x₂ t₁ t₂ : ℝ) :
    MonotoneOn (fun τ ↦ fracHarnackMultiplierUpper x₁ x₂ (t₁ - τ) (t₂ - τ))
      (Ico 0 (min t₁ t₂)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hτ
  dsimp only
  have h1_lt : τ₁ < t₁ ∧ τ₁ < t₂ := lt_min_iff.mp hτ₁.2
  have h2_lt : τ₂ < t₁ ∧ τ₂ < t₂ := lt_min_iff.mp hτ₂.2
  have hσ₁₁ : 0 < t₁ - τ₁ := sub_pos.mpr h1_lt.1
  have hσ₁₂ : 0 < t₂ - τ₁ := sub_pos.mpr h1_lt.2
  have hσ₂₁ : 0 < t₁ - τ₂ := sub_pos.mpr h2_lt.1
  have hσ₂₂ : 0 < t₂ - τ₂ := sub_pos.mpr h2_lt.2
  rw [fracHarnackMultiplierUpper_eq_sqrt_add_div_sub hσ₁₁ hσ₁₂,
    fracHarnackMultiplierUpper_eq_sqrt_add_div_sub hσ₂₁ hσ₂₂,
    show (t₂ - τ₁) - (t₁ - τ₁) = t₂ - t₁ by ring,
    show (t₂ - τ₂) - (t₁ - τ₂) = t₂ - t₁ by ring]
  set Q := Real.sqrt (|x₂ - x₁| ^ 2 + (t₂ - t₁) ^ 2)
  set P₁ := Real.sqrt (|x₂ - x₁| ^ 2 + ((t₁ - τ₁) + (t₂ - τ₁)) ^ 2)
  set P₂ := Real.sqrt (|x₂ - x₁| ^ 2 + ((t₁ - τ₂) + (t₂ - τ₂)) ^ 2)
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hP₁_sq : P₁ ^ 2 = |x₂ - x₁| ^ 2 + ((t₁ - τ₁) + (t₂ - τ₁)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hP₂_sq : P₂ ^ 2 = |x₂ - x₁| ^ 2 + ((t₁ - τ₂) + (t₂ - τ₂)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hQ_sq : Q ^ 2 = |x₂ - x₁| ^ 2 + (t₂ - t₁) ^ 2 := Real.sq_sqrt (by positivity)
  have hP₁_pos : 0 < P₁ := Real.sqrt_pos.mpr (by positivity)
  have hP₂_pos : 0 < P₂ := Real.sqrt_pos.mpr (by positivity)
  have hsub₁ : 0 < P₁ - Q := by nlinarith
  have hsub₂ : 0 < P₂ - Q := by nlinarith
  have hP_le : P₂ ≤ P₁ := by
    refine Real.sqrt_le_sqrt ?_
    have hsum_le : (t₁ - τ₂) + (t₂ - τ₂) ≤ (t₁ - τ₁) + (t₂ - τ₁) := by linarith
    have hsum_pos : 0 ≤ (t₁ - τ₂) + (t₂ - τ₂) := by positivity
    nlinarith
  rw [div_le_div_iff₀ hsub₁ hsub₂]
  nlinarith

/-- Antitonicity of the time-shifted lower multiplier
`τ ↦ fracHarnackMultiplierLower x₁ x₂ (t₁ - τ) (t₂ - τ)` on `Ico 0 (min t₁ t₂)`. -/
theorem antitoneOn_fracHarnackMultiplierLower_shift (x₁ x₂ t₁ t₂ : ℝ) :
    AntitoneOn (fun τ ↦ fracHarnackMultiplierLower x₁ x₂ (t₁ - τ) (t₂ - τ))
      (Ico 0 (min t₁ t₂)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hτ
  have h1_lt : τ₁ < t₁ ∧ τ₁ < t₂ := lt_min_iff.mp hτ₁.2
  have h2_lt : τ₂ < t₁ ∧ τ₂ < t₂ := lt_min_iff.mp hτ₂.2
  have hσ₁₁ : 0 < t₁ - τ₁ := sub_pos.mpr h1_lt.1
  have hσ₁₂ : 0 < t₂ - τ₁ := sub_pos.mpr h1_lt.2
  have hσ₂₁ : 0 < t₁ - τ₂ := sub_pos.mpr h2_lt.1
  have hσ₂₂ : 0 < t₂ - τ₂ := sub_pos.mpr h2_lt.2
  have hmono := monotoneOn_fracHarnackMultiplierUpper_shift x₁ x₂ t₁ t₂ hτ₁ hτ₂ hτ
  have hprod₁ := fracHarnackMultiplierLower_mul_upper hσ₁₁ hσ₁₂ x₁ x₂
  have hprod₂ := fracHarnackMultiplierLower_mul_upper hσ₂₁ hσ₂₂ x₁ x₂
  have hU₁_pos := fracHarnackMultiplierUpper_pos hσ₁₁ hσ₁₂ x₁ x₂
  have hL₂_pos := fracHarnackMultiplierLower_pos hσ₂₁ hσ₂₂ x₁ x₂
  refine le_of_mul_le_mul_right ?_ hU₁_pos
  exact (mul_le_mul_of_nonneg_left hmono hL₂_pos.le).trans (hprod₂.trans hprod₁.symm).le

private lemma continuous_shift_sum (x₁ x₂ t₁ t₂ : ℝ) :
    Continuous (fun τ : ℝ ↦
      Real.sqrt (fracHarnackDiscr x₁ x₂ (t₁ - τ) (t₂ - τ)) + |x₂ - x₁| ^ 2 + (t₁ - τ) ^ 2 +
        (t₂ - τ) ^ 2) := by
  have hdiscr : Continuous (fun τ : ℝ ↦ fracHarnackDiscr x₁ x₂ (t₁ - τ) (t₂ - τ)) := by
    simp only [fracHarnackDiscr_eq_sq]; fun_prop
  exact (((Real.continuous_sqrt.comp hdiscr).add continuous_const).add (by fun_prop)).add
    (by fun_prop)

/-- **Supremum of the shifted lower multiplier over `τ ∈ (0, min t₁ t₂)`**: for `0 < t₁` and
`0 < t₂`, `sSup {M_*(x₁, x₂, t₁ - τ, t₂ - τ) | τ ∈ (0, min t₁ t₂)} = M_*(x₁, x₂, t₁, t₂)`. -/
theorem csSup_fracHarnackMultiplierLower_Ioo {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (x₁ x₂ : ℝ) :
    sSup ((fun τ ↦ fracHarnackMultiplierLower x₁ x₂ (t₁ - τ) (t₂ - τ)) '' Ioo 0 (min t₁ t₂)) =
      fracHarnackMultiplierLower x₁ x₂ t₁ t₂ := by
  set f : ℝ → ℝ := fun τ ↦ fracHarnackMultiplierLower x₁ x₂ (t₁ - τ) (t₂ - τ)
  have hmin : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hf0 : f 0 = fracHarnackMultiplierLower x₁ x₂ t₁ t₂ := by simp [f]
  have hle_f0 : ∀ τ ∈ Ioo 0 (min t₁ t₂), f τ ≤ f 0 := fun τ hτ ↦
    antitoneOn_fracHarnackMultiplierLower_shift x₁ x₂ t₁ t₂ ⟨le_rfl, hmin⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1.le
  have hbdd : BddAbove (f '' Ioo 0 (min t₁ t₂)) :=
    ⟨f 0, by rintro _ ⟨τ, hτ, rfl⟩; exact hle_f0 τ hτ⟩
  have hne : (f '' Ioo 0 (min t₁ t₂)).Nonempty :=
    ⟨f (min t₁ t₂ / 2), min t₁ t₂ / 2, ⟨half_pos hmin, half_lt_self hmin⟩, rfl⟩
  have hsup_le : sSup (f '' Ioo 0 (min t₁ t₂)) ≤ f 0 :=
    csSup_le hne (by rintro _ ⟨τ, hτ, rfl⟩; exact hle_f0 τ hτ)
  have hden0 :
      Real.sqrt (fracHarnackDiscr x₁ x₂ (t₁ - 0) (t₂ - 0)) + |x₂ - x₁| ^ 2 + (t₁ - 0) ^ 2 +
          (t₂ - 0) ^ 2 ≠ 0 := by rw [sub_zero, sub_zero]; positivity
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by fun_prop) (continuous_shift_sum x₁ x₂ t₁ t₂).continuousAt hden0
  have hf0_le : f 0 ≤ sSup (f '' Ioo 0 (min t₁ t₂)) :=
    le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT hmin) fun τ hτ ↦ le_csSup hbdd ⟨τ, hτ, rfl⟩)
  exact hf0 ▸ le_antisymm hsup_le hf0_le

/-- **Infimum of the shifted upper multiplier over `τ ∈ (0, min t₁ t₂)`**: for `0 < t₁` and
`0 < t₂`, `sInf {M^*(x₁, x₂, t₁ - τ, t₂ - τ) | τ ∈ (0, min t₁ t₂)} = M^*(x₁, x₂, t₁, t₂)`. -/
theorem csInf_fracHarnackMultiplierUpper_Ioo {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (x₁ x₂ : ℝ) :
    sInf ((fun τ ↦ fracHarnackMultiplierUpper x₁ x₂ (t₁ - τ) (t₂ - τ)) '' Ioo 0 (min t₁ t₂)) =
      fracHarnackMultiplierUpper x₁ x₂ t₁ t₂ := by
  set f : ℝ → ℝ := fun τ ↦ fracHarnackMultiplierUpper x₁ x₂ (t₁ - τ) (t₂ - τ)
  have hmin : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hf0 : f 0 = fracHarnackMultiplierUpper x₁ x₂ t₁ t₂ := by simp [f]
  have hf0_le : ∀ τ ∈ Ioo 0 (min t₁ t₂), f 0 ≤ f τ := fun τ hτ ↦
    monotoneOn_fracHarnackMultiplierUpper_shift x₁ x₂ t₁ t₂ ⟨le_rfl, hmin⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1.le
  have hbdd : BddBelow (f '' Ioo 0 (min t₁ t₂)) :=
    ⟨f 0, by rintro _ ⟨τ, hτ, rfl⟩; exact hf0_le τ hτ⟩
  have hne : (f '' Ioo 0 (min t₁ t₂)).Nonempty :=
    ⟨f (min t₁ t₂ / 2), min t₁ t₂ / 2, ⟨half_pos hmin, half_lt_self hmin⟩, rfl⟩
  have hle_inf : f 0 ≤ sInf (f '' Ioo 0 (min t₁ t₂)) :=
    le_csInf hne (by rintro _ ⟨τ, hτ, rfl⟩; exact hf0_le τ hτ)
  have hden0 : 2 * (t₁ - 0) * (t₂ - 0) ≠ 0 := by rw [sub_zero, sub_zero]; positivity
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (continuous_shift_sum x₁ x₂ t₁ t₂).continuousAt (by fun_prop) hden0
  have hinf_le : sInf (f '' Ioo 0 (min t₁ t₂)) ≤ f 0 :=
    ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT hmin) fun τ hτ ↦ csInf_le hbdd ⟨τ, hτ, rfl⟩)
  exact hf0 ▸ le_antisymm hinf_le hle_inf

end ShiftMonotonicity

end Papers.arxiv_2303_08186

end
