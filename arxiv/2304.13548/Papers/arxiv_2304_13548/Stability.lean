module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13548.GaugeStability
public import Papers.arxiv_2304_13548.Floquet

/-!
# Local and Global Pest-Free Stability Theorems

This module establishes under standard Lean axioms the local Lyapunov and asymptotic stability
theorem for the pest-free periodic orbit `IPMParams.pestFreeOrbit` via gauge-shifted quadratic
forms, together with the Floquet spectral, equal-period, unequal-period, and single-pesticide
stability theorems of Al Basir, Chowdhury, and Torres (`arXiv:2304.13548v1`).

## Main declarations

- `IPMParams.isLocallyStablePestFree_of_avg`,
  `IPMParams.isLocallyAsymptoticallyStablePestFree_of_avg`,
  `IPMParams.isGloballyAsymptoticallyStablePestFree_of_avg`: unified local Lyapunov, local
  asymptotic, and global asymptotic stability theorem for arbitrary periods `τ₁, τ₂ > 0` under the
  sharp time-averaged pest-suppression thresholds.
- `IPMParams.stability_of_floquetMultipliers_lt_one`,
  `IPMParams.stability_of_charpoly_monodromyMatrix_roots_lt_one`,
  `IPMParams.stability_same_period_of_pointwise`,
  `IPMParams.stability_same_period_of_cond1`: equal-period stability criteria in Floquet multiplier,
  worst-case endpoint, and period-interval pointwise forms.
- `IPMParams.stability_two_periods_of_pointwise`,
  `IPMParams.stability_two_periods_of_cond3`,
  `IPMParams.stability_subcase_bio_only`,
  `IPMParams.stability_subcase_bio_only_of_pointwise`,
  `IPMParams.stability_subcase_chem_only`,
  `IPMParams.stability_subcase_chem_only_of_pointwise`: stability for distinct impulse periods and
  for the biopesticide-only and chemical-only control subcases in both time-averaged and pointwise
  forms.

## Source correspondence

- `\label{subsec3.3}`, `\label{LS0}`: `IPMParams.stability_of_floquetMultipliers_lt_one`,
  `IPMParams.stability_of_charpoly_monodromyMatrix_roots_lt_one`.
- `\label{cond1}`, `\label{mod15}`–`\label{mod24}`:
  `IPMParams.isLocallyStablePestFree_of_avg`,
  `IPMParams.isLocallyAsymptoticallyStablePestFree_of_avg`,
  `IPMParams.isGloballyAsymptoticallyStablePestFree_of_avg`,
  `IPMParams.stability_same_period_of_pointwise`,
  `IPMParams.stability_same_period_of_cond1`.
- `\label{cond3}`, `\label{cond4}`:
  `IPMParams.stability_two_periods_of_pointwise`,
  `IPMParams.stability_two_periods_of_cond3`,
  `IPMParams.stability_subcase_bio_only`,
  `IPMParams.stability_subcase_bio_only_of_pointwise`,
  `IPMParams.stability_subcase_chem_only`,
  `IPMParams.stability_subcase_chem_only_of_pointwise`.

## Formalization Notes

- In `\label{cond1}`, and `\label{cond3}` of `arXiv:2304.13548v1` (and
  similarly in `\label{mod15}` and `\label{mod16}`), the growth term in the susceptible-pest
  threshold is printed as `c₁ α` without the crop carrying-capacity factor `k`, whereas the
  linearized equations `\label{mod13}`, the Floquet condition `\label{LS0}`, and `\label{cond3b}`
  and `\label{cond4}` all carry `c₁ α k`. The theorems below use the corrected factor `c₁ α k`
  matching `\label{mod13}` and `\label{LS0}`.
- In `\label{mod24}` of `arXiv:2304.13548v1`, the logistic upper bound repeats the `+r t` sign
  misprint from `\label{mod9}` (exponential `exp(r t)` instead of `exp(-r t)`), whereas the lower
  bound uses `exp(-(r - δ₃ α (1 + φ)) t)`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_13548

namespace IPMParams

/-! ## 1. Local Lyapunov and Local Asymptotic Stability via Gauge Coordinates -/

private theorem two_abs_mul_le {A x y c : ℝ} (hc : 0 < c) :
    2 * A * |x| * |y| ≤ (A ^ 2 / c) * x ^ 2 + c * y ^ 2 := by
  have hsq : 0 ≤ (A * |x| - c * |y|) ^ 2 := sq_nonneg _
  have hmul := div_nonneg hsq hc.le
  have hid : (A * |x| - c * |y|) ^ 2 / c =
      (A ^ 2 / c) * |x| ^ 2 + c * |y| ^ 2 - 2 * A * |x| * |y| := by
    field_simp [hc.ne']; ring
  rw [sq_abs, sq_abs] at hid
  linarith

private theorem young_cross_bound {D c x y : ℝ} (hc : 0 < c) :
    D * |x| * |y| ≤ (D ^ 2 / (4 * c)) * x ^ 2 + c * y ^ 2 := by
  have h := two_abs_mul_le (A := D / 2) (x := x) (y := y) hc
  have h1 : 2 * (D / 2) * |x| * |y| = D * |x| * |y| := by ring
  have h2 : (D / 2) ^ 2 / c = D ^ 2 / (4 * c) := by ring
  rw [h1, h2] at h
  exact h

private theorem lyap_linear_bound {r γ μ σ₂ σ₃ D₁ D₂ D₃ D₄ w₂ w₃ κ₀ e₁ e₂ e₃ e₄ e₅
    t₁₂ t₁₃ t₃₂ t₄₃ : ℝ}
    (hr : 0 < r)
    (hκ_r : κ₀ ≤ r / 2) (hκ_γ : κ₀ ≤ γ) (hκ_μ : κ₀ ≤ 2 * μ)
    (hκ_σ₂ : κ₀ ≤ σ₂) (hκ_σ₃ : κ₀ ≤ σ₃ / 2)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw₃_abs : D₂ ^ 2 / r + D₄ ^ 2 / γ ≤ w₃ * σ₃)
    (hw₂_abs : D₁ ^ 2 / r + w₃ * (D₃ ^ 2 / (2 * σ₃)) ≤ w₂ * σ₂)
    (hc12 : t₁₂ ≤ (r / 2) * e₁ ^ 2 + (D₁ ^ 2 / r) * e₂ ^ 2)
    (hc13 : t₁₃ ≤ (r / 2) * e₁ ^ 2 + (D₂ ^ 2 / r) * e₃ ^ 2)
    (hc32 : t₃₂ ≤ w₃ * ((σ₃ / 2) * e₃ ^ 2 + (D₃ ^ 2 / (2 * σ₃)) * e₂ ^ 2))
    (hc43 : t₄₃ ≤ γ * e₄ ^ 2 + (D₄ ^ 2 / γ) * e₃ ^ 2) :
    (-2 * r * e₁ ^ 2 + t₁₂ + t₁₃) + (-2 * w₂ * σ₂ * e₂ ^ 2) +
      (-2 * w₃ * σ₃ * e₃ ^ 2 + t₃₂) + (t₄₃ - 2 * γ * e₄ ^ 2) + (-2 * μ * e₅ ^ 2) ≤
      -κ₀ * (e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2 + e₄ ^ 2 + e₅ ^ 2) := by
  have he₁ : -(r) * e₁ ^ 2 ≤ -κ₀ * e₁ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e₁)
  have hc₂ : D₁ ^ 2 / r + w₃ * (D₃ ^ 2 / (2 * σ₃)) - 2 * w₂ * σ₂ ≤ -κ₀ * w₂ := by
    have h1 : w₂ * κ₀ ≤ w₂ * σ₂ := mul_le_mul_of_nonneg_left hκ_σ₂ hw₂
    linarith
  have he₂ : (D₁ ^ 2 / r + w₃ * (D₃ ^ 2 / (2 * σ₃)) - 2 * w₂ * σ₂) * e₂ ^ 2 ≤
      -κ₀ * (w₂ * e₂ ^ 2) := by
    calc (D₁ ^ 2 / r + w₃ * (D₃ ^ 2 / (2 * σ₃)) - 2 * w₂ * σ₂) * e₂ ^ 2
      _ ≤ (-κ₀ * w₂) * e₂ ^ 2 := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg e₂)
      _ = -κ₀ * (w₂ * e₂ ^ 2) := by ring
  have hc₃ : D₂ ^ 2 / r + D₄ ^ 2 / γ + w₃ * (σ₃ / 2) - 2 * w₃ * σ₃ ≤ -κ₀ * w₃ := by
    have h1 : w₃ * κ₀ ≤ w₃ * (σ₃ / 2) := mul_le_mul_of_nonneg_left hκ_σ₃ hw₃
    linarith
  have he₃ : (D₂ ^ 2 / r + D₄ ^ 2 / γ + w₃ * (σ₃ / 2) - 2 * w₃ * σ₃) * e₃ ^ 2 ≤
      -κ₀ * (w₃ * e₃ ^ 2) := by
    calc (D₂ ^ 2 / r + D₄ ^ 2 / γ + w₃ * (σ₃ / 2) - 2 * w₃ * σ₃) * e₃ ^ 2
      _ ≤ (-κ₀ * w₃) * e₃ ^ 2 := mul_le_mul_of_nonneg_right hc₃ (sq_nonneg e₃)
      _ = -κ₀ * (w₃ * e₃ ^ 2) := by ring
  have he₄ : -(γ) * e₄ ^ 2 ≤ -κ₀ * e₄ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e₄)
  have he₅ : -(2 * μ) * e₅ ^ 2 ≤ -κ₀ * e₅ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e₅)
  have hid :
      -(r) * e₁ ^ 2 +
        (D₁ ^ 2 / r + w₃ * (D₃ ^ 2 / (2 * σ₃)) - 2 * w₂ * σ₂) * e₂ ^ 2 +
        (D₂ ^ 2 / r + D₄ ^ 2 / γ + w₃ * (σ₃ / 2) - 2 * w₃ * σ₃) * e₃ ^ 2 +
        -(γ) * e₄ ^ 2 + -(2 * μ) * e₅ ^ 2 =
      (-2 * r * e₁ ^ 2 + ((r / 2) * e₁ ^ 2 + (D₁ ^ 2 / r) * e₂ ^ 2) +
        ((r / 2) * e₁ ^ 2 + (D₂ ^ 2 / r) * e₃ ^ 2)) +
      (-2 * w₂ * σ₂ * e₂ ^ 2) +
      (-2 * w₃ * σ₃ * e₃ ^ 2 + w₃ * ((σ₃ / 2) * e₃ ^ 2 + (D₃ ^ 2 / (2 * σ₃)) * e₂ ^ 2)) +
      ((γ * e₄ ^ 2 + (D₄ ^ 2 / γ) * e₃ ^ 2) - 2 * γ * e₄ ^ 2) +
      (-2 * μ * e₅ ^ 2) := by ring
  have hsum1 :
      (-2 * r * e₁ ^ 2 + t₁₂ + t₁₃) + (-2 * w₂ * σ₂ * e₂ ^ 2) +
        (-2 * w₃ * σ₃ * e₃ ^ 2 + t₃₂) + (t₄₃ - 2 * γ * e₄ ^ 2) + (-2 * μ * e₅ ^ 2) ≤
      (-2 * r * e₁ ^ 2 + ((r / 2) * e₁ ^ 2 + (D₁ ^ 2 / r) * e₂ ^ 2) +
        ((r / 2) * e₁ ^ 2 + (D₂ ^ 2 / r) * e₃ ^ 2)) +
      (-2 * w₂ * σ₂ * e₂ ^ 2) +
      (-2 * w₃ * σ₃ * e₃ ^ 2 + w₃ * ((σ₃ / 2) * e₃ ^ 2 + (D₃ ^ 2 / (2 * σ₃)) * e₂ ^ 2)) +
      ((γ * e₄ ^ 2 + (D₄ ^ 2 / γ) * e₃ ^ 2) - 2 * γ * e₄ ^ 2) +
      (-2 * μ * e₅ ^ 2) := by linarith
  have hsum2 :
      -(r) * e₁ ^ 2 +
        (D₁ ^ 2 / r + w₃ * (D₃ ^ 2 / (2 * σ₃)) - 2 * w₂ * σ₂) * e₂ ^ 2 +
        (D₂ ^ 2 / r + D₄ ^ 2 / γ + w₃ * (σ₃ / 2) - 2 * w₃ * σ₃) * e₃ ^ 2 +
        -(γ) * e₄ ^ 2 + -(2 * μ) * e₅ ^ 2 ≤
      -κ₀ * (e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2 + e₄ ^ 2 + e₅ ^ 2) := by linarith
  linarith

private noncomputable def lyapVal (p : IPMParams) (w₂ w₃ t : ℝ) (E : State) : ℝ :=
  crop E ^ 2 +
    w₂ * (Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t) * susceptiblePest E) ^ 2 +
    w₃ * (Real.exp (p.m₂ * p.sGauge t) * infectedPest E) ^ 2 +
    biopesticide E ^ 2 + chemPesticide E ^ 2

private theorem lyapVal_bounds {p : IPMParams} (hp : p.HasStandingAssumptions)
    {w₂ w₃ : ℝ} (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (t : ℝ) (ht : 0 ≤ t) (E : State) :
    let C_g₂ := p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ)
    let C_g₃ := p.m₂ * (p.sᵢ / p.μ)
    let cMin := min 1 (min (w₂ * Real.exp (-2 * C_g₂)) (w₃ * Real.exp (-2 * C_g₃)))
    let cMax := max 1 (max (w₂ * Real.exp (2 * C_g₂)) (w₃ * Real.exp (2 * C_g₃)))
    cMin * ‖E‖ ^ 2 ≤ p.lyapVal w₂ w₃ t E ∧ p.lyapVal w₂ w₃ t E ≤ cMax * ‖E‖ ^ 2 := by
  intro C_g₂ C_g₃ cMin cMax
  have harg₂ : |p.lmb * p.vGauge t + p.m₁ * p.sGauge t| ≤ C_g₂ := by
    calc |p.lmb * p.vGauge t + p.m₁ * p.sGauge t|
      _ ≤ |p.lmb * p.vGauge t| + |p.m₁ * p.sGauge t| := abs_add_le _ _
      _ = p.lmb * |p.vGauge t| + p.m₁ * |p.sGauge t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp.lmb_nonneg, abs_of_nonneg hp.m₁_nonneg]
      _ ≤ p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ) :=
          add_le_add (mul_le_mul_of_nonneg_left (p.abs_vGauge_le hp ht) hp.lmb_nonneg)
            (mul_le_mul_of_nonneg_left (p.abs_sGauge_le hp ht) hp.m₁_nonneg)
  have harg₂_bounds := abs_le.mp harg₂
  have hexp₂_lo : Real.exp (-2 * C_g₂) ≤
      (Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hexp₂_hi : (Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t)) ^ 2 ≤
      Real.exp (2 * C_g₂) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have harg₃ : |p.m₂ * p.sGauge t| ≤ C_g₃ := by
    rw [abs_mul, abs_of_nonneg hp.m₂_nonneg]
    exact mul_le_mul_of_nonneg_left (p.abs_sGauge_le hp ht) hp.m₂_nonneg
  have harg₃_bounds := abs_le.mp harg₃
  have hexp₃_lo : Real.exp (-2 * C_g₃) ≤ (Real.exp (p.m₂ * p.sGauge t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hexp₃_hi : (Real.exp (p.m₂ * p.sGauge t)) ^ 2 ≤ Real.exp (2 * C_g₃) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hcMin_le_one : cMin ≤ 1 := min_le_left _ _
  have hcMax_ge_one : 1 ≤ cMax := le_max_left _ _
  have hcMin_w₂ : cMin ≤ w₂ * Real.exp (-2 * C_g₂) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcMin_w₃ : cMin ≤ w₃ * Real.exp (-2 * C_g₃) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcMax_w₂ : w₂ * Real.exp (2 * C_g₂) ≤ cMax :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hcMax_w₃ : w₃ * Real.exp (2 * C_g₃) ≤ cMax :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [norm_sq_state]
  dsimp only [lyapVal]
  have hsq1 :
      (Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t) * susceptiblePest E) ^ 2 =
      (Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t)) ^ 2 * susceptiblePest E ^ 2 := by ring
  have hsq2 : (Real.exp (p.m₂ * p.sGauge t) * infectedPest E) ^ 2 =
      (Real.exp (p.m₂ * p.sGauge t)) ^ 2 * infectedPest E ^ 2 := by ring
  rw [hsq1, hsq2]
  constructor
  · have h0 : cMin * crop E ^ 2 ≤ crop E ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hcMin_le_one
    have h1 : cMin * susceptiblePest E ^ 2 ≤
        w₂ * ((Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t)) ^ 2 *
          susceptiblePest E ^ 2) := by
      calc cMin * susceptiblePest E ^ 2
        _ ≤ (w₂ * Real.exp (-2 * C_g₂)) * susceptiblePest E ^ 2 :=
            mul_le_mul_of_nonneg_right hcMin_w₂ (sq_nonneg _)
        _ ≤ w₂ * (Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t)) ^ 2 *
              susceptiblePest E ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp₂_lo hw₂.le) (sq_nonneg _)
        _ = _ := by ring
    have h2 : cMin * infectedPest E ^ 2 ≤
        w₃ * ((Real.exp (p.m₂ * p.sGauge t)) ^ 2 * infectedPest E ^ 2) := by
      calc cMin * infectedPest E ^ 2
        _ ≤ (w₃ * Real.exp (-2 * C_g₃)) * infectedPest E ^ 2 :=
            mul_le_mul_of_nonneg_right hcMin_w₃ (sq_nonneg _)
        _ ≤ w₃ * (Real.exp (p.m₂ * p.sGauge t)) ^ 2 * infectedPest E ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp₃_lo hw₃.le) (sq_nonneg _)
        _ = _ := by ring
    have h3 : cMin * biopesticide E ^ 2 ≤ biopesticide E ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hcMin_le_one
    have h4 : cMin * chemPesticide E ^ 2 ≤ chemPesticide E ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hcMin_le_one
    linarith
  · have h0 : crop E ^ 2 ≤ cMax * crop E ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hcMax_ge_one
    have h1 : w₂ * ((Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t)) ^ 2 *
        susceptiblePest E ^ 2) ≤ cMax * susceptiblePest E ^ 2 := by
      calc w₂ * ((Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t)) ^ 2 *
            susceptiblePest E ^ 2)
        _ ≤ (w₂ * Real.exp (2 * C_g₂)) * susceptiblePest E ^ 2 := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp₂_hi hw₂.le)
              (sq_nonneg _)
        _ ≤ cMax * susceptiblePest E ^ 2 := mul_le_mul_of_nonneg_right hcMax_w₂ (sq_nonneg _)
    have h2 : w₃ * ((Real.exp (p.m₂ * p.sGauge t)) ^ 2 * infectedPest E ^ 2) ≤
        cMax * infectedPest E ^ 2 := by
      calc w₃ * ((Real.exp (p.m₂ * p.sGauge t)) ^ 2 * infectedPest E ^ 2)
        _ ≤ (w₃ * Real.exp (2 * C_g₃)) * infectedPest E ^ 2 := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp₃_hi hw₃.le)
              (sq_nonneg _)
        _ ≤ cMax * infectedPest E ^ 2 := mul_le_mul_of_nonneg_right hcMax_w₃ (sq_nonneg _)
    have h3 : biopesticide E ^ 2 ≤ cMax * biopesticide E ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hcMax_ge_one
    have h4 : chemPesticide E ^ 2 ≤ cMax * chemPesticide E ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hcMax_ge_one
    linarith

private theorem hasDerivAt_lyapVal_le {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂))
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (t : ℝ) (ht : 0 < t) (himp : t ∉ p.impulseSet)
    (hnorm : ‖p.perturbation X t‖ ≤
      let σ₂ := p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) -
        (p.c₁ * p.α * p.k - p.d)
      let σ₃ := p.m₂ * p.sᵢ / (p.μ * p.τ₂) - (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ))
      let C_g₂ := p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ)
      let C_g₃ := p.m₂ * (p.sᵢ / p.μ)
      let E_g₂ := Real.exp C_g₂
      let E_g₃ := Real.exp C_g₃
      let D₁ := 2 * (p.α * p.k * E_g₂)
      let D₂ := 2 * (p.φ * p.α * p.k * E_g₃)
      let D₃ := 2 * (p.lmb * p.vStarZeroPlus * E_g₃ * E_g₂)
      let D₄ := 2 * (p.θ * (p.d + p.δ) * E_g₃)
      let κ₀ := min (min (p.r / 2) (min p.γ (2 * p.μ))) (min σ₂ (σ₃ / 2))
      let w₃ := max 1 ((D₂ ^ 2 / p.r + D₄ ^ 2 / p.γ) / σ₃ + 1)
      let w₂ := max 1 ((D₁ ^ 2 / p.r + w₃ * (D₃ ^ 2 / (2 * σ₃))) / σ₂ + 1)
      let cMin := min 1 (min (w₂ * Real.exp (-2 * C_g₂)) (w₃ * Real.exp (-2 * C_g₃)))
      let K_nonlin := 2 * (p.r / p.k + p.α + p.φ * p.α) +
        2 * w₂ * E_g₂ ^ 2 * (p.c₁ * p.α + p.lmb + p.m₁) +
        2 * w₃ * E_g₃ ^ 2 * (p.c₂ * p.φ * p.α + p.lmb + p.m₂)
      κ₀ * cMin / (2 * (K_nonlin + 1))) :
    let σ₂ := p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) -
      (p.c₁ * p.α * p.k - p.d)
    let σ₃ := p.m₂ * p.sᵢ / (p.μ * p.τ₂) - (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ))
    let C_g₂ := p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ)
    let C_g₃ := p.m₂ * (p.sᵢ / p.μ)
    let E_g₂ := Real.exp C_g₂
    let E_g₃ := Real.exp C_g₃
    let D₁ := 2 * (p.α * p.k * E_g₂)
    let D₂ := 2 * (p.φ * p.α * p.k * E_g₃)
    let D₃ := 2 * (p.lmb * p.vStarZeroPlus * E_g₃ * E_g₂)
    let D₄ := 2 * (p.θ * (p.d + p.δ) * E_g₃)
    let κ₀ := min (min (p.r / 2) (min p.γ (2 * p.μ))) (min σ₂ (σ₃ / 2))
    let w₃ := max 1 ((D₂ ^ 2 / p.r + D₄ ^ 2 / p.γ) / σ₃ + 1)
    let w₂ := max 1 ((D₁ ^ 2 / p.r + w₃ * (D₃ ^ 2 / (2 * σ₃))) / σ₂ + 1)
    ∃ L', HasDerivAt (fun s ↦ p.lyapVal w₂ w₃ s (p.perturbation X s)) L' t ∧
      L' ≤ -(κ₀ / 2) * p.lyapVal w₂ w₃ t (p.perturbation X t) := by
  dsimp only at hnorm ⊢
  set σ₂ := p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) -
    (p.c₁ * p.α * p.k - p.d)
  set σ₃ := p.m₂ * p.sᵢ / (p.μ * p.τ₂) - (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ))
  have hσ₂ : 0 < σ₂ := sub_pos.mpr h₂
  have hσ₃ : 0 < σ₃ := sub_pos.mpr h₃
  set C_g₂ := p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ)
  set C_g₃ := p.m₂ * (p.sᵢ / p.μ)
  set E_g₂ := Real.exp C_g₂
  set E_g₃ := Real.exp C_g₃
  have hE_g₂_pos : 0 < E_g₂ := Real.exp_pos _
  have hE_g₃_pos : 0 < E_g₃ := Real.exp_pos _
  set D₁ := 2 * (p.α * p.k * E_g₂)
  set D₂ := 2 * (p.φ * p.α * p.k * E_g₃)
  set D₃ := 2 * (p.lmb * p.vStarZeroPlus * E_g₃ * E_g₂)
  set D₄ := 2 * (p.θ * (p.d + p.δ) * E_g₃)
  set κ₀ := min (min (p.r / 2) (min p.γ (2 * p.μ))) (min σ₂ (σ₃ / 2))
  have hκ₀ : 0 < κ₀ :=
    lt_min (lt_min (half_pos hp.r_pos) (lt_min hp.γ_pos (by linarith [hp.μ_pos])))
      (lt_min hσ₂ (half_pos hσ₃))
  set w₃ := max 1 ((D₂ ^ 2 / p.r + D₄ ^ 2 / p.γ) / σ₃ + 1)
  have hw₃_pos : 0 < w₃ := zero_lt_one.trans_le (le_max_left _ _)
  set w₂ := max 1 ((D₁ ^ 2 / p.r + w₃ * (D₃ ^ 2 / (2 * σ₃))) / σ₂ + 1)
  have hw₂_pos : 0 < w₂ := zero_lt_one.trans_le (le_max_left _ _)
  set cMin := min 1 (min (w₂ * Real.exp (-2 * C_g₂)) (w₃ * Real.exp (-2 * C_g₃)))
  have hcMin : 0 < cMin := lt_min zero_lt_one (lt_min (mul_pos hw₂_pos (Real.exp_pos _))
    (mul_pos hw₃_pos (Real.exp_pos _)))
  set K_nonlin := 2 * (p.r / p.k + p.α + p.φ * p.α) +
    2 * w₂ * E_g₂ ^ 2 * (p.c₁ * p.α + p.lmb + p.m₁) +
    2 * w₃ * E_g₃ ^ 2 * (p.c₂ * p.φ * p.α + p.lmb + p.m₂)
  have hK_nonlin : 0 ≤ K_nonlin := by
    have := hp.r_nonneg; have := hp.k_pos; have := hp.α_nonneg; have := hp.φ_nonneg
    have := hp.c₁_nonneg; have := hp.lmb_nonneg; have := hp.m₁_nonneg
    have := hp.c₂_nonneg; have := hp.m₂_nonneg
    positivity
  set ρ := κ₀ * cMin / (2 * (K_nonlin + 1))
  have himp' : t ∉ p.bioImpulseSet ∧ t ∉ p.chemImpulseSet := by
    rwa [mem_impulseSet_iff, not_or] at himp
  let E := p.perturbation X
  set e₁ : ℝ := crop (E t)
  set e₂ : ℝ := Real.exp (p.lmb * p.vGauge t + p.m₁ * p.sGauge t) * susceptiblePest (E t)
  set e₃ : ℝ := Real.exp (p.m₂ * p.sGauge t) * infectedPest (E t)
  set e₄ : ℝ := biopesticide (E t)
  set e₅ : ℝ := chemPesticide (E t)
  have hE_d0 := hX.hasDerivAt_perturbation hp ht himp
  have hE_d := hasDerivAt_state_iff.mp hE_d0
  have hvg_d := p.hasDerivAt_vGauge hp ht himp'.1
  have hsg_d := p.hasDerivAt_sGauge hp ht himp'.2
  let exp₂ := fun s ↦ Real.exp (p.lmb * p.vGauge s + p.m₁ * p.sGauge s)
  let exp₃ := fun s ↦ Real.exp (p.m₂ * p.sGauge s)
  have hexp₂_d : HasDerivAt exp₂
      ((p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
        p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * exp₂ t) t := by
    have hd := (hvg_d.const_mul p.lmb).add (hsg_d.const_mul p.m₁)
    simpa [exp₂, mul_comm] using hd.exp
  have hexp₃_d : HasDerivAt exp₃
      ((p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * exp₃ t) t := by
    have hd := hsg_d.const_mul p.m₂
    simpa [exp₃, mul_comm] using hd.exp
  have hd1 : HasDerivAt (fun s ↦ crop (E s) ^ 2)
      (2 * e₁ * crop (p.perturbationDrift t (E t))) t :=
    (hE_d.1.pow 2).congr_deriv (by dsimp only [e₁]; ring)
  have hd2 : HasDerivAt (fun s ↦ w₂ * (exp₂ s * susceptiblePest (E s)) ^ 2)
      (2 * w₂ * e₂ *
        ((p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
            p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₂ +
          exp₂ t * susceptiblePest (p.perturbationDrift t (E t)))) t := by
    let u : ℝ → ℝ := fun s ↦ exp₂ s * susceptiblePest (E s)
    have hu_eq : u t = e₂ := rfl
    have hprod : HasDerivAt u
        ((p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
            p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₂ +
          exp₂ t * susceptiblePest (p.perturbationDrift t (E t))) t := by
      have h := hexp₂_d.mul hE_d.2.1
      refine h.congr_deriv ?_
      have h_e₂ : exp₂ t * susceptiblePest (E t) = e₂ := rfl
      calc (p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
              p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * exp₂ t *
            susceptiblePest (E t) +
          exp₂ t * susceptiblePest (p.perturbationDrift t (E t))
        _ = (p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
              p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * (exp₂ t * susceptiblePest (E t)) +
            exp₂ t * susceptiblePest (p.perturbationDrift t (E t)) := by ring
        _ = _ := by rw [h_e₂]
    have hsq : HasDerivAt (fun s ↦ w₂ * u s ^ 2)
        (2 * w₂ * e₂ *
          ((p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
              p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₂ +
            exp₂ t * susceptiblePest (p.perturbationDrift t (E t)))) t := by
      have h := (hprod.pow 2).const_mul w₂
      refine h.congr_deriv ?_
      have h21 : ((2 : ℕ) : ℝ) * u t ^ (2 - 1) = 2 * e₂ := by
        rw [hu_eq, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; norm_num
      calc w₂ * (((2 : ℕ) : ℝ) * u t ^ (2 - 1) *
            ((p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
                p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₂ +
              exp₂ t * susceptiblePest (p.perturbationDrift t (E t))))
        _ = w₂ * ((2 * e₂) *
            ((p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
                p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₂ +
              exp₂ t * susceptiblePest (p.perturbationDrift t (E t)))) := by rw [h21]
        _ = _ := by ring
    exact hsq
  have hd3 : HasDerivAt (fun s ↦ w₃ * (exp₃ s * infectedPest (E s)) ^ 2)
      (2 * w₃ * e₃ *
        ((p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₃ +
          exp₃ t * infectedPest (p.perturbationDrift t (E t)))) t := by
    let u : ℝ → ℝ := fun s ↦ exp₃ s * infectedPest (E s)
    have hu_eq : u t = e₃ := rfl
    have hprod : HasDerivAt u
        ((p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₃ +
          exp₃ t * infectedPest (p.perturbationDrift t (E t))) t := by
      have h := hexp₃_d.mul hE_d.2.2.1
      refine h.congr_deriv ?_
      have h_e₃ : exp₃ t * infectedPest (E t) = e₃ := rfl
      calc p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂)) * exp₃ t * infectedPest (E t) +
          exp₃ t * infectedPest (p.perturbationDrift t (E t))
        _ = p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂)) * (exp₃ t * infectedPest (E t)) +
            exp₃ t * infectedPest (p.perturbationDrift t (E t)) := by ring
        _ = _ := by rw [h_e₃]
    have hsq : HasDerivAt (fun s ↦ w₃ * u s ^ 2)
        (2 * w₃ * e₃ *
          ((p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₃ +
            exp₃ t * infectedPest (p.perturbationDrift t (E t)))) t := by
      have h := (hprod.pow 2).const_mul w₃
      refine h.congr_deriv ?_
      have h21 : ((2 : ℕ) : ℝ) * u t ^ (2 - 1) = 2 * e₃ := by
        rw [hu_eq, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; norm_num
      calc w₃ * (((2 : ℕ) : ℝ) * u t ^ (2 - 1) *
            ((p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₃ +
              exp₃ t * infectedPest (p.perturbationDrift t (E t))))
        _ = w₃ * ((2 * e₃) *
            ((p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₃ +
              exp₃ t * infectedPest (p.perturbationDrift t (E t)))) := by rw [h21]
        _ = _ := by ring
    exact hsq
  have hd4 : HasDerivAt (fun s ↦ biopesticide (E s) ^ 2)
      (2 * e₄ * biopesticide (p.perturbationDrift t (E t))) t :=
    (hE_d.2.2.2.1.pow 2).congr_deriv (by dsimp only [e₄]; ring)
  have hd5 : HasDerivAt (fun s ↦ chemPesticide (E s) ^ 2)
      (2 * e₅ * chemPesticide (p.perturbationDrift t (E t))) t :=
    (hE_d.2.2.2.2.pow 2).congr_deriv (by dsimp only [e₅]; ring)
  refine ⟨_, (((hd1.add hd2).add hd3).add hd4).add hd5, ?_⟩
  have hvg := p.abs_vGauge_le hp ht.le
  have hsg := p.abs_sGauge_le hp ht.le
  have harg₂ : |p.lmb * p.vGauge t + p.m₁ * p.sGauge t| ≤ C_g₂ := by
    calc |p.lmb * p.vGauge t + p.m₁ * p.sGauge t|
      _ ≤ p.lmb * |p.vGauge t| + p.m₁ * |p.sGauge t| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg hp.lmb_nonneg]
          · rw [abs_mul, abs_of_nonneg hp.m₁_nonneg]
      _ ≤ C_g₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hvg hp.lmb_nonneg)
            (mul_le_mul_of_nonneg_left hsg hp.m₁_nonneg)
  have harg₂_abs := abs_le.mp harg₂
  have hexp₂_pos : 0 < exp₂ t := Real.exp_pos _
  have hexp₂_le : exp₂ t ≤ E_g₂ := Real.exp_le_exp.mpr harg₂_abs.2
  have harg₃ : |p.m₂ * p.sGauge t| ≤ C_g₃ := by
    rw [abs_mul, abs_of_nonneg hp.m₂_nonneg]
    exact mul_le_mul_of_nonneg_left hsg hp.m₂_nonneg
  have harg₃_abs := abs_le.mp harg₃
  have hexp₃_pos : 0 < exp₃ t := Real.exp_pos _
  have hexp₃_le : exp₃ t ≤ E_g₃ := Real.exp_le_exp.mpr harg₃_abs.2
  have hexp₂_inv : (exp₂ t)⁻¹ ≤ E_g₂ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith [harg₂_abs.1])
  have hexp₃_inv : (exp₃ t)⁻¹ ≤ E_g₃ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith [harg₃_abs.1])
  have he₁_norm : |e₁| ≤ ‖E t‖ := abs_crop_le_norm (E t)
  have hy_norm : |susceptiblePest (E t)| ≤ ‖E t‖ := abs_susceptiblePest_le_norm (E t)
  have hz_norm : |infectedPest (E t)| ≤ ‖E t‖ := abs_infectedPest_le_norm (E t)
  have he₄_norm : |e₄| ≤ ‖E t‖ := abs_biopesticide_le_norm (E t)
  have he₅_norm : |e₅| ≤ ‖E t‖ := abs_chemPesticide_le_norm (E t)
  have hv_t_le : p.vStar t ≤ p.vStarZeroPlus := p.vStar_le_vStarZeroPlus hp t
  have hv_t_nn : 0 ≤ p.vStar t := p.vStar_nonneg hp t
  have hsy : |susceptiblePest (E t)| ≤ E_g₂ * |e₂| := by
    have hs_eq : susceptiblePest (E t) = (exp₂ t)⁻¹ * e₂ := by
      dsimp only [e₂]; rw [← mul_assoc, inv_mul_cancel₀ hexp₂_pos.ne', one_mul]
    rw [hs_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hexp₂_pos.le)]
    exact mul_le_mul_of_nonneg_right hexp₂_inv (abs_nonneg _)
  have hsz : |infectedPest (E t)| ≤ E_g₃ * |e₃| := by
    have hs_eq : infectedPest (E t) = (exp₃ t)⁻¹ * e₃ := by
      dsimp only [e₃]; rw [← mul_assoc, inv_mul_cancel₀ hexp₃_pos.ne', one_mul]
    rw [hs_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hexp₃_pos.le)]
    exact mul_le_mul_of_nonneg_right hexp₃_inv (abs_nonneg _)
  have hc12 : -2 * (p.α * p.k) * e₁ * susceptiblePest (E t) ≤
      (p.r / 2) * e₁ ^ 2 + (D₁ ^ 2 / p.r) * e₂ ^ 2 := by
    have h1 : -2 * (p.α * p.k) * e₁ * susceptiblePest (E t) ≤ D₁ * |e₁| * |e₂| := by
      have hnn : 0 ≤ p.α * p.k := mul_nonneg hp.α_nonneg hp.k_nonneg
      calc -2 * (p.α * p.k) * e₁ * susceptiblePest (E t)
        _ ≤ |(-2 * (p.α * p.k) * e₁ * susceptiblePest (E t))| := le_abs_self _
        _ = 2 * (p.α * p.k) * |e₁| * |susceptiblePest (E t)| := by
            simp only [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
              abs_of_nonneg hnn]
        _ ≤ 2 * (p.α * p.k) * |e₁| * (E_g₂ * |e₂|) :=
            mul_le_mul_of_nonneg_left hsy (by positivity)
        _ = D₁ * |e₁| * |e₂| := by ring
    have h2 := young_cross_bound (D := D₁) (c := p.r / 2) (x := e₂) (y := e₁) (half_pos hp.r_pos)
    have h3 : 4 * (p.r / 2) = 2 * p.r := by ring
    have h4 : D₁ ^ 2 / (2 * p.r) ≤ D₁ ^ 2 / p.r :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp.r_pos (by linarith [hp.r_pos])
    have h5 : (D₁ ^ 2 / (2 * p.r)) * e₂ ^ 2 ≤ (D₁ ^ 2 / p.r) * e₂ ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    rw [h3] at h2
    calc -2 * (p.α * p.k) * e₁ * susceptiblePest (E t)
      _ ≤ D₁ * |e₁| * |e₂| := h1
      _ = D₁ * |e₂| * |e₁| := by ring
      _ ≤ (D₁ ^ 2 / (2 * p.r)) * e₂ ^ 2 + (p.r / 2) * e₁ ^ 2 := h2
      _ ≤ (p.r / 2) * e₁ ^ 2 + (D₁ ^ 2 / p.r) * e₂ ^ 2 := by linarith
  have hc13 : -2 * (p.φ * p.α * p.k) * e₁ * infectedPest (E t) ≤
      (p.r / 2) * e₁ ^ 2 + (D₂ ^ 2 / p.r) * e₃ ^ 2 := by
    have h1 : -2 * (p.φ * p.α * p.k) * e₁ * infectedPest (E t) ≤ D₂ * |e₁| * |e₃| := by
      have hnn : 0 ≤ p.φ * p.α * p.k :=
        mul_nonneg (mul_nonneg hp.φ_nonneg hp.α_nonneg) hp.k_nonneg
      calc -2 * (p.φ * p.α * p.k) * e₁ * infectedPest (E t)
        _ ≤ |(-2 * (p.φ * p.α * p.k) * e₁ * infectedPest (E t))| := le_abs_self _
        _ = 2 * (p.φ * p.α * p.k) * |e₁| * |infectedPest (E t)| := by
            simp only [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
              abs_of_nonneg hnn]
        _ ≤ 2 * (p.φ * p.α * p.k) * |e₁| * (E_g₃ * |e₃|) :=
            mul_le_mul_of_nonneg_left hsz (by positivity)
        _ = D₂ * |e₁| * |e₃| := by ring
    have h2 := young_cross_bound (D := D₂) (c := p.r / 2) (x := e₃) (y := e₁) (half_pos hp.r_pos)
    have h3 : 4 * (p.r / 2) = 2 * p.r := by ring
    have h4 : D₂ ^ 2 / (2 * p.r) ≤ D₂ ^ 2 / p.r :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp.r_pos (by linarith [hp.r_pos])
    have h5 : (D₂ ^ 2 / (2 * p.r)) * e₃ ^ 2 ≤ (D₂ ^ 2 / p.r) * e₃ ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    rw [h3] at h2
    calc -2 * (p.φ * p.α * p.k) * e₁ * infectedPest (E t)
      _ ≤ D₂ * |e₁| * |e₃| := h1
      _ = D₂ * |e₃| * |e₁| := by ring
      _ ≤ (D₂ ^ 2 / (2 * p.r)) * e₃ ^ 2 + (p.r / 2) * e₁ ^ 2 := h2
      _ ≤ (p.r / 2) * e₁ ^ 2 + (D₂ ^ 2 / p.r) * e₃ ^ 2 := by linarith
  have hc32 : 2 * w₃ * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t)) ≤
      w₃ * ((σ₃ / 2) * e₃ ^ 2 + (D₃ ^ 2 / (2 * σ₃)) * e₂ ^ 2) := by
    have h1 : 2 * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t)) ≤
        D₃ * |e₃| * |e₂| := by
      have hcoeff : p.lmb * p.vStar t * exp₃ t ≤ p.lmb * p.vStarZeroPlus * E_g₃ := by
        have h1' : p.lmb * p.vStar t ≤ p.lmb * p.vStarZeroPlus :=
          mul_le_mul_of_nonneg_left hv_t_le hp.lmb_nonneg
        exact mul_le_mul h1' hexp₃_le hexp₃_pos.le (mul_nonneg hp.lmb_nonneg
          (p.vStarZeroPlus_nonneg hp))
      calc 2 * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t))
        _ ≤ |2 * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t))| := le_abs_self _
        _ = 2 * (p.lmb * p.vStar t * exp₃ t) * |e₃| * |susceptiblePest (E t)| := by
            have hnn' : 0 ≤ p.lmb * p.vStar t * exp₃ t :=
              mul_nonneg (mul_nonneg hp.lmb_nonneg hv_t_nn) hexp₃_pos.le
            simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
              abs_of_nonneg hnn']
            ring
        _ ≤ 2 * (p.lmb * p.vStarZeroPlus * E_g₃) * |e₃| * (E_g₂ * |e₂|) := by
            have h3' : 0 ≤ 2 * (p.lmb * p.vStarZeroPlus * E_g₃) * |e₃| :=
              mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hp.lmb_nonneg
                (p.vStarZeroPlus_nonneg hp)) hE_g₃_pos.le)) (abs_nonneg _)
            calc 2 * (p.lmb * p.vStar t * exp₃ t) * |e₃| * |susceptiblePest (E t)|
              _ ≤ 2 * (p.lmb * p.vStarZeroPlus * E_g₃) * |e₃| * |susceptiblePest (E t)| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num))
                      (abs_nonneg _)) (abs_nonneg _)
              _ ≤ 2 * (p.lmb * p.vStarZeroPlus * E_g₃) * |e₃| * (E_g₂ * |e₂|) :=
                  mul_le_mul_of_nonneg_left hsy h3'
        _ = D₃ * |e₃| * |e₂| := by ring
    have h2 := young_cross_bound (D := D₃) (c := σ₃ / 2) (x := e₂) (y := e₃) (half_pos hσ₃)
    have h3 : 4 * (σ₃ / 2) = 2 * σ₃ := by ring
    have h4 : D₃ * |e₃| * |e₂| = D₃ * |e₂| * |e₃| := by ring
    rw [h3] at h2
    have h5 : 2 * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t)) ≤
        (σ₃ / 2) * e₃ ^ 2 + (D₃ ^ 2 / (2 * σ₃)) * e₂ ^ 2 := by linarith
    calc 2 * w₃ * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t))
      _ = w₃ * (2 * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t))) := by ring
      _ ≤ w₃ * ((σ₃ / 2) * e₃ ^ 2 + (D₃ ^ 2 / (2 * σ₃)) * e₂ ^ 2) :=
          mul_le_mul_of_nonneg_left h5 hw₃_pos.le
  have hc43 : 2 * e₄ * (p.θ * (p.d + p.δ) * infectedPest (E t)) ≤
      p.γ * e₄ ^ 2 + (D₄ ^ 2 / p.γ) * e₃ ^ 2 := by
    have h1 : 2 * e₄ * (p.θ * (p.d + p.δ) * infectedPest (E t)) ≤ D₄ * |e₃| * |e₄| := by
      have hnn : 0 ≤ p.θ * (p.d + p.δ) := mul_nonneg hp.θ_nonneg hp.d_add_δ_nonneg
      calc 2 * e₄ * (p.θ * (p.d + p.δ) * infectedPest (E t))
        _ ≤ |2 * e₄ * (p.θ * (p.d + p.δ) * infectedPest (E t))| := le_abs_self _
        _ = 2 * (p.θ * (p.d + p.δ)) * |e₄| * |infectedPest (E t)| := by
            simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
              abs_of_nonneg hnn]
            ring
        _ ≤ 2 * (p.θ * (p.d + p.δ)) * |e₄| * (E_g₃ * |e₃|) :=
            mul_le_mul_of_nonneg_left hsz (by positivity)
        _ = D₄ * |e₃| * |e₄| := by ring
    have h2 := young_cross_bound (D := D₄) (c := p.γ) (x := e₃) (y := e₄) hp.γ_pos
    have h3 : D₄ ^ 2 / (4 * p.γ) ≤ D₄ ^ 2 / p.γ :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp.γ_pos (by linarith [hp.γ_pos])
    have h4 : (D₄ ^ 2 / (4 * p.γ)) * e₃ ^ 2 ≤ (D₄ ^ 2 / p.γ) * e₃ ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    linarith
  have hw₃_abs : D₂ ^ 2 / p.r + D₄ ^ 2 / p.γ ≤ w₃ * σ₃ := by
    have h1 : (D₂ ^ 2 / p.r + D₄ ^ 2 / p.γ) / σ₃ + 1 ≤ w₃ := le_max_right _ _
    exact (div_le_iff₀ hσ₃).mp (by linarith)
  have hw₂_abs : D₁ ^ 2 / p.r + w₃ * (D₃ ^ 2 / (2 * σ₃)) ≤ w₂ * σ₂ := by
    have h1 : (D₁ ^ 2 / p.r + w₃ * (D₃ ^ 2 / (2 * σ₃))) / σ₂ + 1 ≤ w₂ := le_max_right _ _
    exact (div_le_iff₀ hσ₂).mp (by linarith)
  have hlin_id :
      (-2 * p.r * e₁ ^ 2 + (-2 * (p.α * p.k) * e₁ * susceptiblePest (E t)) +
        (-2 * (p.φ * p.α * p.k) * e₁ * infectedPest (E t))) +
      (-2 * w₂ * σ₂ * e₂ ^ 2) +
      (-2 * w₃ * σ₃ * e₃ ^ 2 +
        2 * w₃ * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t))) +
      (2 * e₄ * (p.θ * (p.d + p.δ) * infectedPest (E t)) - 2 * p.γ * e₄ ^ 2) +
      (-2 * p.μ * e₅ ^ 2) ≤
      -κ₀ * (e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2 + e₄ ^ 2 + e₅ ^ 2) :=
    lyap_linear_bound hp.r_pos
      ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
      hw₂_pos.le hw₃_pos.le hw₃_abs hw₂_abs hc12 hc13 hc32 hc43
  have hterm1 : 2 * e₁ * (-p.r * e₁ ^ 2 / p.k - p.α * e₁ * susceptiblePest (E t) -
      p.φ * p.α * e₁ * infectedPest (E t)) ≤
      2 * (p.r / p.k + p.α + p.φ * p.α) * ‖E t‖ ^ 3 := by
    have h1 : -2 * p.r / p.k * e₁ ^ 3 ≤ 2 * (p.r / p.k) * ‖E t‖ ^ 3 := by
      have hk_nn : 0 ≤ p.r / p.k := div_nonneg hp.r_nonneg hp.k_pos.le
      calc -2 * p.r / p.k * e₁ ^ 3
        _ ≤ |-2 * p.r / p.k * e₁ ^ 3| := le_abs_self _
        _ = 2 * (p.r / p.k) * |e₁| ^ 3 := by
            have hdiv : -2 * p.r / p.k * e₁ ^ 3 = -(2 * (p.r / p.k)) * e₁ ^ 3 := by ring
            rw [hdiv, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg hk_nn, abs_pow]
        _ ≤ 2 * (p.r / p.k) * ‖E t‖ ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he₁_norm 3)
              (mul_nonneg (by norm_num) hk_nn)
    have h2 : -2 * p.α * e₁ ^ 2 * susceptiblePest (E t) ≤ 2 * p.α * ‖E t‖ ^ 3 := by
      calc -2 * p.α * e₁ ^ 2 * susceptiblePest (E t)
        _ ≤ |-2 * p.α * e₁ ^ 2 * susceptiblePest (E t)| := le_abs_self _
        _ = 2 * p.α * |e₁| ^ 2 * |susceptiblePest (E t)| := by
            have hmul : -2 * p.α * e₁ ^ 2 * susceptiblePest (E t) =
                -(2 * p.α) * e₁ ^ 2 * susceptiblePest (E t) := by ring
            rw [hmul, abs_mul, abs_mul, abs_neg, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hp.α_nonneg, abs_pow]
        _ ≤ 2 * p.α * ‖E t‖ ^ 2 * ‖E t‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
              he₁_norm 2) (mul_nonneg (by norm_num) hp.α_nonneg)) hy_norm (abs_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) hp.α_nonneg) (sq_nonneg _))
        _ = 2 * p.α * ‖E t‖ ^ 3 := by ring
    have h3 : -2 * (p.φ * p.α) * e₁ ^ 2 * infectedPest (E t) ≤
        2 * (p.φ * p.α) * ‖E t‖ ^ 3 := by
      have hnn : 0 ≤ p.φ * p.α := mul_nonneg hp.φ_nonneg hp.α_nonneg
      calc -2 * (p.φ * p.α) * e₁ ^ 2 * infectedPest (E t)
        _ ≤ |-2 * (p.φ * p.α) * e₁ ^ 2 * infectedPest (E t)| := le_abs_self _
        _ = 2 * (p.φ * p.α) * |e₁| ^ 2 * |infectedPest (E t)| := by
            have hmul : -2 * (p.φ * p.α) * e₁ ^ 2 * infectedPest (E t) =
                -(2 * (p.φ * p.α)) * e₁ ^ 2 * infectedPest (E t) := by ring
            rw [hmul, abs_mul, abs_mul, abs_neg, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hnn, abs_pow]
        _ ≤ 2 * (p.φ * p.α) * ‖E t‖ ^ 2 * ‖E t‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
              he₁_norm 2) (mul_nonneg (by norm_num) hnn)) hz_norm (abs_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) hnn) (sq_nonneg _))
        _ = 2 * (p.φ * p.α) * ‖E t‖ ^ 3 := by ring
    have hid : 2 * e₁ * (-p.r * e₁ ^ 2 / p.k - p.α * e₁ * susceptiblePest (E t) -
        p.φ * p.α * e₁ * infectedPest (E t)) =
        -2 * p.r / p.k * e₁ ^ 3 + (-2 * p.α * e₁ ^ 2 * susceptiblePest (E t)) +
        (-2 * (p.φ * p.α) * e₁ ^ 2 * infectedPest (E t)) := by ring
    linarith
  have hterm2 : 2 * w₂ * e₂ * (exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
      p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t))) ≤
      2 * w₂ * E_g₂ ^ 2 * (p.c₁ * p.α + p.lmb + p.m₁) * ‖E t‖ ^ 3 := by
    have h_expr : |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
        p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)| ≤
        (p.c₁ * p.α + p.lmb + p.m₁) * ‖E t‖ ^ 2 := by
      have hnn1 : 0 ≤ p.c₁ * p.α := mul_nonneg hp.c₁_nonneg hp.α_nonneg
      calc |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
            p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)|
        _ ≤ |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
              p.lmb * susceptiblePest (E t) * e₄| + |p.m₁ * e₅ * susceptiblePest (E t)| :=
            abs_sub _ _
        _ ≤ (|p.c₁ * p.α * e₁ * susceptiblePest (E t)| +
              |p.lmb * susceptiblePest (E t) * e₄|) + |p.m₁ * e₅ * susceptiblePest (E t)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = p.c₁ * p.α * |e₁| * |susceptiblePest (E t)| +
              p.lmb * |susceptiblePest (E t)| * |e₄| +
              p.m₁ * |e₅| * |susceptiblePest (E t)| := by
            simp only [abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hp.lmb_nonneg,
              abs_of_nonneg hp.m₁_nonneg]
        _ ≤ p.c₁ * p.α * ‖E t‖ * ‖E t‖ + p.lmb * ‖E t‖ * ‖E t‖ + p.m₁ * ‖E t‖ * ‖E t‖ :=
            add_le_add (add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left he₁_norm hnn1) hy_norm (abs_nonneg _)
                (mul_nonneg hnn1 (norm_nonneg _)))
              (mul_le_mul (mul_le_mul_of_nonneg_left hy_norm hp.lmb_nonneg) he₄_norm (abs_nonneg _)
                (mul_nonneg hp.lmb_nonneg (norm_nonneg _))))
              (mul_le_mul (mul_le_mul_of_nonneg_left he₅_norm hp.m₁_nonneg) hy_norm (abs_nonneg _)
                (mul_nonneg hp.m₁_nonneg (norm_nonneg _)))
        _ = (p.c₁ * p.α + p.lmb + p.m₁) * ‖E t‖ ^ 2 := by ring
    have h_e2 : |e₂| ≤ E_g₂ * ‖E t‖ := by
      change |exp₂ t * susceptiblePest (E t)| ≤ E_g₂ * ‖E t‖
      rw [abs_mul, abs_of_pos hexp₂_pos]
      exact mul_le_mul hexp₂_le hy_norm (abs_nonneg _) hE_g₂_pos.le
    refine (le_abs_self _).trans ?_
    have h_lhs : |2 * w₂ * e₂ * (exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
        p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)))| =
        2 * w₂ * |e₂| * (exp₂ t * |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
          p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)|) := by
      have h2_abs : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
      have hw₂_abs : |w₂| = w₂ := abs_of_pos hw₂_pos
      have hexp_abs : |exp₂ t| = exp₂ t := abs_of_pos hexp₂_pos
      calc |2 * w₂ * e₂ * (exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
            p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)))|
        _ = |2 * w₂ * e₂| * |exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
              p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t))| :=
            abs_mul _ _
        _ = (|(2 : ℝ)| * |w₂| * |e₂|) * (|exp₂ t| * |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
              p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)|) := by
            rw [abs_mul (2 * w₂) e₂, abs_mul 2 w₂, abs_mul (exp₂ t)
              (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
                p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t))]
        _ = 2 * w₂ * |e₂| * (exp₂ t * |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
              p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)|) := by
            rw [h2_abs, hw₂_abs, hexp_abs]
    rw [h_lhs]
    have h_mul1 : 2 * w₂ * |e₂| ≤ 2 * w₂ * (E_g₂ * ‖E t‖) :=
      mul_le_mul_of_nonneg_left h_e2 (by positivity)
    have h_mul2 : exp₂ t * |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
        p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)| ≤
        E_g₂ * ((p.c₁ * p.α + p.lmb + p.m₁) * ‖E t‖ ^ 2) :=
      mul_le_mul hexp₂_le h_expr (abs_nonneg _) hE_g₂_pos.le
    have h_prod := mul_le_mul h_mul1 h_mul2 (by positivity) (by positivity)
    calc 2 * w₂ * |e₂| * (exp₂ t * |p.c₁ * p.α * e₁ * susceptiblePest (E t) -
          p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)|)
      _ ≤ (2 * w₂ * (E_g₂ * ‖E t‖)) * (E_g₂ * ((p.c₁ * p.α + p.lmb + p.m₁) * ‖E t‖ ^ 2)) :=
          h_prod
      _ = 2 * w₂ * E_g₂ ^ 2 * (p.c₁ * p.α + p.lmb + p.m₁) * ‖E t‖ ^ 3 := by ring
  have hterm3 : 2 * w₃ * e₃ * (exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
      p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t))) ≤
      2 * w₃ * E_g₃ ^ 2 * (p.c₂ * p.φ * p.α + p.lmb + p.m₂) * ‖E t‖ ^ 3 := by
    have h_expr : |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
        p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)| ≤
        (p.c₂ * p.φ * p.α + p.lmb + p.m₂) * ‖E t‖ ^ 2 := by
      have hnn1 : 0 ≤ p.c₂ * p.φ * p.α :=
        mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg
      calc |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
            p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)|
        _ ≤ |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
              p.lmb * susceptiblePest (E t) * e₄| + |p.m₂ * e₅ * infectedPest (E t)| :=
            abs_sub _ _
        _ ≤ (|p.c₂ * p.φ * p.α * e₁ * infectedPest (E t)| +
              |p.lmb * susceptiblePest (E t) * e₄|) + |p.m₂ * e₅ * infectedPest (E t)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = p.c₂ * p.φ * p.α * |e₁| * |infectedPest (E t)| +
              p.lmb * |susceptiblePest (E t)| * |e₄| +
              p.m₂ * |e₅| * |infectedPest (E t)| := by
            simp only [abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hp.lmb_nonneg,
              abs_of_nonneg hp.m₂_nonneg]
        _ ≤ p.c₂ * p.φ * p.α * ‖E t‖ * ‖E t‖ + p.lmb * ‖E t‖ * ‖E t‖ +
              p.m₂ * ‖E t‖ * ‖E t‖ :=
            add_le_add (add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left he₁_norm hnn1) hz_norm (abs_nonneg _)
                (mul_nonneg hnn1 (norm_nonneg _)))
              (mul_le_mul (mul_le_mul_of_nonneg_left hy_norm hp.lmb_nonneg) he₄_norm (abs_nonneg _)
                (mul_nonneg hp.lmb_nonneg (norm_nonneg _))))
              (mul_le_mul (mul_le_mul_of_nonneg_left he₅_norm hp.m₂_nonneg) hz_norm (abs_nonneg _)
                (mul_nonneg hp.m₂_nonneg (norm_nonneg _)))
        _ = (p.c₂ * p.φ * p.α + p.lmb + p.m₂) * ‖E t‖ ^ 2 := by ring
    have h_e3 : |e₃| ≤ E_g₃ * ‖E t‖ := by
      change |exp₃ t * infectedPest (E t)| ≤ E_g₃ * ‖E t‖
      rw [abs_mul, abs_of_pos hexp₃_pos]
      exact mul_le_mul hexp₃_le hz_norm (abs_nonneg _) hE_g₃_pos.le
    refine (le_abs_self _).trans ?_
    have h_lhs : |2 * w₃ * e₃ * (exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
        p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)))| =
        2 * w₃ * |e₃| * (exp₃ t * |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
          p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)|) := by
      have h2_abs : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
      have hw₃_abs : |w₃| = w₃ := abs_of_pos hw₃_pos
      have hexp_abs : |exp₃ t| = exp₃ t := abs_of_pos hexp₃_pos
      calc |2 * w₃ * e₃ * (exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
            p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)))|
        _ = |(2 * w₃) * e₃| * |exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
              p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t))| := abs_mul _ _
        _ = (|(2 : ℝ)| * |w₃| * |e₃|) * (|exp₃ t| * |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
              p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)|) := by
            rw [abs_mul (2 * w₃) e₃, abs_mul 2 w₃, abs_mul (exp₃ t)
              (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
                p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t))]
        _ = 2 * w₃ * |e₃| * (exp₃ t * |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
              p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)|) := by
            rw [h2_abs, hw₃_abs, hexp_abs]
    have h_mul1 : 2 * w₃ * |e₃| ≤ 2 * w₃ * (E_g₃ * ‖E t‖) :=
      mul_le_mul_of_nonneg_left h_e3 (by positivity)
    have h_mul2 : exp₃ t * |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
        p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)| ≤
        E_g₃ * ((p.c₂ * p.φ * p.α + p.lmb + p.m₂) * ‖E t‖ ^ 2) :=
      mul_le_mul hexp₃_le h_expr (abs_nonneg _) hE_g₃_pos.le
    have h_prod := mul_le_mul h_mul1 h_mul2 (by positivity) (by positivity)
    rw [h_lhs]
    calc 2 * w₃ * |e₃| * (exp₃ t * |p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
          p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)|)
      _ ≤ (2 * w₃ * (E_g₃ * ‖E t‖)) * (E_g₃ * ((p.c₂ * p.φ * p.α + p.lmb + p.m₂) * ‖E t‖ ^ 2)) :=
          h_prod
      _ = 2 * w₃ * E_g₃ ^ 2 * (p.c₂ * p.φ * p.α + p.lmb + p.m₂) * ‖E t‖ ^ 3 := by ring
  have hK_cub : K_nonlin * ‖E t‖ ^ 3 ≤ (κ₀ / 2) * p.lyapVal w₂ w₃ t (E t) := by
    have hL_norm : cMin * ‖E t‖ ^ 2 ≤ p.lyapVal w₂ w₃ t (E t) :=
      (p.lyapVal_bounds hp hw₂_pos hw₃_pos t ht.le (E t)).1
    have hK_step : K_nonlin * ‖E t‖ ≤ (κ₀ / 2) * cMin := by
      have h1 : K_nonlin * ‖E t‖ ≤ K_nonlin * ρ := mul_le_mul_of_nonneg_left hnorm hK_nonlin
      have h2 : K_nonlin * ρ ≤ (κ₀ / 2) * cMin := by
        have hK_lt : K_nonlin ≤ K_nonlin + 1 := le_add_of_nonneg_right zero_le_one
        have hfrac : K_nonlin / (K_nonlin + 1) ≤ 1 := (div_le_one (by linarith)).mpr hK_lt
        have hid : K_nonlin * ρ = (K_nonlin / (K_nonlin + 1)) * ((κ₀ / 2) * cMin) := by
          dsimp only [ρ]
          field_simp [show K_nonlin + 1 ≠ 0 by linarith]
        rw [hid]
        calc (K_nonlin / (K_nonlin + 1)) * ((κ₀ / 2) * cMin)
          _ ≤ 1 * ((κ₀ / 2) * cMin) := mul_le_mul_of_nonneg_right hfrac (by positivity)
          _ = (κ₀ / 2) * cMin := one_mul _
      exact h1.trans h2
    calc K_nonlin * ‖E t‖ ^ 3
      _ = (K_nonlin * ‖E t‖) * ‖E t‖ ^ 2 := by ring
      _ ≤ ((κ₀ / 2) * cMin) * ‖E t‖ ^ 2 := mul_le_mul_of_nonneg_right hK_step (sq_nonneg _)
      _ = (κ₀ / 2) * (cMin * ‖E t‖ ^ 2) := by ring
      _ ≤ (κ₀ / 2) * p.lyapVal w₂ w₃ t (E t) := mul_le_mul_of_nonneg_left hL_norm (by positivity)
  have hsplit_deriv :
      2 * e₁ * crop (p.perturbationDrift t (E t)) +
      2 * w₂ * e₂ * ((p.lmb * (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) +
        p.m₁ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₂ +
        exp₂ t * susceptiblePest (p.perturbationDrift t (E t))) +
      2 * w₃ * e₃ * ((p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂))) * e₃ +
        exp₃ t * infectedPest (p.perturbationDrift t (E t))) +
      2 * e₄ * biopesticide (p.perturbationDrift t (E t)) +
      2 * e₅ * chemPesticide (p.perturbationDrift t (E t)) =
      ((-2 * p.r * e₁ ^ 2 + (-2 * (p.α * p.k) * e₁ * susceptiblePest (E t)) +
        (-2 * (p.φ * p.α * p.k) * e₁ * infectedPest (E t))) +
      (-2 * w₂ * σ₂ * e₂ ^ 2) +
      (-2 * w₃ * σ₃ * e₃ ^ 2 +
        2 * w₃ * e₃ * (p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t))) +
      (2 * e₄ * (p.θ * (p.d + p.δ) * infectedPest (E t)) - 2 * p.γ * e₄ ^ 2) +
      (-2 * p.μ * e₅ ^ 2)) +
      (2 * e₁ * (-p.r * e₁ ^ 2 / p.k - p.α * e₁ * susceptiblePest (E t) -
        p.φ * p.α * e₁ * infectedPest (E t)) +
      2 * w₂ * e₂ * (exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
        p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t))) +
      2 * w₃ * e₃ * (exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
        p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)))) := by
    rw [crop_perturbationDrift, susceptiblePest_perturbationDrift, infectedPest_perturbationDrift,
      biopesticide_perturbationDrift, chemPesticide_perturbationDrift]
    have h_e1 : crop (E t) = e₁ := rfl
    have h_s2 : exp₂ t * susceptiblePest (E t) = e₂ := rfl
    have h_s3 : exp₃ t * infectedPest (E t) = e₃ := rfl
    have h_e4 : biopesticide (E t) = e₄ := rfl
    have h_e5 : chemPesticide (E t) = e₅ := rfl
    rw [h_e1, h_e4, h_e5]
    dsimp only [σ₂, σ₃]
    have h_mul2 :
        exp₂ t * (p.c₁ * p.α * (p.k + e₁) * susceptiblePest (E t) -
          p.lmb * susceptiblePest (E t) * (p.vStar t + e₄) - p.d * susceptiblePest (E t) -
          p.m₁ * (p.sStar t + e₅) * susceptiblePest (E t)) =
        (p.c₁ * p.α * p.k - p.d - p.lmb * p.vStar t - p.m₁ * p.sStar t) * e₂ +
        exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
          p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)) := by
      calc _ = (p.c₁ * p.α * p.k - p.d - p.lmb * p.vStar t - p.m₁ * p.sStar t) *
            (exp₂ t * susceptiblePest (E t)) +
            exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
              p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t)) := by ring
        _ = _ := by rw [h_s2]
    have h_mul3 :
        exp₃ t * (p.c₂ * p.φ * p.α * (p.k + e₁) * infectedPest (E t) +
          p.lmb * susceptiblePest (E t) * (p.vStar t + e₄) -
          (p.d + p.δ) * infectedPest (E t) - p.m₂ * (p.sStar t + e₅) * infectedPest (E t)) =
        (p.c₂ * p.φ * p.α * p.k - (p.d + p.δ) - p.m₂ * p.sStar t) * e₃ +
        p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t) +
        exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
          p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)) := by
      calc _ = (p.c₂ * p.φ * p.α * p.k - (p.d + p.δ) - p.m₂ * p.sStar t) *
            (exp₃ t * infectedPest (E t)) +
            p.lmb * p.vStar t * exp₃ t * susceptiblePest (E t) +
            exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
              p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t)) := by ring
        _ = _ := by rw [h_s3]
    rw [h_mul2, h_mul3]
    field_simp [hp.k_ne_zero]
    ring
  have hlyap_sum : p.lyapVal w₂ w₃ t (E t) = e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2 +
      e₄ ^ 2 + e₅ ^ 2 := rfl
  rw [hlyap_sum] at hK_cub
  rw [hsplit_deriv, hlyap_sum]
  have hnonlin_sum :
      2 * e₁ * (-p.r * e₁ ^ 2 / p.k - p.α * e₁ * susceptiblePest (E t) -
        p.φ * p.α * e₁ * infectedPest (E t)) +
      2 * w₂ * e₂ * (exp₂ t * (p.c₁ * p.α * e₁ * susceptiblePest (E t) -
        p.lmb * susceptiblePest (E t) * e₄ - p.m₁ * e₅ * susceptiblePest (E t))) +
      2 * w₃ * e₃ * (exp₃ t * (p.c₂ * p.φ * p.α * e₁ * infectedPest (E t) +
        p.lmb * susceptiblePest (E t) * e₄ - p.m₂ * e₅ * infectedPest (E t))) ≤
      K_nonlin * ‖E t‖ ^ 3 := by
    have hK_eq : K_nonlin * ‖E t‖ ^ 3 =
        2 * (p.r / p.k + p.α + p.φ * p.α) * ‖E t‖ ^ 3 +
        2 * w₂ * E_g₂ ^ 2 * (p.c₁ * p.α + p.lmb + p.m₁) * ‖E t‖ ^ 3 +
        2 * w₃ * E_g₃ ^ 2 * (p.c₂ * p.φ * p.α + p.lmb + p.m₂) * ‖E t‖ ^ 3 := by
      dsimp only [K_nonlin]; ring
    linarith
  linarith

private theorem tendsto_lyapVal {α : Type*} {l : Filter α} {p : IPMParams}
    (hp : p.HasStandingAssumptions) {w₂ w₃ t₀ : ℝ} {E₀ : State} {τ : α → ℝ} {F : α → State}
    (hτ : Tendsto τ l (𝓝 t₀)) (hF : Tendsto F l (𝓝 E₀)) :
    Tendsto (fun a ↦ p.lyapVal w₂ w₃ (τ a) (F a)) l (𝓝 (p.lyapVal w₂ w₃ t₀ E₀)) := by
  have hv := ((p.continuous_vGauge hp).tendsto t₀).comp hτ
  have hs := ((p.continuous_sGauge hp).tendsto t₀).comp hτ
  exact ((((((continuous_crop.tendsto E₀).comp hF).pow 2).add
    (tendsto_const_nhds.mul ((((Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul hv).add (tendsto_const_nhds.mul hs))).mul
        ((continuous_susceptiblePest.tendsto E₀).comp hF)).pow 2))).add
    (tendsto_const_nhds.mul ((((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul hs)).mul
        ((continuous_infectedPest.tendsto E₀).comp hF)).pow 2))).add
    (((continuous_biopesticide.tendsto E₀).comp hF).pow 2)).add
    (((continuous_chemPesticide.tendsto E₀).comp hF).pow 2)

private theorem isLocallyAsymptoticallyStable_of_avg {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂)) :
    p.IsLocallyAsymptoticallyStablePestFree := by
  set σ₂ := p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) -
    (p.c₁ * p.α * p.k - p.d)
  set σ₃ := p.m₂ * p.sᵢ / (p.μ * p.τ₂) - (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ))
  have hσ₂ : 0 < σ₂ := sub_pos.mpr h₂
  have hσ₃ : 0 < σ₃ := sub_pos.mpr h₃
  set C_g₂ := p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ)
  set C_g₃ := p.m₂ * (p.sᵢ / p.μ)
  set E_g₂ := Real.exp C_g₂
  set E_g₃ := Real.exp C_g₃
  set D₁ := 2 * (p.α * p.k * E_g₂)
  set D₂ := 2 * (p.φ * p.α * p.k * E_g₃)
  set D₃ := 2 * (p.lmb * p.vStarZeroPlus * E_g₃ * E_g₂)
  set D₄ := 2 * (p.θ * (p.d + p.δ) * E_g₃)
  set κ₀ := min (min (p.r / 2) (min p.γ (2 * p.μ))) (min σ₂ (σ₃ / 2))
  have hκ₀ : 0 < κ₀ :=
    lt_min (lt_min (half_pos hp.r_pos) (lt_min hp.γ_pos (by linarith [hp.μ_pos])))
      (lt_min hσ₂ (half_pos hσ₃))
  set w₃ := max 1 ((D₂ ^ 2 / p.r + D₄ ^ 2 / p.γ) / σ₃ + 1)
  have hw₃_pos : 0 < w₃ := zero_lt_one.trans_le (le_max_left _ _)
  set w₂ := max 1 ((D₁ ^ 2 / p.r + w₃ * (D₃ ^ 2 / (2 * σ₃))) / σ₂ + 1)
  have hw₂_pos : 0 < w₂ := zero_lt_one.trans_le (le_max_left _ _)
  set cMin := min 1 (min (w₂ * Real.exp (-2 * C_g₂)) (w₃ * Real.exp (-2 * C_g₃)))
  set cMax := max 1 (max (w₂ * Real.exp (2 * C_g₂)) (w₃ * Real.exp (2 * C_g₃)))
  have hcMin : 0 < cMin := lt_min zero_lt_one (lt_min (mul_pos hw₂_pos (Real.exp_pos _))
    (mul_pos hw₃_pos (Real.exp_pos _)))
  have hcMax : 1 ≤ cMax := le_max_left _ _
  set K_nonlin := 2 * (p.r / p.k + p.α + p.φ * p.α) +
    2 * w₂ * E_g₂ ^ 2 * (p.c₁ * p.α + p.lmb + p.m₁) +
    2 * w₃ * E_g₃ ^ 2 * (p.c₂ * p.φ * p.α + p.lmb + p.m₂)
  have hK_nonlin : 0 ≤ K_nonlin := by
    have := hp.r_nonneg; have := hp.k_pos; have := hp.α_nonneg; have := hp.φ_nonneg
    have := hp.c₁_nonneg; have := hp.lmb_nonneg; have := hp.m₁_nonneg
    have := hp.c₂_nonneg; have := hp.m₂_nonneg
    positivity
  set ρ := κ₀ * cMin / (2 * (K_nonlin + 1))
  have hρ : 0 < ρ := by positivity
  -- Step 2: Local Lyapunov stability
  have hLyap : p.IsLocallyStablePestFree := by
    intro ε hε
    let rTarget : ℝ := min ε ρ
    have hrTarget : 0 < rTarget := lt_min hε hρ
    let δ : ℝ := Real.sqrt (cMin / cMax) * rTarget
    have hδ : 0 < δ :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hcMin (zero_lt_one.trans_le hcMax))) hrTarget
    refine ⟨δ, hδ, fun X₀ X hX hX₀_dist t ht ↦ ?_⟩
    let E := p.perturbation X
    let L_traj : ℝ → ℝ := fun s ↦ p.lyapVal w₂ w₃ s (E s)
    have hL_cont_Ioi : ContinuousOn L_traj (Ioi 0) := fun s hs ↦
      ContinuousAt.continuousWithinAt
        (p.tendsto_lyapVal hp continuousAt_id (hX.continuousAt_perturbation hp hs))
    have hL_tendsto0 :
        Tendsto L_traj (𝓝[>] 0) (𝓝 (p.lyapVal w₂ w₃ 0 (X₀ - p.pestFreeInitial))) :=
      p.tendsto_lyapVal hp (tendsto_id.mono_left nhdsWithin_le_nhds)
        (hX.tendsto_perturbation_zero_right hp)
    have hL0_lt : p.lyapVal w₂ w₃ 0 (X₀ - p.pestFreeInitial) < cMin * rTarget ^ 2 := by
      have h1 := (p.lyapVal_bounds hp hw₂_pos hw₃_pos 0 le_rfl (X₀ - p.pestFreeInitial)).2
      have hsq : ‖X₀ - p.pestFreeInitial‖ ^ 2 < (cMin / cMax) * rTarget ^ 2 := by
        calc ‖X₀ - p.pestFreeInitial‖ ^ 2
          _ < δ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (X₀ - p.pestFreeInitial), hδ]) hX₀_dist
          _ = (cMin / cMax) * rTarget ^ 2 := by
              dsimp only [δ]
              rw [mul_pow, Real.sq_sqrt (div_nonneg hcMin.le (zero_lt_one.trans_le hcMax).le)]
      have h2 : cMax * ‖X₀ - p.pestFreeInitial‖ ^ 2 < cMax * ((cMin / cMax) * rTarget ^ 2) :=
        mul_lt_mul_of_pos_left hsq (zero_lt_one.trans_le hcMax)
      have h3 : cMax * ((cMin / cMax) * rTarget ^ 2) = cMin * rTarget ^ 2 := by
        have hcMax_ne : cMax ≠ 0 := (zero_lt_one.trans_le hcMax).ne'
        field_simp [hcMax_ne]
      linarith
    have h_all_lt : ∀ s > 0, L_traj s < cMin * rTarget ^ 2 := by
      by_contra! hex
      let S : Set ℝ := {s : ℝ | 0 < s ∧ cMin * rTarget ^ 2 ≤ L_traj s}
      have hS_ne : S.Nonempty := by rcases hex with ⟨s, hs, hle⟩; exact ⟨s, hs, hle⟩
      have hnear0 : ∀ᶠ s in 𝓝[>] 0, L_traj s < cMin * rTarget ^ 2 :=
        (tendsto_order.mp hL_tendsto0).2 (cMin * rTarget ^ 2) hL0_lt
      rw [eventually_nhdsWithin_iff] at hnear0
      obtain ⟨r₀, hr₀, h_near⟩ := Metric.eventually_nhds_iff.mp hnear0
      let t₀ : ℝ := sInf S
      have ht₀_pos : 0 < t₀ := by
        have h_r₀_le : ∀ s ∈ S, r₀ ≤ s := fun s hs ↦ by
          by_contra! hlt
          have hdist : dist s 0 < r₀ := by simpa [Real.dist_eq, abs_of_pos hs.1] using hlt
          exact hs.2.not_gt (h_near hdist hs.1)
        exact hr₀.trans_le (le_csInf hS_ne h_r₀_le)
      have hlt_before : ∀ s ∈ Ioo 0 t₀, L_traj s < cMin * rTarget ^ 2 := fun s hs ↦ by
        by_contra! hge
        exact hs.2.not_ge (csInf_le ⟨0, fun u hu ↦ hu.1.le⟩ ⟨hs.1, hge⟩)
      have hanti_before : AntitoneOn L_traj (Ioo 0 t₀) := by
        intro u hu v hv huv
        have hIco : AntitoneOn L_traj (Ico u t₀) := by
          refine p.antitoneOn_Ico_of_slice_nonpos hp hu.1.le
            (hL_cont_Ioi.mono fun r hr ↦ hu.1.trans_le hr.1) ?_
          intro r hr himp
          have hnorm_r : ‖E r‖ ≤ ρ := by
            have h1 := (p.lyapVal_bounds hp hw₂_pos hw₃_pos r (hu.1.trans_le hr.1.le).le (E r)).1
            have h2 := hlt_before r ⟨hu.1.trans hr.1, hr.2⟩
            have hsq : ‖E r‖ ^ 2 ≤ rTarget ^ 2 := by nlinarith [hcMin]
            exact ((sq_le_sq₀ (norm_nonneg _) hrTarget.le).mp hsq).trans (min_le_right _ _)
          obtain ⟨L', hL_d, hL_le⟩ :=
            p.hasDerivAt_lyapVal_le hp h₂ h₃ hX r (hu.1.trans hr.1) himp hnorm_r
          refine ⟨L', hL_d, ?_⟩
          have hnn : 0 ≤ L_traj r := by
            have h1 := (p.lyapVal_bounds hp hw₂_pos hw₃_pos r (hu.1.trans_le hr.1.le).le (E r)).1
            exact (mul_nonneg hcMin.le (sq_nonneg _)).trans h1
          exact hL_le.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith [hκ₀]) hnn)
        exact hIco ⟨le_rfl, hu.2⟩ ⟨huv, hv.2⟩ huv
      have hle_before :
          ∀ s ∈ Ioo 0 t₀, L_traj s ≤ p.lyapVal w₂ w₃ 0 (X₀ - p.pestFreeInitial) := fun s hs ↦
        le_of_tendsto_zero_right_and_antitoneOn_Ioo hL_tendsto0 hanti_before hs
      have hL_t₀_le : L_traj t₀ ≤ p.lyapVal w₂ w₃ 0 (X₀ - p.pestFreeInitial) := by
        have hcont_left : ContinuousWithinAt L_traj (Ioo 0 t₀) t₀ :=
          (hL_cont_Ioi t₀ ht₀_pos).continuousAt (Ioi_mem_nhds ht₀_pos) |>.continuousWithinAt
        have h_mem_cl : t₀ ∈ closure (Ioo 0 t₀) := by
          rw [closure_Ioo ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩
        have h_neBot : (𝓝[Ioo 0 t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h_mem_cl
        exact le_of_tendsto hcont_left (by
          filter_upwards [self_mem_nhdsWithin] with s hs using hle_before s hs)
      have hL_t₀_lt : L_traj t₀ < cMin * rTarget ^ 2 := hL_t₀_le.trans_lt hL0_lt
      have h_near_t₀ : ∀ᶠ s in 𝓝 t₀, L_traj s < cMin * rTarget ^ 2 :=
        ((hL_cont_Ioi t₀ ht₀_pos).continuousAt (Ioi_mem_nhds ht₀_pos)).eventually_lt
          continuousAt_const hL_t₀_lt
      obtain ⟨δ₁, hδ₁, h_ball⟩ := Metric.eventually_nhds_iff.mp h_near_t₀
      obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne
        (show t₀ < t₀ + δ₁ by linarith)
      have hdist : dist s t₀ < δ₁ := by
        have ht₀_le_s : t₀ ≤ s := csInf_le ⟨0, fun u hu ↦ hu.1.le⟩ hs_mem
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀_le_s)]
        linarith
      exact hs_mem.2.not_gt (h_ball hdist)
    have h_norm_lt : ‖E t‖ < rTarget := by
      have h1 := (p.lyapVal_bounds hp hw₂_pos hw₃_pos t ht.le (E t)).1
      have h2 := h_all_lt t ht
      have hsq : ‖E t‖ ^ 2 < rTarget ^ 2 := by nlinarith [hcMin]
      exact (sq_lt_sq₀ (norm_nonneg _) hrTarget.le).mp hsq
    exact h_norm_lt.trans_le (min_le_left _ _)
  -- Step 3: Local asymptotic attraction using the same Lyapunov radius `ρ`
  refine ⟨hLyap, ?_⟩
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := hLyap ρ hρ
  refine ⟨δ₀, hδ₀, fun X₀ X hX hX₀_dist ↦ ?_⟩
  have hnorm_le : ∀ t > 0, ‖p.perturbation X t‖ ≤ ρ :=
    fun t ht ↦ (hδ₀_ball X₀ X hX hX₀_dist t ht).le
  let f : ℝ → ℝ := fun t ↦ Real.exp ((κ₀ / 2) * t) * p.lyapVal w₂ w₃ t (p.perturbation X t)
  have hf_cont : ContinuousOn f (Ici 1) := fun s hs ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).mul
      (p.tendsto_lyapVal hp continuousAt_id
        (hX.continuousAt_perturbation hp (zero_lt_one.trans_le hs)))).continuousWithinAt
  have hf_anti : AntitoneOn f (Ici 1) := by
    refine p.antitoneOn_of_slice_nonpos hp zero_le_one hf_cont ?_
    intro t ht himp
    have ht_pos : 0 < t := zero_lt_one.trans ht
    obtain ⟨L', hL_d, hL_le⟩ :=
      p.hasDerivAt_lyapVal_le hp h₂ h₃ hX t ht_pos himp (hnorm_le t ht_pos)
    have he_d : HasDerivAt (fun r : ℝ ↦ Real.exp ((κ₀ / 2) * r))
        ((κ₀ / 2) * Real.exp ((κ₀ / 2) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (κ₀ / 2)).exp
    refine ⟨_, he_d.mul hL_d, ?_⟩
    have hid : (κ₀ / 2) * Real.exp ((κ₀ / 2) * t) * p.lyapVal w₂ w₃ t (p.perturbation X t) +
        Real.exp ((κ₀ / 2) * t) * L' =
        Real.exp ((κ₀ / 2) * t) * (L' + (κ₀ / 2) * p.lyapVal w₂ w₃ t (p.perturbation X t)) := by
      ring
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hnorm_decay : ∀ t ≥ 1, ‖p.perturbation X t‖ ^ 2 ≤
      (p.lyapVal w₂ w₃ 1 (p.perturbation X 1) / cMin) * Real.exp (-(κ₀ / 2) * (t - 1)) := by
    intro t ht
    have hL_le : p.lyapVal w₂ w₃ t (p.perturbation X t) ≤
        p.lyapVal w₂ w₃ 1 (p.perturbation X 1) * Real.exp (-(κ₀ / 2) * (t - 1)) := by
      have hstep := mul_le_mul_of_nonneg_right (hf_anti le_rfl ht ht)
        (Real.exp_pos (-(κ₀ / 2) * t)).le
      calc p.lyapVal w₂ w₃ t (p.perturbation X t)
        _ = (Real.exp ((κ₀ / 2) * t) * p.lyapVal w₂ w₃ t (p.perturbation X t)) *
              Real.exp (-(κ₀ / 2) * t) := by
            rw [mul_comm (Real.exp ((κ₀ / 2) * t)) _, mul_assoc, ← Real.exp_add,
              show (κ₀ / 2) * t + -(κ₀ / 2) * t = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ (Real.exp ((κ₀ / 2) * 1) * p.lyapVal w₂ w₃ 1 (p.perturbation X 1)) *
              Real.exp (-(κ₀ / 2) * t) := hstep
        _ = p.lyapVal w₂ w₃ 1 (p.perturbation X 1) * Real.exp (-(κ₀ / 2) * (t - 1)) := by
            rw [mul_comm (Real.exp ((κ₀ / 2) * 1)) _, mul_assoc, ← Real.exp_add]
            congr 2; ring
    have hc := (p.lyapVal_bounds hp hw₂_pos hw₃_pos t (zero_le_one.trans ht) (p.perturbation X t)).1
    rw [div_mul_eq_mul_div, le_div_iff₀ hcMin]
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_lim : Tendsto (fun t ↦ ‖p.perturbation X t‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ ↦
        (p.lyapVal w₂ w₃ 1 (p.perturbation X 1) / cMin) * Real.exp (-(κ₀ / 2) * (t - 1)))
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(κ₀ / 2) * (t - 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).const_mul_atTop_of_neg
            (by linarith))
      simpa [mul_zero] using tendsto_const_nhds.mul hexp0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t _ using sq_nonneg _
    · filter_upwards [eventually_ge_atTop 1] with t ht using hnorm_decay t ht
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖p.perturbation X t‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Local Lyapunov stability of `pestFreeOrbit` under the unified time-averaged thresholds for
arbitrary impulse periods `τ₁, τ₂ > 0`. -/
theorem isLocallyStablePestFree_of_avg {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂)) :
    p.IsLocallyStablePestFree :=
  (isLocallyAsymptoticallyStable_of_avg hp h₂ h₃).1

/-- Local asymptotic stability of `pestFreeOrbit` under the unified time-averaged thresholds for
arbitrary impulse periods `τ₁, τ₂ > 0`. -/
theorem isLocallyAsymptoticallyStablePestFree_of_avg {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂)) :
    p.IsLocallyAsymptoticallyStablePestFree :=
  isLocallyAsymptoticallyStable_of_avg hp h₂ h₃

/-- Global asymptotic stability of `pestFreeOrbit` under the unified time-averaged thresholds for
arbitrary impulse periods `τ₁, τ₂ > 0`. -/
theorem isGloballyAsymptoticallyStablePestFree_of_avg {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂)) :
    p.IsGloballyAsymptoticallyStablePestFree :=
  ⟨p.isLocallyStablePestFree_of_avg hp h₂ h₃, fun _ hX₀ hx₀ _ hX ↦
    p.tendsto_sub_pestFreeOrbit_of_avg hp h₂ h₃ hX₀ hx₀ hX⟩

/-! ## 4. Paper Theorems: Floquet Criterion, Equal Periods, Distinct Periods, and Subcases -/

/-- Equal-period Floquet multiplier stability theorem: when `τ₁ = τ₂`, if the Floquet multipliers
`floquetMultiplier₂ < 1` and `floquetMultiplier₃ < 1`, then `pestFreeOrbit` is both locally and
globally asymptotically stable. -/
theorem stability_of_floquetMultipliers_lt_one {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) (h₂ : p.floquetMultiplier₂ < 1) (h₃ : p.floquetMultiplier₃ < 1) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  rw [p.floquetMultiplier₂_lt_one_iff hp hτ] at h₂
  rw [p.floquetMultiplier₃_lt_one_iff hp hτ] at h₃
  have h₂' :
      p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
    have hmul : (p.c₁ * p.α * p.k - p.d) * p.τ₁ <
        (p.lmb * p.vᵢ / p.γ + p.m₁ * p.sᵢ / p.μ) := by linarith
    have hdiv := (lt_div_iff₀ hp.τ₁_pos).mpr hmul
    have hid : (p.lmb * p.vᵢ / p.γ + p.m₁ * p.sᵢ / p.μ) / p.τ₁ =
        p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
      rw [hτ]; ring
    linarith
  have h₃' : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by
    have hmul : (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) * p.τ₁ < p.m₂ * p.sᵢ / p.μ := by
      linarith
    have hdiv := (lt_div_iff₀ hp.τ₁_pos).mpr hmul
    have hid : (p.m₂ * p.sᵢ / p.μ) / p.τ₁ = p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by rw [hτ]; ring
    linarith
  exact ⟨p.isLocallyAsymptoticallyStablePestFree_of_avg hp h₂' h₃',
    p.isGloballyAsymptoticallyStablePestFree_of_avg hp h₂' h₃'⟩

/-- Spectral monodromy formulation: when `τ₁ = τ₂`, if every real root `μ` of
`monodromyMatrix.charpoly` satisfies `|μ| < 1`, then `pestFreeOrbit` is both locally and globally
asymptotically stable. -/
theorem stability_of_charpoly_monodromyMatrix_roots_lt_one {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂)
    (hspec : ∀ μ : ℝ, p.monodromyMatrix.charpoly.IsRoot μ → |μ| < 1) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  obtain ⟨h₂, h₃⟩ := (p.forall_isRoot_charpoly_monodromyMatrix_abs_lt_one_iff hp hτ).mp hspec
  exact p.stability_of_floquetMultipliers_lt_one hp hτ h₂ h₃

private theorem vStarMin_le_avg {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.vStarMin ≤ p.vᵢ / (p.γ * p.τ₁) := by
  have hmul : p.vStarMin * p.τ₁ ≤ p.vᵢ / p.γ := by
    calc p.vStarMin * p.τ₁
      _ = ∫ t in (0 : ℝ)..p.τ₁, p.vStarMin := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      _ ≤ ∫ t in (0 : ℝ)..p.τ₁, p.vStar t :=
          intervalIntegral.integral_mono_on hp.τ₁_pos.le intervalIntegrable_const
            (p.intervalIntegrable_vStar hp 0 p.τ₁) fun t _ ↦ p.vStarMin_le_vStar hp t
      _ = p.vᵢ / p.γ := p.integral_vStar_zero_τ₁ hp
  rw [← div_div]
  exact (le_div_iff₀ hp.τ₁_pos).mpr hmul

private theorem sStarMin_le_avg {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.sStarMin ≤ p.sᵢ / (p.μ * p.τ₂) := by
  have hmul : p.sStarMin * p.τ₂ ≤ p.sᵢ / p.μ := by
    calc p.sStarMin * p.τ₂
      _ = ∫ t in (0 : ℝ)..p.τ₂, p.sStarMin := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      _ ≤ ∫ t in (0 : ℝ)..p.τ₂, p.sStar t :=
          intervalIntegral.integral_mono_on hp.τ₂_pos.le intervalIntegrable_const
            (p.intervalIntegrable_sStar hp 0 p.τ₂) fun t _ ↦ p.sStarMin_le_sStar hp t
      _ = p.sᵢ / p.μ := p.integral_sStar_zero_τ₂ hp
  rw [← div_div]
  exact (le_div_iff₀ hp.τ₂_pos).mpr hmul

/-- Equal-period endpoint stability theorem: when `τ₁ = τ₂`, if
`c₁ α k - d < λ v^*(0⁺) exp(-γ τ₁) + m₁ s^*(0⁺) exp(-μ τ₁)` and
`c₂ φ k α - (d + δ) < m₂ s^*(0⁺) exp(-μ τ₁)`, then `pestFreeOrbit` is both locally and globally
asymptotically stable. -/
theorem stability_same_period_of_pointwise {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂)
    (h₂ : p.c₁ * p.α * p.k - p.d <
      p.lmb * p.vStarZeroPlus * Real.exp (-p.γ * p.τ₁) +
        p.m₁ * p.sStarZeroPlus * Real.exp (-p.μ * p.τ₁))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) <
      p.m₂ * p.sStarZeroPlus * Real.exp (-p.μ * p.τ₁)) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have hv_le : p.vStarZeroPlus * Real.exp (-p.γ * p.τ₁) ≤ p.vᵢ / (p.γ * p.τ₁) := by
    rw [vStarZeroPlus_def]
    calc p.vᵢ / (1 - Real.exp (-p.γ * p.τ₁)) * Real.exp (-p.γ * p.τ₁)
      _ = p.vStarMin := by rw [vStarMin_def]; ring
      _ ≤ p.vᵢ / (p.γ * p.τ₁) := p.vStarMin_le_avg hp
  have hs_le : p.sStarZeroPlus * Real.exp (-p.μ * p.τ₂) ≤ p.sᵢ / (p.μ * p.τ₂) := by
    rw [sStarZeroPlus_def]
    calc p.sᵢ / (1 - Real.exp (-p.μ * p.τ₂)) * Real.exp (-p.μ * p.τ₂)
      _ = p.sStarMin := by rw [sStarMin_def]; ring
      _ ≤ p.sᵢ / (p.μ * p.τ₂) := p.sStarMin_le_avg hp
  have hv_mul := mul_le_mul_of_nonneg_left hv_le hp.lmb_nonneg
  have hs₁_mul := mul_le_mul_of_nonneg_left (hτ ▸ hs_le) hp.m₁_nonneg
  have hs₂_mul := mul_le_mul_of_nonneg_left (hτ ▸ hs_le) hp.m₂_nonneg
  have h₂_avg :
      p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
    have hmul₁ : p.lmb * (p.vStarZeroPlus * Real.exp (-p.γ * p.τ₁)) =
        p.lmb * p.vStarZeroPlus * Real.exp (-p.γ * p.τ₁) := by ring
    have hmul₂ : p.m₁ * (p.sStarZeroPlus * Real.exp (-p.μ * p.τ₁)) =
        p.m₁ * p.sStarZeroPlus * Real.exp (-p.μ * p.τ₁) := by ring
    have hmul₁' : p.lmb * (p.vᵢ / (p.γ * p.τ₁)) = p.lmb * p.vᵢ / (p.γ * p.τ₁) := by ring
    have hmul₂' : p.m₁ * (p.sᵢ / (p.μ * p.τ₁)) = p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by rw [hτ]; ring
    linarith
  have h₃_avg : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by
    have hmul₃ : p.m₂ * (p.sStarZeroPlus * Real.exp (-p.μ * p.τ₁)) =
        p.m₂ * p.sStarZeroPlus * Real.exp (-p.μ * p.τ₁) := by ring
    have hmul₃' : p.m₂ * (p.sᵢ / (p.μ * p.τ₁)) = p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by rw [hτ]; ring
    linarith
  exact ⟨p.isLocallyAsymptoticallyStablePestFree_of_avg hp h₂_avg h₃_avg,
    p.isGloballyAsymptoticallyStablePestFree_of_avg hp h₂_avg h₃_avg⟩

/-- Equal-period pointwise stability criterion quantified over every half-open impulse period
`(n τ₁, (n + 1) τ₁]` with carrying-capacity factor `k` in `c₁ α k`. -/
theorem stability_same_period_of_cond1 {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂)
    (h₂ : ∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁),
      p.c₁ * p.α * p.k - p.d -
        p.lmb * p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) /
          (1 - Real.exp (-p.γ * p.τ₁)) -
        p.m₁ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₁)) /
          (1 - Real.exp (-p.μ * p.τ₁)) < 0)
    (h₃ : ∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁),
      p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) -
        p.m₂ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₁)) /
          (1 - Real.exp (-p.μ * p.τ₁)) < 0) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have ht : p.τ₁ ∈ Ioc (((0 : ℕ) : ℝ) * p.τ₁) ((((0 : ℕ) : ℝ) + 1) * p.τ₁) := by
    simp [hp.τ₁_pos]
  have h₂0 := h₂ 0 p.τ₁ ht
  have h₃0 := h₃ 0 p.τ₁ ht
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h₂0 h₃0
  refine p.stability_same_period_of_pointwise hp hτ ?_ ?_
  · rw [vStarZeroPlus_def, sStarZeroPlus_def, ← hτ]
    have hv : p.lmb * (p.vᵢ / (1 - Real.exp (-p.γ * p.τ₁))) * Real.exp (-p.γ * p.τ₁) =
        p.lmb * p.vᵢ * Real.exp (-p.γ * p.τ₁) / (1 - Real.exp (-p.γ * p.τ₁)) := by ring
    have hs : p.m₁ * (p.sᵢ / (1 - Real.exp (-p.μ * p.τ₁))) * Real.exp (-p.μ * p.τ₁) =
        p.m₁ * p.sᵢ * Real.exp (-p.μ * p.τ₁) / (1 - Real.exp (-p.μ * p.τ₁)) := by ring
    linarith
  · rw [sStarZeroPlus_def, ← hτ]
    have hs : p.m₂ * (p.sᵢ / (1 - Real.exp (-p.μ * p.τ₁))) * Real.exp (-p.μ * p.τ₁) =
        p.m₂ * p.sᵢ * Real.exp (-p.μ * p.τ₁) / (1 - Real.exp (-p.μ * p.τ₁)) := by ring
    linarith

/-- Two-period endpoint stability theorem: for arbitrary impulse periods `τ₁, τ₂ > 0`, if
`c₁ α k - d < λ vStarMin + m₁ sStarMin` and `c₂ φ k α - (d + δ) < m₂ sStarMin`, then
`pestFreeOrbit` is both locally and globally asymptotically stable. -/
theorem stability_two_periods_of_pointwise {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vStarMin + p.m₁ * p.sStarMin)
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sStarMin) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have hv_mul := mul_le_mul_of_nonneg_left (p.vStarMin_le_avg hp) hp.lmb_nonneg
  have hs₁_mul := mul_le_mul_of_nonneg_left (p.sStarMin_le_avg hp) hp.m₁_nonneg
  have hs₂_mul := mul_le_mul_of_nonneg_left (p.sStarMin_le_avg hp) hp.m₂_nonneg
  have h₂_avg :
      p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
    have hv' : p.lmb * (p.vᵢ / (p.γ * p.τ₁)) = p.lmb * p.vᵢ / (p.γ * p.τ₁) := by ring
    have hs' : p.m₁ * (p.sᵢ / (p.μ * p.τ₂)) = p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by ring
    linarith
  have h₃_avg : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by
    have hs' : p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) = p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by ring
    linarith
  exact ⟨p.isLocallyAsymptoticallyStablePestFree_of_avg hp h₂_avg h₃_avg,
    p.isGloballyAsymptoticallyStablePestFree_of_avg hp h₂_avg h₃_avg⟩

/-- Two-period pointwise stability criterion under separate biopesticide and chemical pesticide
period-interval inequalities with carrying-capacity factor `k` in `c₁ α k`. -/
theorem stability_two_periods_of_cond3 {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₁ : ∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁),
      p.c₁ * p.α * p.k - p.d -
        p.lmb * p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) /
          (1 - Real.exp (-p.γ * p.τ₁)) < 0)
    (h₂ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < 0)
    (h₃ : ∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₂) (((n : ℝ) + 1) * p.τ₂),
      p.c₁ * p.α * p.k - p.d -
        p.m₁ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₂)) /
          (1 - Real.exp (-p.μ * p.τ₂)) < 0) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have ht₁ : p.τ₁ ∈ Ioc (((0 : ℕ) : ℝ) * p.τ₁) ((((0 : ℕ) : ℝ) + 1) * p.τ₁) := by
    simp [hp.τ₁_pos]
  have ht₂ : p.τ₂ ∈ Ioc (((0 : ℕ) : ℝ) * p.τ₂) ((((0 : ℕ) : ℝ) + 1) * p.τ₂) := by
    simp [hp.τ₂_pos]
  have h₁0 := h₁ 0 p.τ₁ ht₁
  have h₃0 := h₃ 0 p.τ₂ ht₂
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h₁0 h₃0
  have hv_nn : 0 ≤ p.lmb * p.vStarMin := mul_nonneg hp.lmb_nonneg (p.vStarMin_nonneg hp)
  have hs₁_nn : 0 ≤ p.m₁ * p.sStarMin := mul_nonneg hp.m₁_nonneg (p.sStarMin_nonneg hp)
  have hs₂_nn : 0 ≤ p.m₂ * p.sStarMin := mul_nonneg hp.m₂_nonneg (p.sStarMin_nonneg hp)
  have hv_eq : p.lmb * p.vStarMin =
      p.lmb * p.vᵢ * Real.exp (-p.γ * p.τ₁) / (1 - Real.exp (-p.γ * p.τ₁)) := by
    rw [vStarMin_def]; ring
  have hs_eq : p.m₁ * p.sStarMin =
      p.m₁ * p.sᵢ * Real.exp (-p.μ * p.τ₂) / (1 - Real.exp (-p.μ * p.τ₂)) := by
    rw [sStarMin_def]; ring
  refine p.stability_two_periods_of_pointwise hp ?_ (by linarith)
  have hsum : (p.lmb * p.vStarMin + p.m₁ * p.sStarMin) - (p.c₁ * p.α * p.k - p.d) =
      (1 / 2) * (p.lmb * p.vStarMin - (p.c₁ * p.α * p.k - p.d)) +
        (1 / 2) * (p.m₁ * p.sStarMin - (p.c₁ * p.α * p.k - p.d)) +
        (1 / 2) * (p.lmb * p.vStarMin) + (1 / 2) * (p.m₁ * p.sStarMin) := by ring
  linarith

/-- Biopesticide-only impulsive control stability (`sᵢ = 0`): when chemical pesticide is absent,
if `c₁ α k - d < λ vᵢ / (γ τ₁)` and `c₂ φ k α < d + δ`, then `pestFreeOrbit` is both locally and
globally asymptotically stable. -/
theorem stability_subcase_bio_only {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hs : p.sᵢ = 0) (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁))
    (h₃ : p.c₂ * p.φ * p.k * p.α < p.d + p.δ) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have h₂' :
      p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
    simpa [hs] using h₂
  have h₃' : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by
    simpa [hs] using sub_neg.mpr h₃
  exact ⟨p.isLocallyAsymptoticallyStablePestFree_of_avg hp h₂' h₃',
    p.isGloballyAsymptoticallyStablePestFree_of_avg hp h₂' h₃'⟩

/-- Biopesticide-only pointwise stability criterion (`sᵢ = 0`) quantified over every half-open
period `(n τ₁, (n + 1) τ₁]`. -/
theorem stability_subcase_bio_only_of_pointwise {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hs : p.sᵢ = 0)
    (h₂ : ∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁),
      p.c₁ * p.α * p.k - p.d -
        p.lmb * p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) /
          (1 - Real.exp (-p.γ * p.τ₁)) < 0)
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < 0) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have ht₁ : p.τ₁ ∈ Ioc (((0 : ℕ) : ℝ) * p.τ₁) ((((0 : ℕ) : ℝ) + 1) * p.τ₁) := by
    simp [hp.τ₁_pos]
  have h₂0 := h₂ 0 p.τ₁ ht₁
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h₂0
  have hv_mul := mul_le_mul_of_nonneg_left (p.vStarMin_le_avg hp) hp.lmb_nonneg
  have hv_eq : p.lmb * p.vStarMin =
      p.lmb * p.vᵢ * Real.exp (-p.γ * p.τ₁) / (1 - Real.exp (-p.γ * p.τ₁)) := by
    rw [vStarMin_def]; ring
  have hv_avg : p.lmb * (p.vᵢ / (p.γ * p.τ₁)) = p.lmb * p.vᵢ / (p.γ * p.τ₁) := by ring
  exact p.stability_subcase_bio_only hp hs (by linarith) (by linarith)

/-- Chemical-only impulsive control stability (`vᵢ = 0`): when biopesticide is absent, if
`c₁ α k - d < m₁ sᵢ / (μ τ₂)` and `c₂ φ k α - (d + δ) < m₂ sᵢ / (μ τ₂)`, then `pestFreeOrbit`
is both locally and globally asymptotically stable. -/
theorem stability_subcase_chem_only {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hv : p.vᵢ = 0) (h₂ : p.c₁ * p.α * p.k - p.d < p.m₁ * p.sᵢ / (p.μ * p.τ₂))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂)) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have h₂' :
      p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
    simpa [hv] using h₂
  exact ⟨p.isLocallyAsymptoticallyStablePestFree_of_avg hp h₂' h₃,
    p.isGloballyAsymptoticallyStablePestFree_of_avg hp h₂' h₃⟩

/-- Chemical-only pointwise stability criterion (`vᵢ = 0`) quantified over every half-open period
`(n τ₂, (n + 1) τ₂]`. -/
theorem stability_subcase_chem_only_of_pointwise {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hv : p.vᵢ = 0)
    (h₂ : ∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₂) (((n : ℝ) + 1) * p.τ₂),
      p.c₁ * p.α * p.k - p.d -
        p.m₁ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₂)) /
          (1 - Real.exp (-p.μ * p.τ₂)) < 0)
    (h₃ : ∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₂) (((n : ℝ) + 1) * p.τ₂),
      p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) -
        p.m₂ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₂)) /
          (1 - Real.exp (-p.μ * p.τ₂)) < 0) :
    p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  have ht₂ : p.τ₂ ∈ Ioc (((0 : ℕ) : ℝ) * p.τ₂) ((((0 : ℕ) : ℝ) + 1) * p.τ₂) := by
    simp [hp.τ₂_pos]
  have h₂0 := h₂ 0 p.τ₂ ht₂
  have h₃0 := h₃ 0 p.τ₂ ht₂
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h₂0 h₃0
  have hs₁_mul := mul_le_mul_of_nonneg_left (p.sStarMin_le_avg hp) hp.m₁_nonneg
  have hs₂_mul := mul_le_mul_of_nonneg_left (p.sStarMin_le_avg hp) hp.m₂_nonneg
  have hs₁_eq : p.m₁ * p.sStarMin =
      p.m₁ * p.sᵢ * Real.exp (-p.μ * p.τ₂) / (1 - Real.exp (-p.μ * p.τ₂)) := by
    rw [sStarMin_def]; ring
  have hs₂_eq : p.m₂ * p.sStarMin =
      p.m₂ * p.sᵢ * Real.exp (-p.μ * p.τ₂) / (1 - Real.exp (-p.μ * p.τ₂)) := by
    rw [sStarMin_def]; ring
  have hs₁_avg : p.m₁ * (p.sᵢ / (p.μ * p.τ₂)) = p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by ring
  have hs₂_avg : p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) = p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by ring
  exact p.stability_subcase_chem_only hp hv (by linarith) (by linarith)

end IPMParams

end Papers.arxiv_2304_13548
