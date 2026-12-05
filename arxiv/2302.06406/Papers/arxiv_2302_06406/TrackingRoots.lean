module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2302_06406.SemiDiskApproximation

/-!
# Auxiliary Characteristic Roots and Tracking Eigenvalue Localization

This module formalizes the auxiliary characteristic roots `z₁, z₂` and the analytic eigenvalues
`ω₁, ω₂` of the tracking-type ParaDiag perturbation matrix, proving their ordering, continuous
`HasDerivAt` derivative formulas with respect to the real time-horizon parameter, monotonicity in
the number of time steps, and open/closed right half-disk localization for `α = -1` and `0 < φ < 1`
under standard Lean axioms.

## Main declarations

- `trackZ₁`, `trackZ₂`, `trackZ₁_def`, `trackZ₂_def`, `trackDisc_eq_mul`: auxiliary roots
  `z_{1,2} = (1 + φ² + ψ² ± √((1 + φ² + ψ²)² - 4 φ²)) / (2 φ)` and factorized discriminant.
- `trackZ₁_mul_trackZ₂`, `trackZ₁_add_trackZ₂`, `trackZ₁_sub_trackZ₂`, `trackZ₁_quad`,
  `trackZ₂_quad`, `trackZ₁_ne_trackZ₂`, `one_lt_abs_trackZ₁`, `abs_trackZ₂_lt_one`,
  `trackZ_bounds_of_mem_Ioo`, `trackZ₂_le_of_mem_Ioo`: algebraic identities, unit-circle separation,
  and ordering `0 < z₂ < 1 < z₁`, `z₂ ≤ φ` when `0 < φ < 1`.
- `trackOmegaPlus`, `trackOmegaMinus`, `trackOmegaPlus_def`, `trackOmegaMinus_def`,
  `re_trackOmegaPlus`, `im_trackOmegaPlus`, `re_trackOmegaMinus`, `im_trackOmegaMinus`,
  `star_trackOmegaPlus`: closed-form analytic perturbation eigenvalues `ω₁, ω₂` and their real and
  imaginary parts.
- `trackOmegaReReal`, `trackOmegaImReal`, `hasDerivAt_trackOmegaReReal`,
  `hasDerivAt_trackOmegaImReal`, `deriv_trackOmegaReReal_pos`, `deriv_trackOmegaImReal_pos`:
  real-exponent interpolants of `Re(ω)` and `Im(ω)` for `α = -1` and their positive derivatives.
- `re_trackOmegaPlus_lt_zero`, `re_trackOmegaPlus_strictMono`, `im_trackOmegaPlus_pos`,
  `im_trackOmegaPlus_strictMono`, `neg_half_lt_re_trackOmegaPlus`,
  `norm_half_add_trackOmegaPlus_lt_half`, `one_add_trackOmegaPlus_mem_openRightHalfDisk`,
  `one_add_trackOmegaMinus_mem_openRightHalfDisk`: discrete monotonicity and half-disk bounds.

## Source correspondence

Corresponds to `arXiv:2302.06406`:
- `src/apdx-pdta.tex`:
  `trackZ₁`, `trackZ₂`, `trackZ_bounds_of_mem_Ioo`, `trackZ₂_le_of_mem_Ioo`.
- `src/pd-track/anal.tex`:
  `trackOmegaPlus`, `trackOmegaMinus`.
- `src/apdx-pdta.tex`:
  `hasDerivAt_trackOmegaReReal`, `hasDerivAt_trackOmegaImReal`, `re_trackOmegaPlus_lt_zero`,
  `re_trackOmegaPlus_strictMono`, `im_trackOmegaPlus_pos`, `im_trackOmegaPlus_strictMono`,
  `neg_half_lt_re_trackOmegaPlus`, `norm_half_add_trackOmegaPlus_lt_half`,
  `one_add_trackOmegaPlus_mem_openRightHalfDisk`, `one_add_trackOmegaMinus_mem_openRightHalfDisk`.

## Formalization Notes

In `\label{lmm:apdx-proof:pd-track:thetas}`(b) (`src/apdx-pdta.tex`, line 48, `arXiv:2302.06406`),
positivity and strict monotonicity of `Im(ω)` require `0 < ψ` (when `ψ = 0`, `Im(ω) = 0`, and when
`ψ < 0`, `Im(ω) < 0` and strictly decreases; see `im_trackOmegaPlus_nonpos_counterexample`).
In the intended implicit-Euler tracking regime (`τ > 0`, `γ > 0`, `0 < φ < 1`),
`ψ = (τ / √γ) φ > 0` holds automatically.
-/

public section

namespace Papers.arxiv_2302_06406

/-! ### Section 1: Auxiliary roots `z₁`, `z₂` and their algebraic and order properties -/

/-- The larger-magnitude auxiliary root
`(1 + φ² + ψ² + √((1 + φ² + ψ²)² - 4 φ²)) / (2 φ)`. -/
noncomputable def trackZ₁ (φ ψ : ℝ) : ℝ :=
  (1 + φ ^ 2 + ψ ^ 2 + Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2)) / (2 * φ)

/-- Definitional unfolding lemma for `trackZ₁`. -/
theorem trackZ₁_def (φ ψ : ℝ) :
    trackZ₁ φ ψ =
      (1 + φ ^ 2 + ψ ^ 2 + Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2)) / (2 * φ) := by rfl

/-- The smaller-magnitude auxiliary root
`(1 + φ² + ψ² - √((1 + φ² + ψ²)² - 4 φ²)) / (2 φ)`. -/
noncomputable def trackZ₂ (φ ψ : ℝ) : ℝ :=
  (1 + φ ^ 2 + ψ ^ 2 - Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2)) / (2 * φ)

/-- Definitional unfolding lemma for `trackZ₂`. -/
theorem trackZ₂_def (φ ψ : ℝ) :
    trackZ₂ φ ψ =
      (1 + φ ^ 2 + ψ ^ 2 - Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2)) / (2 * φ) := by rfl

/-- Factorized discriminant identity
`(1 + φ² + ψ²)² - 4 φ² = ((1 + φ)² + ψ²) ((1 - φ)² + ψ²)`. -/
theorem trackDisc_eq_mul (φ ψ : ℝ) :
    (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 =
      ((1 + φ) ^ 2 + ψ ^ 2) * ((1 - φ) ^ 2 + ψ ^ 2) := by
  ring

/-- The discriminant `(1 + φ² + ψ²)² - 4 φ²` is nonnegative for all real `φ, ψ`. -/
theorem trackDisc_nonneg (φ ψ : ℝ) : 0 ≤ (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := by
  rw [trackDisc_eq_mul]
  positivity

/-- The discriminant `(1 + φ² + ψ²)² - 4 φ²` is strictly positive whenever `ψ ≠ 0`. -/
theorem trackDisc_pos_of_ne_zero (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    0 < (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := by
  rw [trackDisc_eq_mul]
  have hψ2 : 0 < ψ ^ 2 := sq_pos_of_ne_zero hψ
  exact mul_pos (by nlinarith [sq_nonneg (1 + φ)]) (by nlinarith [sq_nonneg (1 - φ)])

/-- The discriminant `(1 + φ² + ψ²)² - 4 φ²` is strictly positive whenever `0 < φ < 1`. -/
theorem trackDisc_pos_of_mem_Ioo {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    0 < (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := by
  rw [trackDisc_eq_mul]
  exact mul_pos (by nlinarith [sq_nonneg ψ]) (by nlinarith [sq_nonneg ψ])

/-- Product relation `trackZ₁ φ ψ * trackZ₂ φ ψ = 1` for `φ ≠ 0`. -/
theorem trackZ₁_mul_trackZ₂ {φ : ℝ} (hφ : φ ≠ 0) (ψ : ℝ) :
    trackZ₁ φ ψ * trackZ₂ φ ψ = 1 := by
  rw [trackZ₁_def, trackZ₂_def]
  set d := Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2)
  have hsq : d ^ 2 = (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := Real.sq_sqrt (trackDisc_nonneg φ ψ)
  have h2φ : 2 * φ ≠ 0 := mul_ne_zero two_ne_zero hφ
  field_simp [h2φ]
  linear_combination -hsq

/-- Sum relation `trackZ₁ φ ψ + trackZ₂ φ ψ = (1 + φ² + ψ²) / φ` for `φ ≠ 0`. -/
theorem trackZ₁_add_trackZ₂ {φ : ℝ} (hφ : φ ≠ 0) (ψ : ℝ) :
    trackZ₁ φ ψ + trackZ₂ φ ψ = (1 + φ ^ 2 + ψ ^ 2) / φ := by
  rw [trackZ₁_def, trackZ₂_def]
  field_simp [hφ]
  ring

/-- Difference formula
`trackZ₁ φ ψ - trackZ₂ φ ψ = √((1 + φ² + ψ²)² - 4 φ²) / φ` for `φ ≠ 0`. -/
theorem trackZ₁_sub_trackZ₂ {φ : ℝ} (hφ : φ ≠ 0) (ψ : ℝ) :
    trackZ₁ φ ψ - trackZ₂ φ ψ =
      Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) / φ := by
  rw [trackZ₁_def, trackZ₂_def]
  field_simp [hφ]
  ring

/-- Characteristic quadratic satisfied by `trackZ₁`:
`φ z₁² - (1 + φ² + ψ²) z₁ + φ = 0` for `φ ≠ 0`. -/
theorem trackZ₁_quad {φ : ℝ} (hφ : φ ≠ 0) (ψ : ℝ) :
    φ * trackZ₁ φ ψ ^ 2 - (1 + φ ^ 2 + ψ ^ 2) * trackZ₁ φ ψ + φ = 0 := by
  have hmul := trackZ₁_mul_trackZ₂ hφ ψ
  have hadd := trackZ₁_add_trackZ₂ hφ ψ
  have hsum : φ * (trackZ₁ φ ψ + trackZ₂ φ ψ) = 1 + φ ^ 2 + ψ ^ 2 := by
    rw [hadd]; exact mul_div_cancel₀ _ hφ
  linear_combination trackZ₁ φ ψ * hsum - φ * hmul

/-- Characteristic quadratic satisfied by `trackZ₂`:
`φ z₂² - (1 + φ² + ψ²) z₂ + φ = 0` for `φ ≠ 0`. -/
theorem trackZ₂_quad {φ : ℝ} (hφ : φ ≠ 0) (ψ : ℝ) :
    φ * trackZ₂ φ ψ ^ 2 - (1 + φ ^ 2 + ψ ^ 2) * trackZ₂ φ ψ + φ = 0 := by
  have hmul := trackZ₁_mul_trackZ₂ hφ ψ
  have hadd := trackZ₁_add_trackZ₂ hφ ψ
  have hsum : φ * (trackZ₁ φ ψ + trackZ₂ φ ψ) = 1 + φ ^ 2 + ψ ^ 2 := by
    rw [hadd]; exact mul_div_cancel₀ _ hφ
  linear_combination trackZ₂ φ ψ * hsum - φ * hmul

/-- The two roots `trackZ₁ φ ψ` and `trackZ₂ φ ψ` are distinct whenever `φ ≠ 0` and `ψ ≠ 0`. -/
theorem trackZ₁_ne_trackZ₂ {φ ψ : ℝ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    trackZ₁ φ ψ ≠ trackZ₂ φ ψ := by
  intro heq
  have hsub := trackZ₁_sub_trackZ₂ hφ ψ
  rw [heq, sub_self] at hsub
  have hsqrt : 0 < Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) :=
    Real.sqrt_pos.mpr (trackDisc_pos_of_ne_zero φ hψ)
  exact div_ne_zero hsqrt.ne' hφ hsub.symm

/-- For `φ ≠ 0` and `ψ ≠ 0`, `|trackZ₁ φ ψ| > 1`. -/
theorem one_lt_abs_trackZ₁ {φ ψ : ℝ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    1 < |trackZ₁ φ ψ| := by
  have hsqrt : 0 < Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) :=
    Real.sqrt_pos.mpr (trackDisc_pos_of_ne_zero φ hψ)
  have hA : 0 < 1 + φ ^ 2 + ψ ^ 2 := by positivity
  have h2φ : 0 < 2 * |φ| := mul_pos two_pos (abs_pos.mpr hφ)
  have hge : 2 * |φ| ≤ 1 + φ ^ 2 + ψ ^ 2 := by
    have : 0 ≤ (1 - |φ|) ^ 2 + ψ ^ 2 := by positivity
    nlinarith [sq_abs φ]
  rw [trackZ₁_def, abs_div, abs_of_pos (add_pos hA hsqrt), abs_mul, abs_of_pos two_pos,
    one_lt_div h2φ]
  linarith

/-- For `φ ≠ 0` and `ψ ≠ 0`, `|trackZ₂ φ ψ| < 1`. -/
theorem abs_trackZ₂_lt_one {φ ψ : ℝ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    |trackZ₂ φ ψ| < 1 := by
  have hmul : |trackZ₁ φ ψ| * |trackZ₂ φ ψ| = 1 := by
    rw [← abs_mul, trackZ₁_mul_trackZ₂ hφ ψ, abs_one]
  have h1 : 1 < |trackZ₁ φ ψ| := one_lt_abs_trackZ₁ hφ hψ
  nlinarith [abs_nonneg (trackZ₂ φ ψ)]

/-- Nonvanishing of `1 - α * trackZ₁ φ ψ ^ n` for `α ∈ {1, -1}`, `φ ≠ 0`, `ψ ≠ 0`, `1 ≤ n`. -/
theorem one_sub_mul_trackZ₁_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    1 - α * trackZ₁ φ ψ ^ n ≠ 0 := by
  have h1 : 1 < |trackZ₁ φ ψ| := one_lt_abs_trackZ₁ hφ hψ
  have hpow : 1 < |trackZ₁ φ ψ ^ n| := by
    rw [abs_pow]
    exact one_lt_pow₀ h1 (by omega)
  have hαabs : |α| = 1 := by rcases hα with rfl | rfl <;> norm_num
  intro heq
  have hprod : |α * trackZ₁ φ ψ ^ n| = 1 := by
    have : α * trackZ₁ φ ψ ^ n = 1 := by linarith
    rw [this, abs_one]
  rw [abs_mul, hαabs, one_mul] at hprod
  linarith

/-- Nonvanishing of `1 - α * trackZ₂ φ ψ ^ n` for `α ∈ {1, -1}`, `φ ≠ 0`, `ψ ≠ 0`, `1 ≤ n`. -/
theorem one_sub_mul_trackZ₂_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    1 - α * trackZ₂ φ ψ ^ n ≠ 0 := by
  have h2 : |trackZ₂ φ ψ| < 1 := abs_trackZ₂_lt_one hφ hψ
  have hpow : |trackZ₂ φ ψ ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h2 (by omega)
  have hαabs : |α| = 1 := by rcases hα with rfl | rfl <;> norm_num
  intro heq
  have hprod : |α * trackZ₂ φ ψ ^ n| = 1 := by
    have : α * trackZ₂ φ ψ ^ n = 1 := by linarith
    rw [this, abs_one]
  rw [abs_mul, hαabs, one_mul] at hprod
  linarith

/-- When `0 < φ < 1` (for any `ψ : ℝ`), `0 < trackZ₂ φ ψ < 1 < trackZ₁ φ ψ`. -/
theorem trackZ_bounds_of_mem_Ioo {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    0 < trackZ₂ φ ψ ∧ trackZ₂ φ ψ < 1 ∧ 1 < trackZ₁ φ ψ := by
  have hdisc : 0 < (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := trackDisc_pos_of_mem_Ioo hφ0 hφ1 ψ
  have hsqrt_pos : 0 < Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) := Real.sqrt_pos.mpr hdisc
  have hA : 0 < 1 + φ ^ 2 + ψ ^ 2 := by positivity
  have hsqrt_lt : Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) < 1 + φ ^ 2 + ψ ^ 2 := by
    rw [Real.sqrt_lt' hA]
    nlinarith [sq_pos_of_pos hφ0]
  have hz2_pos : 0 < trackZ₂ φ ψ := by
    rw [trackZ₂_def]
    exact div_pos (by linarith) (by linarith)
  have hz2_lt_z1 : trackZ₂ φ ψ < trackZ₁ φ ψ := by
    have hsub := trackZ₁_sub_trackZ₂ hφ0.ne' ψ
    have hpos : 0 < Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) / φ :=
      div_pos hsqrt_pos hφ0
    linarith
  have hmul : trackZ₁ φ ψ * trackZ₂ φ ψ = 1 := trackZ₁_mul_trackZ₂ hφ0.ne' ψ
  have hz2_lt_one : trackZ₂ φ ψ < 1 := by
    by_contra hge
    push Not at hge
    have hz1_gt_one : 1 < trackZ₁ φ ψ := lt_of_le_of_lt hge hz2_lt_z1
    nlinarith
  have hz1_gt_one : 1 < trackZ₁ φ ψ := by nlinarith
  exact ⟨hz2_pos, hz2_lt_one, hz1_gt_one⟩

/-- When `0 < φ < 1` (for any `ψ : ℝ`), `trackZ₂ φ ψ ≤ φ`. -/
theorem trackZ₂_le_of_mem_Ioo {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    trackZ₂ φ ψ ≤ φ := by
  rw [trackZ₂_def, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * φ)]
  have hleft : 0 ≤ 1 - φ ^ 2 + ψ ^ 2 := by nlinarith [sq_nonneg ψ]
  have hsq : (1 - φ ^ 2 + ψ ^ 2) ^ 2 ≤ (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := by
    nlinarith [sq_nonneg φ, sq_nonneg ψ]
  have hle : 1 - φ ^ 2 + ψ ^ 2 ≤ Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) := by
    calc
      1 - φ ^ 2 + ψ ^ 2 = Real.sqrt ((1 - φ ^ 2 + ψ ^ 2) ^ 2) := (Real.sqrt_sq hleft).symm
      _ ≤ Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) := Real.sqrt_le_sqrt hsq
  linarith

/-! ### Section 2: Analytic perturbation eigenvalues `ω₁, ω₂` -/

/-- First analytic eigenvalue `ω₁` (`+ ψ i` branch) of the scalar perturbation matrix `P(α)⁻¹ R`. -/
noncomputable def trackOmegaPlus (n : ℕ) (α φ ψ : ℝ) : ℂ :=
  (1 / ((trackZ₂ φ ψ : ℂ) - (trackZ₁ φ ψ : ℂ))) *
    (((trackZ₁ φ ψ : ℂ) - (φ : ℂ) + (ψ : ℂ) * Complex.I) /
        (1 - (α : ℂ) * (trackZ₁ φ ψ : ℂ) ^ n) -
      ((trackZ₂ φ ψ : ℂ) - (φ : ℂ) + (ψ : ℂ) * Complex.I) /
        (1 - (α : ℂ) * (trackZ₂ φ ψ : ℂ) ^ n))

/-- Definitional unfolding lemma for `trackOmegaPlus`. -/
theorem trackOmegaPlus_def (n : ℕ) (α φ ψ : ℝ) :
    trackOmegaPlus n α φ ψ =
      (1 / ((trackZ₂ φ ψ : ℂ) - (trackZ₁ φ ψ : ℂ))) *
        (((trackZ₁ φ ψ : ℂ) - (φ : ℂ) + (ψ : ℂ) * Complex.I) /
            (1 - (α : ℂ) * (trackZ₁ φ ψ : ℂ) ^ n) -
          ((trackZ₂ φ ψ : ℂ) - (φ : ℂ) + (ψ : ℂ) * Complex.I) /
            (1 - (α : ℂ) * (trackZ₂ φ ψ : ℂ) ^ n)) := by rfl

/-- Second analytic eigenvalue `ω₂` (`- ψ i` branch) of the scalar perturbation matrix
`P(α)⁻¹ R`. -/
noncomputable def trackOmegaMinus (n : ℕ) (α φ ψ : ℝ) : ℂ :=
  (1 / ((trackZ₂ φ ψ : ℂ) - (trackZ₁ φ ψ : ℂ))) *
    (((trackZ₁ φ ψ : ℂ) - (φ : ℂ) - (ψ : ℂ) * Complex.I) /
        (1 - (α : ℂ) * (trackZ₁ φ ψ : ℂ) ^ n) -
      ((trackZ₂ φ ψ : ℂ) - (φ : ℂ) - (ψ : ℂ) * Complex.I) /
        (1 - (α : ℂ) * (trackZ₂ φ ψ : ℂ) ^ n))

/-- Definitional unfolding lemma for `trackOmegaMinus`. -/
theorem trackOmegaMinus_def (n : ℕ) (α φ ψ : ℝ) :
    trackOmegaMinus n α φ ψ =
      (1 / ((trackZ₂ φ ψ : ℂ) - (trackZ₁ φ ψ : ℂ))) *
        (((trackZ₁ φ ψ : ℂ) - (φ : ℂ) - (ψ : ℂ) * Complex.I) /
            (1 - (α : ℂ) * (trackZ₁ φ ψ : ℂ) ^ n) -
          ((trackZ₂ φ ψ : ℂ) - (φ : ℂ) - (ψ : ℂ) * Complex.I) /
            (1 - (α : ℂ) * (trackZ₂ φ ψ : ℂ) ^ n)) := by rfl

private lemma re_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

private lemma im_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.I_re]
  ring

private lemma trackOmegaPlus_eq_ofReal_add_mul_I (n : ℕ) (α φ ψ : ℝ) :
    trackOmegaPlus n α φ ψ =
      (((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
          ((trackZ₁ φ ψ - φ) / (1 - α * trackZ₁ φ ψ ^ n) -
            (trackZ₂ φ ψ - φ) / (1 - α * trackZ₂ φ ψ ^ n)) : ℝ) : ℂ) +
      (((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
          (ψ / (1 - α * trackZ₁ φ ψ ^ n) -
            ψ / (1 - α * trackZ₂ φ ψ ^ n)) : ℝ) : ℂ) * Complex.I := by
  rw [trackOmegaPlus_def]
  set a₁ : ℝ := 1 - α * trackZ₁ φ ψ ^ n
  set a₂ : ℝ := 1 - α * trackZ₂ φ ψ ^ n
  set a₀ : ℝ := trackZ₂ φ ψ - trackZ₁ φ ψ
  have ha₁ : (1 : ℂ) - (α : ℂ) * (trackZ₁ φ ψ : ℂ) ^ n = (a₁ : ℂ) := by push_cast [a₁]; ring
  have ha₂ : (1 : ℂ) - (α : ℂ) * (trackZ₂ φ ψ : ℂ) ^ n = (a₂ : ℂ) := by push_cast [a₂]; ring
  have ha₀ : (trackZ₂ φ ψ : ℂ) - (trackZ₁ φ ψ : ℂ) = (a₀ : ℂ) := by push_cast [a₀]; ring
  rw [ha₁, ha₂, ha₀]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  set b₁ : ℝ := a₁⁻¹
  set b₂ : ℝ := a₂⁻¹
  set b₀ : ℝ := a₀⁻¹
  push_cast
  ring

private lemma trackOmegaMinus_eq_ofReal_add_mul_I (n : ℕ) (α φ ψ : ℝ) :
    trackOmegaMinus n α φ ψ =
      (((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
          ((trackZ₁ φ ψ - φ) / (1 - α * trackZ₁ φ ψ ^ n) -
            (trackZ₂ φ ψ - φ) / (1 - α * trackZ₂ φ ψ ^ n)) : ℝ) : ℂ) +
      (((-((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
          (ψ / (1 - α * trackZ₁ φ ψ ^ n) -
            ψ / (1 - α * trackZ₂ φ ψ ^ n)))) : ℝ) : ℂ) * Complex.I := by
  rw [trackOmegaMinus_def]
  set a₁ : ℝ := 1 - α * trackZ₁ φ ψ ^ n
  set a₂ : ℝ := 1 - α * trackZ₂ φ ψ ^ n
  set a₀ : ℝ := trackZ₂ φ ψ - trackZ₁ φ ψ
  have ha₁ : (1 : ℂ) - (α : ℂ) * (trackZ₁ φ ψ : ℂ) ^ n = (a₁ : ℂ) := by push_cast [a₁]; ring
  have ha₂ : (1 : ℂ) - (α : ℂ) * (trackZ₂ φ ψ : ℂ) ^ n = (a₂ : ℂ) := by push_cast [a₂]; ring
  have ha₀ : (trackZ₂ φ ψ : ℂ) - (trackZ₁ φ ψ : ℂ) = (a₀ : ℂ) := by push_cast [a₀]; ring
  rw [ha₁, ha₂, ha₀]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  set b₁ : ℝ := a₁⁻¹
  set b₂ : ℝ := a₂⁻¹
  set b₀ : ℝ := a₀⁻¹
  push_cast
  ring

/-- Real part formula for `trackOmegaPlus`. -/
theorem re_trackOmegaPlus (n : ℕ) (α φ ψ : ℝ) :
    (trackOmegaPlus n α φ ψ).re =
      (1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
        ((trackZ₁ φ ψ - φ) / (1 - α * trackZ₁ φ ψ ^ n) -
          (trackZ₂ φ ψ - φ) / (1 - α * trackZ₂ φ ψ ^ n)) := by
  rw [trackOmegaPlus_eq_ofReal_add_mul_I, re_ofReal_add_ofReal_mul_I]

/-- Imaginary part formula for `trackOmegaPlus`. -/
theorem im_trackOmegaPlus (n : ℕ) (α φ ψ : ℝ) :
    (trackOmegaPlus n α φ ψ).im =
      (1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
        (ψ / (1 - α * trackZ₁ φ ψ ^ n) - ψ / (1 - α * trackZ₂ φ ψ ^ n)) := by
  rw [trackOmegaPlus_eq_ofReal_add_mul_I, im_ofReal_add_ofReal_mul_I]

/-- Real part formula for `trackOmegaMinus`. -/
theorem re_trackOmegaMinus (n : ℕ) (α φ ψ : ℝ) :
    (trackOmegaMinus n α φ ψ).re =
      (1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
        ((trackZ₁ φ ψ - φ) / (1 - α * trackZ₁ φ ψ ^ n) -
          (trackZ₂ φ ψ - φ) / (1 - α * trackZ₂ φ ψ ^ n)) := by
  rw [trackOmegaMinus_eq_ofReal_add_mul_I, re_ofReal_add_ofReal_mul_I]

/-- Imaginary part formula for `trackOmegaMinus`. -/
theorem im_trackOmegaMinus (n : ℕ) (α φ ψ : ℝ) :
    (trackOmegaMinus n α φ ψ).im =
      -((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
        (ψ / (1 - α * trackZ₁ φ ψ ^ n) - ψ / (1 - α * trackZ₂ φ ψ ^ n))) := by
  rw [trackOmegaMinus_eq_ofReal_add_mul_I, im_ofReal_add_ofReal_mul_I]

/-- `trackOmegaPlus` and `trackOmegaMinus` share the same real part. -/
theorem re_trackOmegaPlus_eq_re_trackOmegaMinus (n : ℕ) (α φ ψ : ℝ) :
    (trackOmegaPlus n α φ ψ).re = (trackOmegaMinus n α φ ψ).re := by
  rw [re_trackOmegaPlus, re_trackOmegaMinus]

/-- `trackOmegaPlus` and `trackOmegaMinus` have opposite imaginary parts. -/
theorem im_trackOmegaPlus_eq_neg_im_trackOmegaMinus (n : ℕ) (α φ ψ : ℝ) :
    (trackOmegaPlus n α φ ψ).im = -(trackOmegaMinus n α φ ψ).im := by
  rw [im_trackOmegaPlus, im_trackOmegaMinus, neg_neg]

/-- `trackOmegaMinus` is the complex conjugate of `trackOmegaPlus`. -/
theorem star_trackOmegaPlus (n : ℕ) (α φ ψ : ℝ) :
    star (trackOmegaPlus n α φ ψ) = trackOmegaMinus n α φ ψ := by
  apply Complex.ext
  · simp [re_trackOmegaPlus_eq_re_trackOmegaMinus]
  · simp [im_trackOmegaPlus_eq_neg_im_trackOmegaMinus]

/-! ### Section 3: Continuous derivative formulas and half-disk bounds for `α = -1` -/

/-- Continuous real-exponent interpolant of `(trackOmegaPlus n (-1) φ ψ).re` as a function of
`x : ℝ`. -/
noncomputable def trackOmegaReReal (φ ψ x : ℝ) : ℝ :=
  (1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
    ((trackZ₁ φ ψ - φ) / (1 + trackZ₁ φ ψ ^ x) -
      (trackZ₂ φ ψ - φ) / (1 + trackZ₂ φ ψ ^ x))

/-- Unfolding identity for `trackOmegaReReal`. -/
theorem trackOmegaReReal_def (φ ψ x : ℝ) :
    trackOmegaReReal φ ψ x =
      (1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
        ((trackZ₁ φ ψ - φ) / (1 + trackZ₁ φ ψ ^ x) -
          (trackZ₂ φ ψ - φ) / (1 + trackZ₂ φ ψ ^ x)) := by rfl

/-- At natural exponents `x = (n : ℝ)`, `trackOmegaReReal` agrees with
`(trackOmegaPlus n (-1) φ ψ).re`. -/
@[simp, grind =]
theorem trackOmegaReReal_natCast (n : ℕ) (φ ψ : ℝ) :
    trackOmegaReReal φ ψ (n : ℝ) = (trackOmegaPlus n (-1) φ ψ).re := by
  rw [trackOmegaReReal_def, re_trackOmegaPlus, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- Continuous real-exponent interpolant of `(trackOmegaPlus n (-1) φ ψ).im` as a function of
`x : ℝ`. -/
noncomputable def trackOmegaImReal (φ ψ x : ℝ) : ℝ :=
  (1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
    (ψ / (1 + trackZ₁ φ ψ ^ x) - ψ / (1 + trackZ₂ φ ψ ^ x))

/-- Unfolding identity for `trackOmegaImReal`. -/
theorem trackOmegaImReal_def (φ ψ x : ℝ) :
    trackOmegaImReal φ ψ x =
      (1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
        (ψ / (1 + trackZ₁ φ ψ ^ x) - ψ / (1 + trackZ₂ φ ψ ^ x)) := by rfl

/-- At natural exponents `x = (n : ℝ)`, `trackOmegaImReal` agrees with
`(trackOmegaPlus n (-1) φ ψ).im`. -/
@[simp, grind =]
theorem trackOmegaImReal_natCast (n : ℕ) (φ ψ : ℝ) :
    trackOmegaImReal φ ψ (n : ℝ) = (trackOmegaPlus n (-1) φ ψ).im := by
  rw [trackOmegaImReal_def, im_trackOmegaPlus, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- Exact derivative of `x ↦ trackOmegaReReal φ ψ x`, given by
`(1 / (z₁ - 1 / z₁)) * (z₁ ^ (x - 1) * (-2 φ z₁ + z₁ ^ 2 + 1) * log z₁ / (z₁ ^ x + 1) ^ 2)`. -/
theorem hasDerivAt_trackOmegaReReal {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ x : ℝ) :
    let z₁ := trackZ₁ φ ψ
    HasDerivAt (trackOmegaReReal φ ψ)
      ((1 / (z₁ - 1 / z₁)) *
        (z₁ ^ (x - 1) * (-2 * φ * z₁ + z₁ ^ 2 + 1) * Real.log z₁ / (z₁ ^ x + 1) ^ 2)) x := by
  intro z₁
  obtain ⟨hz2_pos, _, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₂ := trackZ₂ φ ψ
  have hz1_pos : 0 < z₁ := by linarith
  have hmul : z₁ * z₂ = 1 := trackZ₁_mul_trackZ₂ hφ0.ne' ψ
  have hz2_eq : z₂ = 1 / z₁ := eq_one_div_of_mul_eq_one_right hmul
  have hzdiff : z₁ - z₂ ≠ 0 := by linarith
  have hzdiff' : z₂ - z₁ ≠ 0 := by linarith
  have hrew : trackOmegaReReal φ ψ = fun t : ℝ ↦
      -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (z₁ ^ t + 1)) / (z₁ - z₂) := by
    ext t
    rw [trackOmegaReReal_def]
    change (1 / (z₂ - z₁)) * ((z₁ - φ) / (1 + z₁ ^ t) - (z₂ - φ) / (1 + z₂ ^ t)) =
      -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (z₁ ^ t + 1)) / (z₁ - z₂)
    have hz1t_pos : 0 < z₁ ^ t := Real.rpow_pos_of_pos hz1_pos t
    have hd1 : z₁ ^ t + 1 ≠ 0 := by linarith
    have hz2t : z₂ ^ t = (z₁ ^ t)⁻¹ := by
      rw [hz2_eq, one_div, Real.inv_rpow hz1_pos.le]
    have hsub2 : (z₂ - φ) / (1 + z₂ ^ t) = (z₂ - φ) * z₁ ^ t / (z₁ ^ t + 1) := by
      rw [hz2t]; field_simp [hz1t_pos.ne', hd1, show 1 + z₁ ^ t ≠ 0 by linarith]
    rw [hsub2, show 1 + z₁ ^ t = z₁ ^ t + 1 by ring]
    field_simp [hzdiff, hzdiff', hd1]
    ring
  rw [hrew]
  have hd_pow : HasDerivAt (fun t : ℝ ↦ z₁ ^ t) (z₁ ^ x * Real.log z₁) x :=
    ((hasDerivAt_id x).const_rpow hz1_pos).congr_deriv (by dsimp only [id]; ring)
  have hd1_pos : 0 < z₁ ^ x + 1 := by linarith [Real.rpow_pos_of_pos hz1_pos x]
  have hd_div : HasDerivAt (fun t : ℝ ↦ (z₁ + z₂ - 2 * φ) / (z₁ ^ t + 1))
      ((0 * (z₁ ^ x + 1) - (z₁ + z₂ - 2 * φ) * (z₁ ^ x * Real.log z₁)) / (z₁ ^ x + 1) ^ 2) x :=
    (hasDerivAt_const x (z₁ + z₂ - 2 * φ)).div (hd_pow.add_const 1) hd1_pos.ne'
  have hd_main : HasDerivAt
      (fun t : ℝ ↦ -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (z₁ ^ t + 1)) / (z₁ - z₂))
      (-(0 + (0 * (z₁ ^ x + 1) - (z₁ + z₂ - 2 * φ) * (z₁ ^ x * Real.log z₁)) /
          (z₁ ^ x + 1) ^ 2) / (z₁ - z₂)) x :=
    (((hasDerivAt_const x (φ - z₂)).add hd_div).neg).div_const (z₁ - z₂)
  refine hd_main.congr_deriv ?_
  have hz1_rpow_sub : z₁ ^ (x - 1) * z₁ = z₁ ^ x := by
    rw [Real.rpow_sub hz1_pos, Real.rpow_one, div_mul_cancel₀ _ hz1_pos.ne']
  have hpoly : (z₁ + z₂ - 2 * φ) * z₁ ^ x = z₁ ^ (x - 1) * (-2 * φ * z₁ + z₁ ^ 2 + 1) := by
    rw [← hz1_rpow_sub]
    linear_combination z₁ ^ (x - 1) * hmul
  rw [← hz2_eq]
  field_simp [hzdiff, hd1_pos.ne']
  linear_combination Real.log z₁ * hpoly

/-- Positivity of the derivative of `trackOmegaReReal φ ψ` for `0 < φ < 1`. -/
theorem deriv_trackOmegaReReal_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ x : ℝ) :
    0 < deriv (trackOmegaReReal φ ψ) x := by
  rw [(hasDerivAt_trackOmegaReReal hφ0 hφ1 ψ x).deriv]
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  have hz1_pos : 0 < z₁ := by linarith
  have h1_div : 1 / z₁ < 1 := by rw [div_lt_one hz1_pos]; exact hz1_gt_1
  have hfac1 : 0 < 1 / (z₁ - 1 / z₁) := div_pos one_pos (by linarith)
  have hquad : 0 < -2 * φ * z₁ + z₁ ^ 2 + 1 := by
    have : -2 * φ * z₁ + z₁ ^ 2 + 1 = (z₁ - φ) ^ 2 + (1 - φ ^ 2) := by ring
    rw [this]
    nlinarith [sq_nonneg (z₁ - φ)]
  have hlog : 0 < Real.log z₁ := Real.log_pos hz1_gt_1
  have hrpow : 0 < z₁ ^ (x - 1) := Real.rpow_pos_of_pos hz1_pos (x - 1)
  have hden : 0 < (z₁ ^ x + 1) ^ 2 := by positivity
  exact mul_pos hfac1 (div_pos (mul_pos (mul_pos hrpow hquad) hlog) hden)

/-- Exact derivative of `x ↦ trackOmegaImReal φ ψ x`, given by
`(ψ / (z₁ - 1 / z₁)) * (2 * z₁ ^ x * log z₁ / (z₁ ^ x + 1) ^ 2)`. -/
theorem hasDerivAt_trackOmegaImReal {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ x : ℝ) :
    let z₁ := trackZ₁ φ ψ
    HasDerivAt (trackOmegaImReal φ ψ)
      ((ψ / (z₁ - 1 / z₁)) * (2 * z₁ ^ x * Real.log z₁ / (z₁ ^ x + 1) ^ 2)) x := by
  intro z₁
  obtain ⟨_, _, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₂ := trackZ₂ φ ψ
  have hz1_pos : 0 < z₁ := by linarith
  have hmul : z₁ * z₂ = 1 := trackZ₁_mul_trackZ₂ hφ0.ne' ψ
  have hz2_eq : z₂ = 1 / z₁ := eq_one_div_of_mul_eq_one_right hmul
  have hzdiff : z₁ - z₂ ≠ 0 := by
    obtain ⟨_, hz2_lt_1, _⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ; linarith
  have hzdiff' : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hzdiff))
  have hrew : trackOmegaImReal φ ψ = fun t : ℝ ↦
      (ψ / (z₁ - z₂)) * (1 - 2 / (z₁ ^ t + 1)) := by
    ext t
    rw [trackOmegaImReal_def]
    change (1 / (z₂ - z₁)) * (ψ / (1 + z₁ ^ t) - ψ / (1 + z₂ ^ t)) =
      (ψ / (z₁ - z₂)) * (1 - 2 / (z₁ ^ t + 1))
    have hz1t_pos : 0 < z₁ ^ t := Real.rpow_pos_of_pos hz1_pos t
    have hd1 : z₁ ^ t + 1 ≠ 0 := by linarith
    have hz2t : z₂ ^ t = (z₁ ^ t)⁻¹ := by
      rw [hz2_eq, one_div, Real.inv_rpow hz1_pos.le]
    have hsub : ψ / (1 + z₂ ^ t) = ψ * z₁ ^ t / (z₁ ^ t + 1) := by
      rw [hz2t]; field_simp [hz1t_pos.ne', hd1]
    rw [hsub, show 1 + z₁ ^ t = z₁ ^ t + 1 by ring]
    field_simp [hzdiff, hzdiff', hd1]
    ring
  rw [hrew]
  have hd_pow : HasDerivAt (fun t : ℝ ↦ z₁ ^ t) (z₁ ^ x * Real.log z₁) x :=
    ((hasDerivAt_id x).const_rpow hz1_pos).congr_deriv (by dsimp only [id]; ring)
  have hd1_pos : 0 < z₁ ^ x + 1 := by linarith [Real.rpow_pos_of_pos hz1_pos x]
  have hd_div : HasDerivAt (fun t : ℝ ↦ 1 - 2 / (z₁ ^ t + 1))
      (0 - (0 * (z₁ ^ x + 1) - 2 * (z₁ ^ x * Real.log z₁)) / (z₁ ^ x + 1) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).sub
      ((hasDerivAt_const x (2 : ℝ)).div (hd_pow.add_const 1) hd1_pos.ne')
  refine (hd_div.const_mul (ψ / (z₁ - z₂))).congr_deriv ?_
  rw [← hz2_eq]
  field_simp [hzdiff, hd1_pos.ne']
  ring

/-- Positivity of the derivative of `trackOmegaImReal φ ψ` when `0 < φ < 1` and `0 < ψ`. -/
theorem deriv_trackOmegaImReal_pos {φ ψ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hψ : 0 < ψ) (x : ℝ) :
    0 < deriv (trackOmegaImReal φ ψ) x := by
  rw [(hasDerivAt_trackOmegaImReal hφ0 hφ1 ψ x).deriv]
  obtain ⟨_, _, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  have hz1_pos : 0 < z₁ := by linarith
  have h1_div : 1 / z₁ < 1 := by rw [div_lt_one hz1_pos]; exact hz1_gt_1
  have hfac1 : 0 < ψ / (z₁ - 1 / z₁) := div_pos hψ (by linarith)
  have hlog : 0 < Real.log z₁ := Real.log_pos hz1_gt_1
  have hrpow : 0 < z₁ ^ x := Real.rpow_pos_of_pos hz1_pos x
  have hden : 0 < (z₁ ^ x + 1) ^ 2 := by positivity
  exact mul_pos hfac1 (div_pos (mul_pos (by positivity) hlog) hden)

/-- Counterexample witnessing that positivity and strict monotonicity of
`(trackOmegaPlus n (-1) φ ψ).im` require `0 < ψ`: at `n = 1`, `φ = 1 / 2`, `ψ = -1`,
`0 < φ < 1` holds, yet `(trackOmegaPlus 1 (-1) φ ψ).im < 0` and
`(trackOmegaPlus 2 (-1) φ ψ).im < (trackOmegaPlus 1 (-1) φ ψ).im`. -/
theorem im_trackOmegaPlus_nonpos_counterexample :
    let φ : ℝ := 1 / 2
    let ψ : ℝ := -1
    0 < φ ∧ φ < 1 ∧ (trackOmegaPlus 1 (-1) φ ψ).im < 0 ∧
      (trackOmegaPlus 2 (-1) φ ψ).im < (trackOmegaPlus 1 (-1) φ ψ).im := by
  dsimp only
  have hφ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hφ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 (-1)
  set z₁ := trackZ₁ (1 / 2) (-1)
  set z₂ := trackZ₂ (1 / 2) (-1)
  have h1 : (trackOmegaPlus 1 (-1) (1 / 2) (-1)).im =
      -((1 / (1 + z₂) - 1 / (1 + z₁)) / (z₁ - z₂)) := by
    rw [im_trackOmegaPlus]
    change (1 / (z₂ - z₁)) * ((-1) / (1 - (-1) * z₁ ^ 1) - (-1) / (1 - (-1) * z₂ ^ 1)) =
      -((1 / (1 + z₂) - 1 / (1 + z₁)) / (z₁ - z₂))
    rw [pow_one, pow_one, show 1 - (-1 : ℝ) * z₁ = 1 + z₁ by ring,
      show 1 - (-1 : ℝ) * z₂ = 1 + z₂ by ring]
    have hd1 : 1 + z₁ ≠ 0 := by linarith
    have hd2 : 1 + z₂ ≠ 0 := by linarith
    have hz : z₁ - z₂ ≠ 0 := by linarith
    have hz' : z₂ - z₁ ≠ 0 := by linarith
    field_simp [hd1, hd2, hz, hz']
    ring
  have h2 : (trackOmegaPlus 2 (-1) (1 / 2) (-1)).im =
      -((1 / (1 + z₂ ^ 2) - 1 / (1 + z₁ ^ 2)) / (z₁ - z₂)) := by
    rw [im_trackOmegaPlus]
    change (1 / (z₂ - z₁)) * ((-1) / (1 - (-1) * z₁ ^ 2) - (-1) / (1 - (-1) * z₂ ^ 2)) =
      -((1 / (1 + z₂ ^ 2) - 1 / (1 + z₁ ^ 2)) / (z₁ - z₂))
    have hd1 : 0 < 1 + z₁ ^ 2 := by positivity
    have hd2 : 0 < 1 + z₂ ^ 2 := by positivity
    have hz : z₁ - z₂ ≠ 0 := by linarith
    have hz' : z₂ - z₁ ≠ 0 := by linarith
    rw [show 1 - (-1 : ℝ) * z₁ ^ 2 = 1 + z₁ ^ 2 by ring,
      show 1 - (-1 : ℝ) * z₂ ^ 2 = 1 + z₂ ^ 2 by ring]
    field_simp [hd1.ne', hd2.ne', hz, hz']
    ring
  have hf1 : 1 / (1 + z₁) < 1 / (1 + z₂) :=
    div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
  have hz1_sq : z₁ < z₁ ^ 2 := by nlinarith
  have hz2_sq : z₂ ^ 2 < z₂ := by nlinarith
  have hf2a : 1 / (1 + z₂) < 1 / (1 + z₂ ^ 2) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hf2b : 1 / (1 + z₁ ^ 2) < 1 / (1 + z₁) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  refine ⟨hφ0, hφ1, ?_, ?_⟩
  · rw [h1, Left.neg_neg_iff]
    exact div_pos (by linarith) (by linarith)
  · rw [h1, h2, neg_lt_neg_iff]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- For any `n : ℕ` and `0 < φ < 1`, the real part of `trackOmegaPlus n (-1) φ ψ` is strictly
negative. -/
theorem re_trackOmegaPlus_lt_zero (n : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    (trackOmegaPlus n (-1) φ ψ).re < 0 := by
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  have hz2_le_φ : trackZ₂ φ ψ ≤ φ := trackZ₂_le_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hd1 : 0 < 1 + z₁ ^ n := by positivity
  have hd2 : 0 < 1 + z₂ ^ n := by positivity
  have ht1 : 0 < (z₁ - φ) / (1 + z₁ ^ n) := div_pos (by linarith) hd1
  have ht2 : 0 ≤ (φ - z₂) / (1 + z₂ ^ n) := div_nonneg (by linarith) hd2.le
  rw [re_trackOmegaPlus]
  have hrew : (1 / (z₂ - z₁)) * ((z₁ - φ) / (1 - (-1) * z₁ ^ n) - (z₂ - φ) / (1 - (-1) * z₂ ^ n)) =
      -((z₁ - φ) / (1 + z₁ ^ n) + (φ - z₂) / (1 + z₂ ^ n)) / (z₁ - z₂) := by
    have hz : z₁ - z₂ ≠ 0 := by linarith
    have hz' : z₂ - z₁ ≠ 0 := by linarith
    rw [show 1 - (-1 : ℝ) * z₁ ^ n = 1 + z₁ ^ n by ring,
      show 1 - (-1 : ℝ) * z₂ ^ n = 1 + z₂ ^ n by ring]
    field_simp [hz, hz', hd1.ne', hd2.ne']
    ring
  rw [hrew, div_lt_iff₀ (by linarith : 0 < z₁ - z₂), zero_mul]
  linarith

/-- Corollary of `re_trackOmegaPlus_lt_zero` for `trackOmegaMinus`. -/
theorem re_trackOmegaMinus_lt_zero (n : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    (trackOmegaMinus n (-1) φ ψ).re < 0 := by
  rw [← re_trackOmegaPlus_eq_re_trackOmegaMinus]
  exact re_trackOmegaPlus_lt_zero n hφ0 hφ1 ψ

/-- For `0 < φ < 1`, `(trackOmegaPlus n (-1) φ ψ).re` is strictly increasing for `m < n`. -/
theorem re_trackOmegaPlus_strictMono {m n : ℕ} (hmn : m < n)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    (trackOmegaPlus m (-1) φ ψ).re < (trackOmegaPlus n (-1) φ ψ).re := by
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hmul : z₁ * z₂ = 1 := trackZ₁_mul_trackZ₂ hφ0.ne' ψ
  have hz1_pos : 0 < z₁ := by linarith
  have hz1_pow_lt : z₁ ^ m < z₁ ^ n := pow_lt_pow_right₀ hz1_gt_1 hmn
  have hform (k : ℕ) :
      (trackOmegaPlus k (-1) φ ψ).re =
        -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ k)) / (z₁ - z₂) := by
    rw [re_trackOmegaPlus]
    change (1 / (z₂ - z₁)) * ((z₁ - φ) / (1 - (-1) * z₁ ^ k) - (z₂ - φ) / (1 - (-1) * z₂ ^ k)) =
      -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ k)) / (z₁ - z₂)
    have hz2_pow : z₂ ^ k = (z₁ ^ k)⁻¹ := by
      have : z₁ ^ k * z₂ ^ k = 1 := by rw [← mul_pow, hmul, one_pow]
      exact eq_inv_of_mul_eq_one_right this
    have hd1 : 0 < 1 + z₁ ^ k := by positivity
    have hz1k : z₁ ^ k ≠ 0 := pow_ne_zero k hz1_pos.ne'
    have hzdiff : z₁ - z₂ ≠ 0 := by linarith
    have hzdiff' : z₂ - z₁ ≠ 0 := by linarith
    rw [show 1 - (-1 : ℝ) * z₁ ^ k = 1 + z₁ ^ k by ring,
      show 1 - (-1 : ℝ) * z₂ ^ k = 1 + z₂ ^ k by ring]
    have hsub2 : (z₂ - φ) / (1 + z₂ ^ k) = (z₂ - φ) * z₁ ^ k / (1 + z₁ ^ k) := by
      rw [hz2_pow]; field_simp [hz1k, hd1.ne']; ring
    rw [hsub2]
    field_simp [hzdiff, hzdiff', hd1.ne']
    ring
  rw [hform m, hform n]
  have hnum_pos : 0 < z₁ + z₂ - 2 * φ := by
    rw [trackZ₁_add_trackZ₂ hφ0.ne' ψ]
    have : (1 + φ ^ 2 + ψ ^ 2) / φ - 2 * φ = (1 - φ ^ 2 + ψ ^ 2) / φ := by
      field_simp [hφ0.ne']; ring
    rw [this]
    exact div_pos (by nlinarith [sq_nonneg ψ]) hφ0
  have hdiv_lt : (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ n) < (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ m) :=
    div_lt_div_of_pos_left hnum_pos (by positivity) (by linarith)
  exact div_lt_div_of_pos_right (by linarith) (by linarith : 0 < z₁ - z₂)

/-- For `1 ≤ n`, `0 < φ < 1`, and `0 < ψ`, the imaginary part `(trackOmegaPlus n (-1) φ ψ).im` is
strictly positive. -/
theorem im_trackOmegaPlus_pos {n : ℕ} (hn : 1 ≤ n) {φ ψ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hψ : 0 < ψ) :
    0 < (trackOmegaPlus n (-1) φ ψ).im := by
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hz1_pow : 1 < z₁ ^ n := one_lt_pow₀ hz1_gt_1 (by omega)
  have hz2_pow : z₂ ^ n < 1 := pow_lt_one₀ hz2_pos.le hz2_lt_1 (by omega)
  have hd1 : 0 < 1 + z₁ ^ n := by positivity
  have hd2 : 0 < 1 + z₂ ^ n := by positivity
  have hfrac : ψ / (1 + z₁ ^ n) < ψ / (1 + z₂ ^ n) :=
    div_lt_div_of_pos_left hψ hd2 (by linarith)
  rw [im_trackOmegaPlus]
  have hrew : (1 / (z₂ - z₁)) * (ψ / (1 - (-1) * z₁ ^ n) - ψ / (1 - (-1) * z₂ ^ n)) =
      (ψ / (1 + z₂ ^ n) - ψ / (1 + z₁ ^ n)) / (z₁ - z₂) := by
    have hz : z₁ - z₂ ≠ 0 := by linarith
    have hz' : z₂ - z₁ ≠ 0 := by linarith
    rw [show 1 - (-1 : ℝ) * z₁ ^ n = 1 + z₁ ^ n by ring,
      show 1 - (-1 : ℝ) * z₂ ^ n = 1 + z₂ ^ n by ring]
    field_simp [hz, hz', hd1.ne', hd2.ne']
    ring
  rw [hrew]
  exact div_pos (by linarith) (by linarith)

/-- For `0 < φ < 1` and `0 < ψ`, `(trackOmegaPlus n (-1) φ ψ).im` is strictly increasing for
`m < n`. -/
theorem im_trackOmegaPlus_strictMono {m n : ℕ} (hmn : m < n)
    {φ ψ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hψ : 0 < ψ) :
    (trackOmegaPlus m (-1) φ ψ).im < (trackOmegaPlus n (-1) φ ψ).im := by
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hz1_pow_lt : z₁ ^ m < z₁ ^ n := pow_lt_pow_right₀ hz1_gt_1 hmn
  have hz2_pow_gt : z₂ ^ n < z₂ ^ m := pow_lt_pow_right_of_lt_one₀ hz2_pos hz2_lt_1 hmn
  have hrew (k : ℕ) : (trackOmegaPlus k (-1) φ ψ).im =
      (ψ / (1 + z₂ ^ k) - ψ / (1 + z₁ ^ k)) / (z₁ - z₂) := by
    rw [im_trackOmegaPlus]
    change (1 / (z₂ - z₁)) * (ψ / (1 - (-1) * z₁ ^ k) - ψ / (1 - (-1) * z₂ ^ k)) =
      (ψ / (1 + z₂ ^ k) - ψ / (1 + z₁ ^ k)) / (z₁ - z₂)
    have hd1 : 0 < 1 + z₁ ^ k := by positivity
    have hd2 : 0 < 1 + z₂ ^ k := by positivity
    have hz : z₁ - z₂ ≠ 0 := by linarith
    have hz' : z₂ - z₁ ≠ 0 := by linarith
    rw [show 1 - (-1 : ℝ) * z₁ ^ k = 1 + z₁ ^ k by ring,
      show 1 - (-1 : ℝ) * z₂ ^ k = 1 + z₂ ^ k by ring]
    field_simp [hz, hz', hd1.ne', hd2.ne']
    ring
  rw [hrew m, hrew n]
  have h1 : ψ / (1 + z₂ ^ m) < ψ / (1 + z₂ ^ n) :=
    div_lt_div_of_pos_left hψ (by positivity) (by linarith)
  have h2 : ψ / (1 + z₁ ^ n) < ψ / (1 + z₁ ^ m) :=
    div_lt_div_of_pos_left hψ (by positivity) (by linarith)
  exact div_lt_div_of_pos_right (by linarith) (by linarith : 0 < z₁ - z₂)

/-- For `1 ≤ n` and `0 < φ < 1`, `-(1 / 2) < (trackOmegaPlus n (-1) φ ψ).re`. -/
theorem neg_half_lt_re_trackOmegaPlus {n : ℕ} (hn : 1 ≤ n) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    -(1 / 2 : ℝ) < (trackOmegaPlus n (-1) φ ψ).re := by
  have hge1 : (trackOmegaPlus 1 (-1) φ ψ).re ≤ (trackOmegaPlus n (-1) φ ψ).re := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact le_rfl
    · exact (re_trackOmegaPlus_strictMono hlt hφ0 hφ1 ψ).le
  suffices hbase : -(1 / 2 : ℝ) < (trackOmegaPlus 1 (-1) φ ψ).re from lt_of_lt_of_le hbase hge1
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hmul : z₁ * z₂ = 1 := trackZ₁_mul_trackZ₂ hφ0.ne' ψ
  have hadd : z₁ + z₂ = (1 + φ ^ 2 + ψ ^ 2) / φ := trackZ₁_add_trackZ₂ hφ0.ne' ψ
  have hd1 : 0 < 1 + z₁ := by linarith
  have hd2 : 0 < 1 + z₂ := by linarith
  have hzdiff : z₂ - z₁ ≠ 0 := by linarith
  have hval1 : (trackOmegaPlus 1 (-1) φ ψ).re = -φ * (φ + 1) / ((φ + 1) ^ 2 + ψ ^ 2) := by
    rw [re_trackOmegaPlus, pow_one, pow_one,
      show 1 - (-1 : ℝ) * z₁ = 1 + z₁ by ring,
      show 1 - (-1 : ℝ) * z₂ = 1 + z₂ by ring]
    have hstep1 : (1 / (z₂ - z₁)) * ((z₁ - φ) / (1 + z₁) - (z₂ - φ) / (1 + z₂)) =
        -(1 + φ) / ((1 + z₁) * (1 + z₂)) := by
      field_simp [hzdiff, hd1.ne', hd2.ne']
      ring
    have hprod_den : (1 + z₁) * (1 + z₂) = ((φ + 1) ^ 2 + ψ ^ 2) / φ := by
      calc
        (1 + z₁) * (1 + z₂) = 1 + (z₁ + z₂) + z₁ * z₂ := by ring
        _ = 1 + (1 + φ ^ 2 + ψ ^ 2) / φ + 1 := by rw [hadd, hmul]
        _ = ((φ + 1) ^ 2 + ψ ^ 2) / φ := by field_simp [hφ0.ne']; ring
    rw [hstep1, hprod_den]
    have hden_pos : 0 < (φ + 1) ^ 2 + ψ ^ 2 := by positivity
    field_simp [hφ0.ne', hden_pos.ne']
    ring
  rw [hval1]
  have hden_pos : 0 < (φ + 1) ^ 2 + ψ ^ 2 := by positivity
  rw [show (-(1 / 2 : ℝ)) = (-1) / 2 by ring, div_lt_div_iff₀ two_pos hden_pos]
  nlinarith [sq_nonneg ψ]

/-- Corollary of `neg_half_lt_re_trackOmegaPlus` for `trackOmegaMinus`. -/
theorem neg_half_lt_re_trackOmegaMinus {n : ℕ} (hn : 1 ≤ n) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    -(1 / 2 : ℝ) < (trackOmegaMinus n (-1) φ ψ).re := by
  rw [← re_trackOmegaPlus_eq_re_trackOmegaMinus]
  exact neg_half_lt_re_trackOmegaPlus hn hφ0 hφ1 ψ

/-- Half-disk bound `‖1/2 + trackOmegaPlus n (-1) φ ψ‖ < 1/2` for `1 ≤ n` and `0 < φ < 1`. -/
theorem norm_half_add_trackOmegaPlus_lt_half {n : ℕ} (hn : 1 ≤ n) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    ‖(1 / 2 : ℂ) + trackOmegaPlus n (-1) φ ψ‖ < 1 / 2 := by
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hmul : z₁ * z₂ = 1 := trackZ₁_mul_trackZ₂ hφ0.ne' ψ
  have hadd : z₁ + z₂ = (1 + φ ^ 2 + ψ ^ 2) / φ := trackZ₁_add_trackZ₂ hφ0.ne' ψ
  set d := Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2)
  have hsub : z₁ - z₂ = d / φ := trackZ₁_sub_trackZ₂ hφ0.ne' ψ
  have hzdiff_pos : 0 < z₁ - z₂ := by linarith
  have hre_gt : -(1 / 2 : ℝ) < (trackOmegaPlus n (-1) φ ψ).re :=
    neg_half_lt_re_trackOmegaPlus hn hφ0 hφ1 ψ
  have hre_lt_lim : (trackOmegaPlus n (-1) φ ψ).re < -(φ - z₂) / (z₁ - z₂) := by
    have hz2_pow : z₂ ^ n = (z₁ ^ n)⁻¹ := by
      have : z₁ ^ n * z₂ ^ n = 1 := by rw [← mul_pow, hmul, one_pow]
      exact eq_inv_of_mul_eq_one_right this
    have hd1 : 0 < 1 + z₁ ^ n := by positivity
    have hz1n : z₁ ^ n ≠ 0 := pow_ne_zero n (by linarith)
    have hform : (trackOmegaPlus n (-1) φ ψ).re =
        -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ n)) / (z₁ - z₂) := by
      rw [re_trackOmegaPlus]
      change (1 / (z₂ - z₁)) * ((z₁ - φ) / (1 - (-1) * z₁ ^ n) - (z₂ - φ) / (1 - (-1) * z₂ ^ n)) =
        -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ n)) / (z₁ - z₂)
      rw [show 1 - (-1 : ℝ) * z₁ ^ n = 1 + z₁ ^ n by ring,
        show 1 - (-1 : ℝ) * z₂ ^ n = 1 + z₂ ^ n by ring]
      have hsub2 : (z₂ - φ) / (1 + z₂ ^ n) = (z₂ - φ) * z₁ ^ n / (1 + z₁ ^ n) := by
        rw [hz2_pow]; field_simp [hz1n, hd1.ne']; ring
      rw [hsub2]
      have hzdiff' : z₂ - z₁ ≠ 0 := by linarith
      field_simp [hzdiff_pos.ne', hzdiff', hd1.ne']
      ring
    have hnum_pos : 0 < z₁ + z₂ - 2 * φ := by
      rw [hadd]
      have : (1 + φ ^ 2 + ψ ^ 2) / φ - 2 * φ = (1 - φ ^ 2 + ψ ^ 2) / φ := by
        field_simp [hφ0.ne']; ring
      rw [this]
      exact div_pos (by nlinarith [sq_nonneg ψ]) hφ0
    have hextra_pos : 0 < (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ n) := div_pos hnum_pos hd1
    rw [hform, show -(φ - z₂ + (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ n)) =
        -(φ - z₂) - (z₁ + z₂ - 2 * φ) / (1 + z₁ ^ n) by ring]
    exact div_lt_div_of_pos_right (by linarith) hzdiff_pos
  have him_sq_le : (trackOmegaPlus n (-1) φ ψ).im ^ 2 ≤ (ψ / (z₁ - z₂)) ^ 2 := by
    rw [im_trackOmegaPlus]
    change ((1 / (z₂ - z₁)) * (ψ / (1 - (-1) * z₁ ^ n) - ψ / (1 - (-1) * z₂ ^ n))) ^ 2 ≤
      (ψ / (z₁ - z₂)) ^ 2
    rw [show 1 - (-1 : ℝ) * z₁ ^ n = 1 + z₁ ^ n by ring,
      show 1 - (-1 : ℝ) * z₂ ^ n = 1 + z₂ ^ n by ring]
    have hd1 : 0 < 1 + z₁ ^ n := by positivity
    have hd2 : 0 < 1 + z₂ ^ n := by positivity
    have hcoef_pos : 0 < (1 + z₂ ^ n)⁻¹ - (1 + z₁ ^ n)⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ hd2 (by
        have hz1p : 1 < z₁ ^ n := one_lt_pow₀ hz1_gt_1 (by omega)
        have hz2p : z₂ ^ n < 1 := pow_lt_one₀ hz2_pos.le hz2_lt_1 (by omega)
        linarith))
    have hcoef_lt_one : (1 + z₂ ^ n)⁻¹ - (1 + z₁ ^ n)⁻¹ ≤ 1 := by
      have h1 : (1 + z₂ ^ n)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [pow_nonneg hz2_pos.le n])
      have h2 : 0 ≤ (1 + z₁ ^ n)⁻¹ := by positivity
      linarith
    have hrew : (1 / (z₂ - z₁)) * (ψ / (1 + z₁ ^ n) - ψ / (1 + z₂ ^ n)) =
        (ψ / (z₁ - z₂)) * ((1 + z₂ ^ n)⁻¹ - (1 + z₁ ^ n)⁻¹) := by
      have hzdiff' : z₂ - z₁ ≠ 0 := by linarith
      field_simp [hzdiff_pos.ne', hzdiff', hd1.ne', hd2.ne']
      ring
    rw [hrew, mul_pow]
    have hsq_le : ((1 + z₂ ^ n)⁻¹ - (1 + z₁ ^ n)⁻¹) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (ψ / (z₁ - z₂))]
  have hre_sq_lt : (1 / 2 + (trackOmegaPlus n (-1) φ ψ).re) ^ 2 <
      (1 / 2 - (φ - z₂) / (z₁ - z₂)) ^ 2 := by
    have hpos : 0 < 1 / 2 + (trackOmegaPlus n (-1) φ ψ).re := by linarith
    have hlt : 1 / 2 + (trackOmegaPlus n (-1) φ ψ).re < 1 / 2 - (φ - z₂) / (z₁ - z₂) := by
      linarith [show -(φ - z₂) / (z₁ - z₂) = -((φ - z₂) / (z₁ - z₂)) by ring]
    nlinarith
  have hcircle_id : (1 / 2 - (φ - z₂) / (z₁ - z₂)) ^ 2 + (ψ / (z₁ - z₂)) ^ 2 = 1 / 4 := by
    have h1 : 1 / 2 - (φ - z₂) / (z₁ - z₂) = (z₁ + z₂ - 2 * φ) / (2 * (z₁ - z₂)) := by
      field_simp [hzdiff_pos.ne']; ring
    rw [h1, hadd, hsub]
    have hdisc : 0 < (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := trackDisc_pos_of_mem_Ioo hφ0 hφ1 ψ
    have hd_ne : d ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
    have hsq : d ^ 2 = (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 := Real.sq_sqrt hdisc.le
    have hfrac1 : ((1 + φ ^ 2 + ψ ^ 2) / φ - 2 * φ) / (2 * (d / φ)) =
        (1 - φ ^ 2 + ψ ^ 2) / (2 * d) := by
      field_simp [hφ0.ne', hd_ne]; ring
    have hfrac2 : ψ / (d / φ) = φ * ψ / d := by
      field_simp [hφ0.ne', hd_ne]
    rw [hfrac1, hfrac2]
    field_simp [hd_ne]
    linear_combination -4 * hsq
  have hnorm_sq : ‖(1 / 2 : ℂ) + trackOmegaPlus n (-1) φ ψ‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hreC : ((1 / 2 : ℂ) + trackOmegaPlus n (-1) φ ψ).re =
        1 / 2 + (trackOmegaPlus n (-1) φ ψ).re := by simp
    have himC : ((1 / 2 : ℂ) + trackOmegaPlus n (-1) φ ψ).im =
        (trackOmegaPlus n (-1) φ ψ).im := by simp
    rw [hreC, himC]
    nlinarith [hre_sq_lt, him_sq_le, hcircle_id]
  nlinarith [norm_nonneg ((1 / 2 : ℂ) + trackOmegaPlus n (-1) φ ψ)]

/-- Half-disk bound `‖1/2 + trackOmegaMinus n (-1) φ ψ‖ < 1/2` for `1 ≤ n` and `0 < φ < 1`. -/
theorem norm_half_add_trackOmegaMinus_lt_half {n : ℕ} (hn : 1 ≤ n) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    ‖(1 / 2 : ℂ) + trackOmegaMinus n (-1) φ ψ‖ < 1 / 2 := by
  have hconj : (1 / 2 : ℂ) + trackOmegaMinus n (-1) φ ψ =
      star ((1 / 2 : ℂ) + trackOmegaPlus n (-1) φ ψ) := by
    rw [star_add, star_trackOmegaPlus]
    simp
  rw [hconj, norm_star]
  exact norm_half_add_trackOmegaPlus_lt_half hn hφ0 hφ1 ψ

/-- For `1 ≤ n` and `0 < φ < 1`, `1 + trackOmegaPlus n (-1) φ ψ` lies strictly inside
`openRightHalfDisk` (and hence in `rightHalfDisk`). -/
theorem one_add_trackOmegaPlus_mem_openRightHalfDisk {n : ℕ} (hn : 1 ≤ n) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    1 + trackOmegaPlus n (-1) φ ψ ∈ openRightHalfDisk := by
  rw [mem_openRightHalfDisk]
  refine ⟨?_, ?_⟩
  · have h := neg_half_lt_re_trackOmegaPlus hn hφ0 hφ1 ψ
    simp only [Complex.add_re, Complex.one_re]
    linarith
  · rw [show (1 : ℂ) + trackOmegaPlus n (-1) φ ψ - (1 / 2 : ℂ) =
        (1 / 2 : ℂ) + trackOmegaPlus n (-1) φ ψ by ring]
    exact norm_half_add_trackOmegaPlus_lt_half hn hφ0 hφ1 ψ

/-- For `1 ≤ n` and `0 < φ < 1`, `1 + trackOmegaMinus n (-1) φ ψ` lies strictly inside
`openRightHalfDisk` (and hence in `rightHalfDisk`). -/
theorem one_add_trackOmegaMinus_mem_openRightHalfDisk {n : ℕ} (hn : 1 ≤ n) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    1 + trackOmegaMinus n (-1) φ ψ ∈ openRightHalfDisk := by
  rw [mem_openRightHalfDisk]
  refine ⟨?_, ?_⟩
  · have h := neg_half_lt_re_trackOmegaMinus hn hφ0 hφ1 ψ
    simp only [Complex.add_re, Complex.one_re]
    linarith
  · rw [show (1 : ℂ) + trackOmegaMinus n (-1) φ ψ - (1 / 2 : ℂ) =
        (1 / 2 : ℂ) + trackOmegaMinus n (-1) φ ψ by ring]
    exact norm_half_add_trackOmegaMinus_lt_half hn hφ0 hφ1 ψ

/-- Nonvanishing of `trackOmegaPlus n (-1) φ ψ` for `0 < φ < 1`. -/
theorem trackOmegaPlus_ne_zero (n : ℕ) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    trackOmegaPlus n (-1) φ ψ ≠ 0 := by
  intro h0
  have hlt := re_trackOmegaPlus_lt_zero n hφ0 hφ1 ψ
  rw [h0, Complex.zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- Nonvanishing of `trackOmegaMinus n (-1) φ ψ` for `0 < φ < 1`. -/
theorem trackOmegaMinus_ne_zero (n : ℕ) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    trackOmegaMinus n (-1) φ ψ ≠ 0 := by
  intro h0
  have hlt := re_trackOmegaMinus_lt_zero n hφ0 hφ1 ψ
  rw [h0, Complex.zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- Distinctness `trackOmegaPlus n (-1) φ ψ ≠ trackOmegaMinus n (-1) φ ψ` for `1 ≤ n`,
`0 < φ < 1`, and `ψ ≠ 0`. -/
theorem trackOmegaPlus_ne_trackOmegaMinus {n : ℕ} (hn : 1 ≤ n) {φ ψ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hψ : ψ ≠ 0) :
    trackOmegaPlus n (-1) φ ψ ≠ trackOmegaMinus n (-1) φ ψ := by
  have him_ne : (trackOmegaPlus n (-1) φ ψ).im ≠ 0 := by
    rcases lt_trichotomy ψ 0 with hneg | rfl | hpos
    · have hpos' : 0 < -ψ := by linarith
      have him := im_trackOmegaPlus_pos hn hφ0 hφ1 hpos'
      have hodd : (trackOmegaPlus n (-1) φ (-ψ)).im = -(trackOmegaPlus n (-1) φ ψ).im := by
        have hz1 : trackZ₁ φ (-ψ) = trackZ₁ φ ψ := by simp [trackZ₁_def]
        have hz2 : trackZ₂ φ (-ψ) = trackZ₂ φ ψ := by simp [trackZ₂_def]
        rw [im_trackOmegaPlus, im_trackOmegaPlus, hz1, hz2]
        ring
      linarith
    · exact absurd rfl hψ
    · exact (im_trackOmegaPlus_pos hn hφ0 hφ1 hpos).ne'
  intro heq
  have h1 := congrArg Complex.im heq
  have h2 := im_trackOmegaPlus_eq_neg_im_trackOmegaMinus n (-1) φ ψ
  exact him_ne (by linarith)

end Papers.arxiv_2302_06406
