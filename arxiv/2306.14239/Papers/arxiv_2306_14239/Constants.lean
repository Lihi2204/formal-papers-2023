module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spectral Parameters for Univariate and Multivariate Gaussian Kernels

This module defines the spectral decay ratio `omega` (`ω` in `\eqref{onedim-eigenvalue-eqnarray}`)
and its inverse-log scale `cOmega` (`c_ω` in `\eqref{const-omega-eqnarray}`) associated with the
Gaussian kernel `exp (-γ² ‖t - s‖²)` (`γ > 0`) under the Gaussian weight `π^{-d/2} exp (-‖x‖²)`.

## Main declarations

- `Papers.«arxiv-2306.14239».omega`: the spectral geometric ratio
  `2 * γ ^ 2 / (1 + 2 * γ ^ 2 + √(1 + 4 * γ ^ 2))`.
- `Papers.«arxiv-2306.14239».cOmega`: the inverse logarithmic ratio `|Real.log (omega γ)|⁻¹`.
- `Papers.«arxiv-2306.14239».omega_pos`, `Papers.«arxiv-2306.14239».omega_lt_one`,
  `Papers.«arxiv-2306.14239».omega_mem_Ioo`, `Papers.«arxiv-2306.14239».cOmega_pos`,
  `Papers.«arxiv-2306.14239».cOmega_mul_abs_log_omega`,
  `Papers.«arxiv-2306.14239».cOmega_mul_log_omega`.

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 1 (`\label{onedim-eigenvalue-eqnarray}`, line 164): `omega`.
  - Section 2 (`\label{const-omega-eqnarray}`, line 211): `cOmega`.
-/

public section

namespace Papers.arxiv_2306_14239

open Real Set

/-- The geometric decay ratio `ω = 2 γ² / (1 + 2 γ² + √(1 + 4 γ²))` of the 1D Gaussian kernel
eigenvalues. -/
noncomputable def omega (γ : ℝ) : ℝ :=
  2 * γ ^ 2 / (1 + 2 * γ ^ 2 + √(1 + 4 * γ ^ 2))

/-- Defining equation for `omega`. -/
lemma omega_def (γ : ℝ) :
    omega γ = 2 * γ ^ 2 / (1 + 2 * γ ^ 2 + √(1 + 4 * γ ^ 2)) :=
  omega.eq_1 γ

/-- The spectral ratio `omega γ` is strictly positive whenever `γ > 0`. -/
theorem omega_pos {γ : ℝ} (hγ : 0 < γ) : 0 < omega γ := by
  rw [omega_def]
  positivity

/-- The spectral ratio `omega γ` is strictly less than `1` for every real `γ`. -/
theorem omega_lt_one (γ : ℝ) : omega γ < 1 := by
  rw [omega_def]
  have hsq : 1 ≤ √(1 + 4 * γ ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg γ])
  have hden : 0 < 1 + 2 * γ ^ 2 + √(1 + 4 * γ ^ 2) := by positivity
  rw [div_lt_one hden]
  linarith

/-- For `γ > 0`, `omega γ ∈ Set.Ioo 0 1`. -/
theorem omega_mem_Ioo {γ : ℝ} (hγ : 0 < γ) : omega γ ∈ Ioo 0 1 :=
  ⟨omega_pos hγ, omega_lt_one γ⟩

/-- For every real `γ`, `0 < 1 - omega γ`. -/
theorem one_sub_omega_pos (γ : ℝ) : 0 < 1 - omega γ :=
  sub_pos.mpr (omega_lt_one γ)

/-- For `γ > 0`, `Real.log (omega γ) < 0`. -/
theorem log_omega_neg {γ : ℝ} (hγ : 0 < γ) : Real.log (omega γ) < 0 :=
  Real.log_neg (omega_pos hγ) (omega_lt_one γ)

/-- For `γ > 0`, `|Real.log (omega γ)| = -Real.log (omega γ)`. -/
theorem abs_log_omega {γ : ℝ} (hγ : 0 < γ) :
    |Real.log (omega γ)| = -Real.log (omega γ) :=
  abs_of_neg (log_omega_neg hγ)

/-- For `γ > 0`, `0 < |Real.log (omega γ)|`. -/
theorem abs_log_omega_pos {γ : ℝ} (hγ : 0 < γ) : 0 < |Real.log (omega γ)| :=
  abs_pos.mpr (log_omega_neg hγ).ne

/-- The inverse logarithmic scale `c_ω = 1 / |ln ω|`. -/
noncomputable def cOmega (γ : ℝ) : ℝ :=
  (|Real.log (omega γ)|)⁻¹

/-- Defining equation for `cOmega`. -/
lemma cOmega_def (γ : ℝ) : cOmega γ = (|Real.log (omega γ)|)⁻¹ :=
  cOmega.eq_1 γ

/-- For `γ > 0`, `0 < cOmega γ`. -/
theorem cOmega_pos {γ : ℝ} (hγ : 0 < γ) : 0 < cOmega γ := by
  rw [cOmega_def]
  exact inv_pos.mpr (abs_log_omega_pos hγ)

/-- For `γ > 0`, `cOmega γ * |Real.log (omega γ)| = 1`. -/
@[simp]
theorem cOmega_mul_abs_log_omega {γ : ℝ} (hγ : 0 < γ) :
    cOmega γ * |Real.log (omega γ)| = 1 := by
  rw [cOmega_def, inv_mul_cancel₀ (abs_log_omega_pos hγ).ne']

/-- For `γ > 0`, `cOmega γ * Real.log (omega γ) = -1`. -/
@[simp]
theorem cOmega_mul_log_omega {γ : ℝ} (hγ : 0 < γ) :
    cOmega γ * Real.log (omega γ) = -1 := by
  have habs := cOmega_mul_abs_log_omega hγ
  rw [abs_log_omega hγ, mul_neg] at habs
  linarith

/-- For `γ > 0`, `Real.exp (-((cOmega γ)⁻¹)) = omega γ`. -/
theorem exp_neg_inv_cOmega {γ : ℝ} (hγ : 0 < γ) :
    Real.exp (-((cOmega γ)⁻¹)) = omega γ := by
  rw [cOmega_def, inv_inv, abs_log_omega hγ, neg_neg, Real.exp_log (omega_pos hγ)]

end Papers.arxiv_2306_14239
