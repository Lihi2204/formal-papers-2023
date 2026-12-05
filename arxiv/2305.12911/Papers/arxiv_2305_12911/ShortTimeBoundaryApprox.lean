module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_12911.Problem
public import Papers.arxiv_2305_12911.ShortTimeLaplace

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Time Laplace-Domain Boundary Approximations Across Cases 1--4

Formalization under standard Lean axioms of the rational multiplier bounds, reduced-system
boundary trace formulas, and Cases 1--4 short-time Laplace-domain boundary approximations in
Section 5 of Kwassi Anani's paper on reaction--diffusion problems on bounded
intervals.

## Main declarations

* `Papers.arxiv_2305_12911.exists_abs_ratMulU1L1_sub_le` through
  `Papers.arxiv_2305_12911.isBigO_ratMulUxL1`: explicit and asymptotic $O(p^{-2})$ /
  $O(p^{-5/2})$ remainder estimates between the exact reduced-system rational multipliers and the
  ten Laplace-domain boundary kernels from `Papers/arxiv_2305_12911/ShortTimeLaplace.lean`.
* `Papers.arxiv_2305_12911.laplaceApproxUL1`, `Papers.arxiv_2305_12911.laplaceApproxUL2`,
  `Papers.arxiv_2305_12911.laplaceApproxUxL1`, `Papers.arxiv_2305_12911.laplaceApproxUxL2`:
  short-time Laplace-domain approximations for the boundary traces $U(l_1, p)$, $U(l_2, p)$,
  $U_x(l_1, p)$, and $U_x(l_2, p)$ covering both $\beta_i \ne 0$ and $\beta_i = 0$.
* `Papers.arxiv_2305_12911.reducedSystem_left_eq_of_ne_zero`,
  `Papers.arxiv_2305_12911.reducedSystem_left_eq_of_beta_zero`,
  `Papers.arxiv_2305_12911.reducedSystem_right_eq_of_ne_zero`,
  `Papers.arxiv_2305_12911.reducedSystem_right_eq_of_beta_zero`, and
  `Papers.arxiv_2305_12911.reducedSystem_case1_eq` through
  `Papers.arxiv_2305_12911.reducedSystem_case4_eq`: exact algebraic solution formulas for
  $\mathcal{S}^a(p) x = b$ in all four boundary regimes.
* `Papers.arxiv_2305_12911.laplaceApproxUL1_isBigO_of_beta_ne_zero` through
  `Papers.arxiv_2305_12911.laplaceApprox_case4_isBigO`: $O(p^{-2})$ and $O(p^{-5/2})$
  Laplace-domain approximation theorems for every boundary trace across Cases 1--4.

## Source correspondence

* Compiled `template.tex`, Section 5 (`\label{sec:5}`,
  Cases 1--4 boundary trace approximations), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Asymptotics Filter MeasureTheory Set

/-! ### Section 1: Rational Multiplier $O(p^{-2})$ and $O(p^{-5/2})$ Remainder Bounds -/

private lemma exists_abs_inv_sqrt_add_sub_le (b κ : ℝ) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      Real.sqrt (b + p) - κ ≠ 0 ∧
        |1 / (Real.sqrt (b + p) - κ) -
          (Real.sqrt (1 / p) + κ / p + (κ ^ 2 - b / 2) * (1 / p) ^ (3 / 2 : ℝ))| ≤
          C * p ^ (-2 : ℝ) := by
  let N_bnd : ℝ := |κ| ^ 3 + |b| * |κ| / 2 + b ^ 2 + |b| * |κ| + |b| * κ ^ 2
  refine ⟨4 * N_bnd, by positivity, max 1 (max (2 * |b|) (16 * κ ^ 2)), le_max_left _ _,
    fun p hp ↦ ?_⟩
  have hp1 : 1 ≤ p := (le_max_left _ _).trans hp
  have hp_pos : 0 < p := by linarith
  have h2b : 2 * |b| ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have h16k : 16 * κ ^ 2 ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  set s : ℝ := Real.sqrt (b + p)
  set q : ℝ := Real.sqrt p
  have hq_ge1 : 1 ≤ q := Real.one_le_sqrt.mpr hp1
  have hq_pos : 0 < q := by linarith
  have hq_sq : q ^ 2 = p := Real.sq_sqrt hp_pos.le
  have hbp_pos : 0 < b + p := by linarith [neg_le_abs b]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hbp_pos
  have hs_sq : s ^ 2 = b + p := Real.sq_sqrt hbp_pos.le
  have hs_ge : q / 2 ≤ s :=
    Real.le_sqrt_of_sq_le (by rw [div_pow, hq_sq]; linarith [neg_le_abs b])
  have h4k_le : 4 * |κ| ≤ q := Real.le_sqrt_of_sq_le (by rw [mul_pow, sq_abs]; linarith)
  have hsk_pos : 0 < s - κ := by linarith [le_abs_self κ]
  refine ⟨hsk_pos.ne', ?_⟩
  have hsq1 : Real.sqrt (1 / p) = q⁻¹ := by rw [one_div, Real.sqrt_inv]
  have hrpow32 : (1 / p) ^ (3 / 2 : ℝ) = q⁻¹ ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (one_div_pos.mpr hp_pos),
      Real.rpow_one, ← Real.sqrt_eq_rpow, hsq1, one_div, ← hq_sq]; ring
  rw [hsq1, hrpow32, show κ / p = κ * q⁻¹ ^ 2 by rw [← hq_sq]; ring]
  have hspq_pos : 0 < s + q := add_pos hs_pos hq_pos
  have hb_eq : b = (s - q) * (s + q) := by
    calc b = (b + p) - p := by ring
      _ = s ^ 2 - q ^ 2 := by rw [hs_sq, hq_sq]
      _ = (s - q) * (s + q) := by ring
  have hsq_diff : s - q = b / (s + q) := by rw [hb_eq]; field_simp [hspq_pos.ne']
  let num : ℝ := (κ ^ 3 - b / 2 * κ) + b / 2 * (s - q) + b * q * (s - q) / (2 * (s + q)) -
    b * κ * q / (s + q) - b * κ ^ 2 / (s + q)
  have hid : 1 / (s - κ) - (q⁻¹ + κ * q⁻¹ ^ 2 + (κ ^ 2 - b / 2) * q⁻¹ ^ 3) =
      num / ((s - κ) * q ^ 3) := by
    dsimp only [num]; field_simp [hsk_pos.ne', hq_pos.ne', hspq_pos.ne']; rw [hb_eq]; ring
  have hnum_le : |num| ≤ N_bnd := by
    have h1 : |κ ^ 3 - b / 2 * κ| ≤ |κ| ^ 3 + |b| * |κ| / 2 := by
      refine (abs_sub _ _).trans ?_; rw [abs_pow, abs_mul, abs_div, abs_two]; linarith
    have hsq_abs : |s - q| ≤ |b| := by
      rw [hsq_diff, abs_div, abs_of_pos hspq_pos]; exact div_le_self (abs_nonneg b) (by linarith)
    have h2 : |b / 2 * (s - q)| ≤ b ^ 2 / 2 := by
      rw [abs_mul, abs_div, abs_two, ← sq_abs b]
      calc |b| / 2 * |s - q| ≤ |b| / 2 * |b| := by gcongr
        _ = |b| ^ 2 / 2 := by ring
    have h3 : |b * q * (s - q) / (2 * (s + q))| ≤ b ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hspq_pos,
        abs_of_pos hq_pos, hsq_diff, abs_div, abs_of_pos hspq_pos]
      have hq_div : q / (s + q) ≤ 1 := (div_le_one hspq_pos).mpr (by linarith)
      have h1_div : (1 : ℝ) / (s + q) ≤ 1 := (div_le_one hspq_pos).mpr (by linarith)
      calc |b| * q * (|b| / (s + q)) / (2 * (s + q))
          = (b ^ 2 / 2) * (q / (s + q)) * (1 / (s + q)) := by rw [← sq_abs b]; field_simp
        _ ≤ (b ^ 2 / 2) * 1 * 1 := by gcongr
        _ = b ^ 2 / 2 := by ring
    have h4 : |b * κ * q / (s + q)| ≤ |b| * |κ| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hspq_pos, abs_of_pos hq_pos,
        show |b| * |κ| * q / (s + q) = (|b| * |κ|) * (q / (s + q)) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hspq_pos).mpr (by linarith))
    have h5 : |b * κ ^ 2 / (s + q)| ≤ |b| * κ ^ 2 := by
      rw [abs_div, abs_mul, abs_sq, abs_of_pos hspq_pos]
      exact div_le_self (by positivity) (by linarith)
    dsimp only [num, N_bnd]
    linarith [abs_sub (κ ^ 3 - b / 2 * κ + b / 2 * (s - q) +
        b * q * (s - q) / (2 * (s + q)) - b * κ * q / (s + q)) (b * κ ^ 2 / (s + q)),
      abs_sub (κ ^ 3 - b / 2 * κ + b / 2 * (s - q) +
        b * q * (s - q) / (2 * (s + q))) (b * κ * q / (s + q)),
      abs_add_le (κ ^ 3 - b / 2 * κ + b / 2 * (s - q)) (b * q * (s - q) / (2 * (s + q))),
      abs_add_le (κ ^ 3 - b / 2 * κ) (b / 2 * (s - q))]
  have hsk_ge : q / 4 ≤ s - κ := by linarith [le_abs_self κ]
  have hden_ge : p ^ 2 / 4 ≤ (s - κ) * q ^ 3 := by
    have hq4 : q ^ 4 = p ^ 2 := by rw [← hq_sq]; ring
    calc p ^ 2 / 4 = (q / 4) * q ^ 3 := by rw [← hq4]; ring
      _ ≤ (s - κ) * q ^ 3 := by gcongr
  rw [hid, abs_div, abs_of_pos (mul_pos hsk_pos (pow_pos hq_pos 3))]
  have hp2_rpow : (p ^ 2)⁻¹ = p ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
  calc |num| / ((s - κ) * q ^ 3)
      ≤ N_bnd / (p ^ 2 / 4) := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = (4 * N_bnd) * p ^ (-2 : ℝ) := by rw [← hp2_rpow]; ring

private lemma exists_abs_affine_inv_sqrt_sub_le (b β c A B : ℝ) (hβ : β ≠ 0) (f g : ℝ → ℝ)
    (hf : ∀ p : ℝ,
      f p = (A * β * Real.sqrt (b + p) + (B * β - A * c)) / (β * Real.sqrt (b + p) - c))
    (hg : ∀ p : ℝ, g p = A + B * (Real.sqrt (1 / p) + (c / β) / p +
      ((c / β) ^ 2 - b / 2) * (1 / p) ^ (3 / 2 : ℝ))) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀, |f p - g p| ≤ C * p ^ (-2 : ℝ) := by
  obtain ⟨C, hC, p₀, hp₀, hbound⟩ := exists_abs_inv_sqrt_add_sub_le b (c / β)
  refine ⟨|B| * C, mul_nonneg (abs_nonneg B) hC, p₀, hp₀, fun p hp ↦ ?_⟩
  obtain ⟨hne, hle⟩ := hbound p hp
  have hne' : β * Real.sqrt (b + p) - c ≠ 0 := fun h0 ↦
    hne (by rw [sub_eq_zero] at h0 ⊢; field_simp [hβ]; linear_combination h0)
  have hid : (A * β * Real.sqrt (b + p) + (B * β - A * c)) / (β * Real.sqrt (b + p) - c) =
      A + B / (Real.sqrt (b + p) - c / β) := by field_simp [hβ, hne, hne']; ring
  rw [hf p, hid, hg p,
    show A + B / (Real.sqrt (b + p) - c / β) - (A + B * (Real.sqrt (1 / p) + (c / β) / p +
      ((c / β) ^ 2 - b / 2) * (1 / p) ^ (3 / 2 : ℝ))) =
      B * (1 / (Real.sqrt (b + p) - c / β) - (Real.sqrt (1 / p) + (c / β) / p +
        ((c / β) ^ 2 - b / 2) * (1 / p) ^ (3 / 2 : ℝ))) by ring,
    abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg B)

private lemma isBigO_zpow_neg_two_of_exists {h : ℝ → ℝ}
    (hex : ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀, |h p| ≤ C * p ^ (-2 : ℝ)) :
    h =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  obtain ⟨C, _, p₀, hp₀, hbound⟩ := hex
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨p₀, fun p hp ↦ ?_⟩)
  have hp_pos : 0 < p := by linarith
  have hzpow : p ^ (-2 : ℝ) = p ^ (-2 : ℤ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hp_pos _), ← hzpow]
  exact hbound p hp

/-- Explicit $O(p^{-2})$ bound for the left-boundary Dirichlet/Robin multiplier of $G_1(p)$. -/
theorem exists_abs_ratMulU1L1_sub_le {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |-a / (β₁ * Real.sqrt (b + p) - a * α₁) - laplaceKernelU1L1 a b α₁ β₁ p| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₁ (a * α₁) 0 (-a / β₁) hβ₁ _ _
    (fun _ ↦ by field_simp [hβ₁]; ring)
    (fun _ ↦ by rw [laplaceKernelU1L1_def]; field_simp [hβ₁]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the left-boundary multiplier of $G_1(p)$. -/
theorem isBigO_ratMulU1L1 {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    (fun p : ℝ ↦ -a / (β₁ * Real.sqrt (b + p) - a * α₁) - laplaceKernelU1L1 a b α₁ β₁ p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulU1L1_sub_le hβ₁)

/-- Explicit $O(p^{-2})$ bound for the left-boundary multiplier of $R(l_1, p)$. -/
theorem exists_abs_ratMulU2L1_sub_le {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |2 * Real.sqrt (b + p) * β₁ / (β₁ * Real.sqrt (b + p) - a * α₁) -
        (2 + laplaceKernelU2L1 a b α₁ β₁ p)| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₁ (a * α₁) 2 (2 * a * α₁ / β₁) hβ₁ _ _
    (fun _ ↦ by field_simp [hβ₁]; ring)
    (fun _ ↦ by rw [laplaceKernelU2L1_def]; field_simp [hβ₁]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the left-boundary multiplier of $R(l_1, p)$. -/
theorem isBigO_ratMulU2L1 {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    (fun p : ℝ ↦ 2 * Real.sqrt (b + p) * β₁ / (β₁ * Real.sqrt (b + p) - a * α₁) -
        (2 + laplaceKernelU2L1 a b α₁ β₁ p)) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulU2L1_sub_le hβ₁)

/-- Explicit $O(p^{-2})$ bound for the left-boundary flux multiplier of $G_1(p)$. -/
theorem exists_abs_ratMulUx1L1_sub_le {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |Real.sqrt (b + p) / (β₁ * Real.sqrt (b + p) - a * α₁) -
        (β₁⁻¹ + laplaceKernelUx1L1 a b α₁ β₁ p)| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₁ (a * α₁) β₁⁻¹ (a * α₁ / β₁ ^ 2) hβ₁ _ _
    (fun _ ↦ by field_simp [hβ₁]; ring)
    (fun _ ↦ by rw [laplaceKernelUx1L1_def]; field_simp [hβ₁]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the left-boundary flux multiplier of $G_1(p)$. -/
theorem isBigO_ratMulUx1L1 {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    (fun p : ℝ ↦ Real.sqrt (b + p) / (β₁ * Real.sqrt (b + p) - a * α₁) -
        (β₁⁻¹ + laplaceKernelUx1L1 a b α₁ β₁ p)) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulUx1L1_sub_le hβ₁)

/-- Explicit $O(p^{-2})$ bound for the left-boundary flux multiplier of $R(l_1, p)$. -/
theorem exists_abs_ratMulUx2L1_sub_le {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |-2 * α₁ * Real.sqrt (b + p) / (β₁ * Real.sqrt (b + p) - a * α₁) -
        (laplaceKernelUx2L1 a b α₁ β₁ p - 2 * α₁ / β₁)| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₁ (a * α₁) (-2 * α₁ / β₁) (-2 * α₁ ^ 2 * a / β₁ ^ 2)
    hβ₁ _ _ (fun _ ↦ by field_simp [hβ₁]; ring)
    (fun _ ↦ by rw [laplaceKernelUx2L1_def]; field_simp [hβ₁]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the left-boundary flux multiplier of $R(l_1, p)$. -/
theorem isBigO_ratMulUx2L1 {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    (fun p : ℝ ↦ -2 * α₁ * Real.sqrt (b + p) / (β₁ * Real.sqrt (b + p) - a * α₁) -
        (laplaceKernelUx2L1 a b α₁ β₁ p - 2 * α₁ / β₁)) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulUx2L1_sub_le hβ₁)

/-- Explicit $O(p^{-2})$ bound for the right-boundary multiplier of $G_2(p)$. -/
theorem exists_abs_ratMulU1L2_sub_le {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |a / (β₂ * Real.sqrt (b + p) + α₂ * a) - laplaceKernelU1L2 a b α₂ β₂ p| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₂ (-(a * α₂)) 0 (a / β₂) hβ₂ _ _
    (fun p ↦ by
      rw [show β₂ * Real.sqrt (b + p) + α₂ * a = β₂ * Real.sqrt (b + p) - -(a * α₂) by ring]
      field_simp [hβ₂]; ring)
    (fun _ ↦ by rw [laplaceKernelU1L2_def]; field_simp [hβ₂]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the right-boundary multiplier of $G_2(p)$. -/
theorem isBigO_ratMulU1L2 {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    (fun p : ℝ ↦ a / (β₂ * Real.sqrt (b + p) + α₂ * a) - laplaceKernelU1L2 a b α₂ β₂ p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulU1L2_sub_le hβ₂)

/-- Explicit $O(p^{-2})$ bound for the right-boundary multiplier of $R(l_2, p)$. -/
theorem exists_abs_ratMulU2L2_sub_le {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |2 * Real.sqrt (b + p) * β₂ / (β₂ * Real.sqrt (b + p) + α₂ * a) -
        (2 + laplaceKernelU2L2 a b α₂ β₂ p)| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₂ (-(a * α₂)) 2 (-2 * α₂ * a / β₂) hβ₂ _ _
    (fun _ ↦ by field_simp [hβ₂]; ring)
    (fun _ ↦ by rw [laplaceKernelU2L2_def]; field_simp [hβ₂]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the right-boundary multiplier of $R(l_2, p)$. -/
theorem isBigO_ratMulU2L2 {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    (fun p : ℝ ↦ 2 * Real.sqrt (b + p) * β₂ / (β₂ * Real.sqrt (b + p) + α₂ * a) -
        (2 + laplaceKernelU2L2 a b α₂ β₂ p)) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulU2L2_sub_le hβ₂)

/-- Explicit $O(p^{-2})$ bound for the right-boundary flux multiplier of $G_2(p)$. -/
theorem exists_abs_ratMulUx1L2_sub_le {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |Real.sqrt (b + p) / (β₂ * Real.sqrt (b + p) + α₂ * a) -
        (β₂⁻¹ + laplaceKernelUx1L2 a b α₂ β₂ p)| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₂ (-(a * α₂)) β₂⁻¹ (-α₂ * a / β₂ ^ 2) hβ₂ _ _
    (fun _ ↦ by field_simp [hβ₂]; ring)
    (fun _ ↦ by rw [laplaceKernelUx1L2_def]; field_simp [hβ₂]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the right-boundary flux multiplier of $G_2(p)$. -/
theorem isBigO_ratMulUx1L2 {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    (fun p : ℝ ↦ Real.sqrt (b + p) / (β₂ * Real.sqrt (b + p) + α₂ * a) -
        (β₂⁻¹ + laplaceKernelUx1L2 a b α₂ β₂ p)) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulUx1L2_sub_le hβ₂)

/-- Explicit $O(p^{-2})$ bound for the right-boundary flux multiplier of $R(l_2, p)$. -/
theorem exists_abs_ratMulUx2L2_sub_le {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    ∃ C ≥ 0, ∃ p₀ ≥ 1, ∀ p ≥ p₀,
      |-2 * α₂ * Real.sqrt (b + p) / (β₂ * Real.sqrt (b + p) + α₂ * a) -
        (laplaceKernelUx2L2 a b α₂ β₂ p - 2 * α₂ / β₂)| ≤ C * p ^ (-2 : ℝ) :=
  exists_abs_affine_inv_sqrt_sub_le b β₂ (-(a * α₂)) (-2 * α₂ / β₂) (2 * α₂ ^ 2 * a / β₂ ^ 2)
    hβ₂ _ _ (fun _ ↦ by field_simp [hβ₂]; ring)
    (fun _ ↦ by rw [laplaceKernelUx2L2_def]; field_simp [hβ₂]; ring)

/-- Asymptotic $O(p^{-2})$ bound for the right-boundary flux multiplier of $R(l_2, p)$. -/
theorem isBigO_ratMulUx2L2 {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    (fun p : ℝ ↦ -2 * α₂ * Real.sqrt (b + p) / (β₂ * Real.sqrt (b + p) + α₂ * a) -
        (laplaceKernelUx2L2 a b α₂ β₂ p - 2 * α₂ / β₂)) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  isBigO_zpow_neg_two_of_exists (exists_abs_ratMulUx2L2_sub_le hβ₂)

/-- Explicit $O(p^{-5/2})$ bound for $\sqrt{b + p} / p - U_x^{l_2}(p)$ on $[1, \infty)$. -/
theorem exists_abs_ratMulUxL2_sub_le (b : ℝ) :
    ∃ C ≥ 0, ∀ p ≥ 1,
      |Real.sqrt (b + p) / p - laplaceKernelUxL2 b p| ≤ C * p ^ (-(5 / 2 : ℝ)) := by
  let M : ℝ := max 1 (-b)
  let C : ℝ := max (b ^ 2 / 2) ((1 + |b| / 2) * M ^ (5 / 2 : ℝ))
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun p hp1 ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hp52 : p ^ (5 / 2 : ℝ) * p ^ (-(5 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
  by_cases hbp : 0 ≤ b + p
  · set s : ℝ := Real.sqrt (b + p)
    set q : ℝ := Real.sqrt p
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hq_ge1 : 1 ≤ q := Real.one_le_sqrt.mpr hp1
    have hq_pos : 0 < q := by linarith
    have hs_sq : s ^ 2 = b + p := Real.sq_sqrt hbp
    have hq_sq : q ^ 2 = p := Real.sq_sqrt hp_pos.le
    have hspq : 0 < s + q := by linarith
    have hsq1 : Real.sqrt (1 / p) = q⁻¹ := by rw [one_div, Real.sqrt_inv]
    have hrpow32 : (1 / p) ^ (3 / 2 : ℝ) = q⁻¹ ^ 3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (one_div_pos.mpr hp_pos),
        Real.rpow_one, ← Real.sqrt_eq_rpow, hsq1, one_div, ← hq_sq]; ring
    have hb_eq : b = (s - q) * (s + q) := by
      calc b = (b + p) - p := by ring
        _ = s ^ 2 - q ^ 2 := by rw [hs_sq, hq_sq]
        _ = (s - q) * (s + q) := by ring
    have hid : s / p - laplaceKernelUxL2 b p = -(s - q) ^ 2 / (2 * q ^ 3) := by
      rw [laplaceKernelUxL2_def, hsq1, hrpow32, ← hq_sq]; field_simp [hq_pos.ne']; rw [hb_eq]; ring
    have hsq_diff : |s - q| ≤ |b| / q := by
      rw [show s - q = b / (s + q) by rw [hb_eq]; field_simp [hspq.ne'], abs_div, abs_of_pos hspq]
      exact div_le_div_of_nonneg_left (abs_nonneg b) hq_pos (by linarith)
    have hq5 : q ^ 5 = p ^ (5 / 2 : ℝ) := by
      dsimp only [q]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hid, abs_div, abs_neg, abs_sq, abs_of_pos (by positivity)]
    calc (s - q) ^ 2 / (2 * q ^ 3)
        = |s - q| ^ 2 / (2 * q ^ 3) := by rw [sq_abs]
      _ ≤ (|b| / q) ^ 2 / (2 * q ^ 3) := by gcongr
      _ = (b ^ 2 / 2) / q ^ 5 := by rw [div_pow, sq_abs]; ring
      _ = (b ^ 2 / 2) * p ^ (-(5 / 2 : ℝ)) := by rw [hq5, Real.rpow_neg hp_pos.le, div_eq_mul_inv]
      _ ≤ C * p ^ (-(5 / 2 : ℝ)) := by gcongr; exact le_max_left _ _
  · push Not at hbp
    have hpM : p ≤ M := le_trans (by linarith) (le_max_right 1 (-b))
    have h1p_nonneg : 0 ≤ 1 / p := by positivity
    have h1p_le : 1 / p ≤ 1 := div_le_one_of_le₀ hp1 hp_pos.le
    have hsqrt_le : Real.sqrt (1 / p) ≤ 1 := Real.sqrt_le_one.mpr h1p_le
    have hrpow_le : (1 / p) ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h1p_nonneg h1p_le (by positivity)
    rw [Real.sqrt_eq_zero_of_nonpos hbp.le, zero_div, zero_sub, abs_neg, laplaceKernelUxL2_def]
    have habs : |Real.sqrt (1 / p) + b / 2 * (1 / p) ^ (3 / 2 : ℝ)| ≤ 1 + |b| / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_div, abs_two,
        abs_of_nonneg (Real.rpow_nonneg h1p_nonneg _)]
      nlinarith [abs_nonneg b]
    calc |Real.sqrt (1 / p) + b / 2 * (1 / p) ^ (3 / 2 : ℝ)|
        ≤ (1 + |b| / 2) * 1 := by linarith
      _ = (1 + |b| / 2) * (p ^ (5 / 2 : ℝ) * p ^ (-(5 / 2 : ℝ))) := by rw [hp52]
      _ ≤ (1 + |b| / 2) * (M ^ (5 / 2 : ℝ) * p ^ (-(5 / 2 : ℝ))) := by gcongr
      _ = ((1 + |b| / 2) * M ^ (5 / 2 : ℝ)) * p ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ C * p ^ (-(5 / 2 : ℝ)) := by gcongr; exact le_max_right _ _

/-- Asymptotic $O(p^{-5/2})$ bound for $\sqrt{b + p} / p - U_x^{l_2}(p)$ as $p \to +\infty$. -/
theorem isBigO_ratMulUxL2 (b : ℝ) :
    (fun p : ℝ ↦ Real.sqrt (b + p) / p - laplaceKernelUxL2 b p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_ratMulUxL2_sub_le b
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hbound p hp

/-- Asymptotic $O(p^{-5/2})$ bound for $\sqrt{b + p} / p - U_x^{l_1}(p)$ as $p \to +\infty$. -/
theorem isBigO_ratMulUxL1 (b : ℝ) :
    (fun p : ℝ ↦ Real.sqrt (b + p) / p - laplaceKernelUxL1 b p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) :=
  isBigO_ratMulUxL2 b

/-! ### Section 2: Boundary Approximations and Reduced-System Solution Identities -/

/-- Short-time Laplace-domain approximation $U^a(l_1, p)$ at $x = l_1$. -/
def laplaceApproxUL1 (a b α₁ β₁ : ℝ) (G₁ R_l1 : ℝ → ℝ) (p : ℝ) : ℝ :=
  if β₁ = 0 then G₁ p / α₁
  else 2 * R_l1 p + laplaceKernelU1L1 a b α₁ β₁ p * G₁ p + laplaceKernelU2L1 a b α₁ β₁ p * R_l1 p

/-- Unfolding lemma for `laplaceApproxUL1`. -/
theorem laplaceApproxUL1_def (a b α₁ β₁ : ℝ) (G₁ R_l1 : ℝ → ℝ) (p : ℝ) :
    laplaceApproxUL1 a b α₁ β₁ G₁ R_l1 p = if β₁ = 0 then G₁ p / α₁ else
      2 * R_l1 p + laplaceKernelU1L1 a b α₁ β₁ p * G₁ p + laplaceKernelU2L1 a b α₁ β₁ p * R_l1 p :=
  rfl

@[simp] theorem laplaceApproxUL1_of_ne_zero {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0)
    (G₁ R_l1 : ℝ → ℝ) (p : ℝ) :
    laplaceApproxUL1 a b α₁ β₁ G₁ R_l1 p = 2 * R_l1 p +
      laplaceKernelU1L1 a b α₁ β₁ p * G₁ p + laplaceKernelU2L1 a b α₁ β₁ p * R_l1 p := by
  simp [laplaceApproxUL1_def, hβ₁]

@[simp] theorem laplaceApproxUL1_zero (a b α₁ : ℝ) (G₁ R_l1 : ℝ → ℝ) (p : ℝ) :
    laplaceApproxUL1 a b α₁ 0 G₁ R_l1 p = G₁ p / α₁ := by simp [laplaceApproxUL1_def]

/-- Short-time Laplace-domain approximation $U^a(l_2, p)$ at $x = l_2$. -/
def laplaceApproxUL2 (a b α₂ β₂ : ℝ) (G₂ R_l2 : ℝ → ℝ) (p : ℝ) : ℝ :=
  if β₂ = 0 then G₂ p / α₂
  else 2 * R_l2 p + laplaceKernelU1L2 a b α₂ β₂ p * G₂ p + laplaceKernelU2L2 a b α₂ β₂ p * R_l2 p

/-- Unfolding lemma for `laplaceApproxUL2`. -/
theorem laplaceApproxUL2_def (a b α₂ β₂ : ℝ) (G₂ R_l2 : ℝ → ℝ) (p : ℝ) :
    laplaceApproxUL2 a b α₂ β₂ G₂ R_l2 p = if β₂ = 0 then G₂ p / α₂ else
      2 * R_l2 p + laplaceKernelU1L2 a b α₂ β₂ p * G₂ p + laplaceKernelU2L2 a b α₂ β₂ p * R_l2 p :=
  rfl

@[simp] theorem laplaceApproxUL2_of_ne_zero {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    (G₂ R_l2 : ℝ → ℝ) (p : ℝ) :
    laplaceApproxUL2 a b α₂ β₂ G₂ R_l2 p = 2 * R_l2 p +
      laplaceKernelU1L2 a b α₂ β₂ p * G₂ p + laplaceKernelU2L2 a b α₂ β₂ p * R_l2 p := by
  simp [laplaceApproxUL2_def, hβ₂]

@[simp] theorem laplaceApproxUL2_zero (a b α₂ : ℝ) (G₂ R_l2 : ℝ → ℝ) (p : ℝ) :
    laplaceApproxUL2 a b α₂ 0 G₂ R_l2 p = G₂ p / α₂ := by simp [laplaceApproxUL2_def]

/-- Short-time Laplace-domain flux approximation $U_x^a(l_1, p)$ at $x = l_1$. -/
def laplaceApproxUxL1 (a b α₁ β₁ : ℝ) (G₁ R_l1 G₁q Rq_l1 : ℝ → ℝ) (g₁0 rl1_0 p : ℝ) : ℝ :=
  if β₁ = 0 then (1 / a) * laplaceKernelUxL1 b p * (2 * (Rq_l1 p + rl1_0) - (G₁q p + g₁0) / α₁)
  else G₁ p / β₁ - (2 * α₁ / β₁) * R_l1 p +
    laplaceKernelUx1L1 a b α₁ β₁ p * G₁ p + laplaceKernelUx2L1 a b α₁ β₁ p * R_l1 p

/-- Unfolding lemma for `laplaceApproxUxL1`. -/
theorem laplaceApproxUxL1_def (a b α₁ β₁ : ℝ) (G₁ R_l1 G₁q Rq_l1 : ℝ → ℝ) (g₁0 rl1_0 p : ℝ) :
    laplaceApproxUxL1 a b α₁ β₁ G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p =
      if β₁ = 0 then
        (1 / a) * laplaceKernelUxL1 b p * (2 * (Rq_l1 p + rl1_0) - (G₁q p + g₁0) / α₁)
      else G₁ p / β₁ - (2 * α₁ / β₁) * R_l1 p +
        laplaceKernelUx1L1 a b α₁ β₁ p * G₁ p + laplaceKernelUx2L1 a b α₁ β₁ p * R_l1 p := rfl

@[simp] theorem laplaceApproxUxL1_of_ne_zero {a b α₁ β₁ : ℝ} (hβ₁ : β₁ ≠ 0)
    (G₁ R_l1 G₁q Rq_l1 : ℝ → ℝ) (g₁0 rl1_0 p : ℝ) :
    laplaceApproxUxL1 a b α₁ β₁ G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p = G₁ p / β₁ - (2 * α₁ / β₁) * R_l1 p +
      laplaceKernelUx1L1 a b α₁ β₁ p * G₁ p + laplaceKernelUx2L1 a b α₁ β₁ p * R_l1 p := by
  simp [laplaceApproxUxL1_def, hβ₁]

@[simp] theorem laplaceApproxUxL1_zero (a b α₁ : ℝ)
    (G₁ R_l1 G₁q Rq_l1 : ℝ → ℝ) (g₁0 rl1_0 p : ℝ) :
    laplaceApproxUxL1 a b α₁ 0 G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p =
      (1 / a) * laplaceKernelUxL1 b p * (2 * (Rq_l1 p + rl1_0) - (G₁q p + g₁0) / α₁) := by
  simp [laplaceApproxUxL1_def]

/-- Short-time Laplace-domain flux approximation $U_x^a(l_2, p)$ at $x = l_2$. -/
def laplaceApproxUxL2 (a b α₂ β₂ : ℝ) (G₂ R_l2 G₂q Rq_l2 : ℝ → ℝ) (g₂0 rl2_0 p : ℝ) : ℝ :=
  if β₂ = 0 then (1 / a) * laplaceKernelUxL2 b p * ((G₂q p + g₂0) / α₂ - 2 * (Rq_l2 p + rl2_0))
  else G₂ p / β₂ - (2 * α₂ / β₂) * R_l2 p +
    laplaceKernelUx1L2 a b α₂ β₂ p * G₂ p + laplaceKernelUx2L2 a b α₂ β₂ p * R_l2 p

/-- Unfolding lemma for `laplaceApproxUxL2`. -/
theorem laplaceApproxUxL2_def (a b α₂ β₂ : ℝ) (G₂ R_l2 G₂q Rq_l2 : ℝ → ℝ) (g₂0 rl2_0 p : ℝ) :
    laplaceApproxUxL2 a b α₂ β₂ G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p =
      if β₂ = 0 then
        (1 / a) * laplaceKernelUxL2 b p * ((G₂q p + g₂0) / α₂ - 2 * (Rq_l2 p + rl2_0))
      else G₂ p / β₂ - (2 * α₂ / β₂) * R_l2 p +
        laplaceKernelUx1L2 a b α₂ β₂ p * G₂ p + laplaceKernelUx2L2 a b α₂ β₂ p * R_l2 p := rfl

@[simp] theorem laplaceApproxUxL2_of_ne_zero {a b α₂ β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    (G₂ R_l2 G₂q Rq_l2 : ℝ → ℝ) (g₂0 rl2_0 p : ℝ) :
    laplaceApproxUxL2 a b α₂ β₂ G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p = G₂ p / β₂ - (2 * α₂ / β₂) * R_l2 p +
      laplaceKernelUx1L2 a b α₂ β₂ p * G₂ p + laplaceKernelUx2L2 a b α₂ β₂ p * R_l2 p := by
  simp [laplaceApproxUxL2_def, hβ₂]

@[simp] theorem laplaceApproxUxL2_zero (a b α₂ : ℝ)
    (G₂ R_l2 G₂q Rq_l2 : ℝ → ℝ) (g₂0 rl2_0 p : ℝ) :
    laplaceApproxUxL2 a b α₂ 0 G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p =
      (1 / a) * laplaceKernelUxL2 b p * ((G₂q p + g₂0) / α₂ - 2 * (Rq_l2 p + rl2_0)) := by
  simp [laplaceApproxUxL2_def]

/-- Exact left-boundary solution of the reduced $4 \times 4$ system $\mathcal{S}^a(p) x = b$ when
$\beta_1 \sqrt{b + p} - a \alpha_1 \ne 0$. -/
theorem reducedSystem_left_eq_of_ne_zero (P : ReactionDiffusionParams) {p : ℝ}
    (hbp : 0 < P.b + p) (hne : P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁ ≠ 0)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    x 0 = (-P.a / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ +
        (2 * Real.sqrt (P.b + p) * P.β₁ / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * R₁ ∧
      x 1 = (Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ +
        (-2 * P.α₁ * Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * R₁ := by
  have e0 : P.α₁ * x 0 + P.β₁ * x 1 = G₁ := by simpa using congr_fun hsys 0
  have e2 : (1 / 2 : ℝ) * x 0 + (P.a / (2 * Real.sqrt (P.b + p))) * x 1 = R₁ := by
    simpa using congr_fun hsys 2
  have hs : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  have e2' : Real.sqrt (P.b + p) * x 0 + P.a * x 1 = 2 * Real.sqrt (P.b + p) * R₁ := by
    field_simp [hs] at e2; linear_combination e2
  set D : ℝ := P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁
  have hD : D ≠ 0 := hne
  have hx0 : x 0 * D = -P.a * G₁ + 2 * Real.sqrt (P.b + p) * P.β₁ * R₁ := by
    dsimp only [D]; linear_combination -P.a * e0 + P.β₁ * e2'
  have hx1 : x 1 * D = Real.sqrt (P.b + p) * G₁ + -2 * P.α₁ * Real.sqrt (P.b + p) * R₁ := by
    dsimp only [D]; linear_combination Real.sqrt (P.b + p) * e0 - P.α₁ * e2'
  refine ⟨?_, ?_⟩
  · rw [show (-P.a / D) * G₁ + (2 * Real.sqrt (P.b + p) * P.β₁ / D) * R₁ =
      (-P.a * G₁ + 2 * Real.sqrt (P.b + p) * P.β₁ * R₁) / D by ring, eq_div_iff hD]
    exact hx0
  · rw [show (Real.sqrt (P.b + p) / D) * G₁ + (-2 * P.α₁ * Real.sqrt (P.b + p) / D) * R₁ =
      (Real.sqrt (P.b + p) * G₁ + -2 * P.α₁ * Real.sqrt (P.b + p) * R₁) / D by ring, eq_div_iff hD]
    exact hx1

/-- Exact left-boundary solution of $\mathcal{S}^a(p) x = b$ in the Dirichlet case $\beta_1 = 0$. -/
theorem reducedSystem_left_eq_of_beta_zero (P : ReactionDiffusionParams)
    (hβ₁ : P.β₁ = 0) (hα₁ : P.α₁ ≠ 0) (ha : P.a ≠ 0) {p : ℝ} (hbp : 0 < P.b + p)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    x 0 = G₁ / P.α₁ ∧ x 1 = (Real.sqrt (P.b + p) / P.a) * (2 * R₁ - G₁ / P.α₁) := by
  have e0 : P.α₁ * x 0 = G₁ := by simpa [hβ₁] using congr_fun hsys 0
  have e2 : (1 / 2 : ℝ) * x 0 + (P.a / (2 * Real.sqrt (P.b + p))) * x 1 = R₁ := by
    simpa using congr_fun hsys 2
  have hs : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  have e2' : Real.sqrt (P.b + p) * x 0 + P.a * x 1 = 2 * Real.sqrt (P.b + p) * R₁ := by
    field_simp [hs] at e2; linear_combination e2
  exact ⟨by field_simp [hα₁]; linear_combination e0,
    by field_simp [hα₁, ha]; linear_combination -Real.sqrt (P.b + p) * e0 + P.α₁ * e2'⟩

/-- Exact right-boundary solution of the reduced $4 \times 4$ system $\mathcal{S}^a(p) x = b$ when
$\beta_2 \sqrt{b + p} + \alpha_2 a \ne 0$. -/
theorem reducedSystem_right_eq_of_ne_zero (P : ReactionDiffusionParams) {p : ℝ}
    (hbp : 0 < P.b + p) (hne : P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a ≠ 0)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    x 2 = (P.a / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ +
        (2 * Real.sqrt (P.b + p) * P.β₂ / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * R₂ ∧
      x 3 = (Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ +
        (-2 * P.α₂ * Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * R₂ := by
  have e1 : P.α₂ * x 2 + P.β₂ * x 3 = G₂ := by simpa using congr_fun hsys 1
  have e3 : (1 / 2 : ℝ) * x 2 - (P.a / (2 * Real.sqrt (P.b + p))) * x 3 = R₂ := by
    simpa using congr_fun hsys 3
  have hs : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  have e3' : Real.sqrt (P.b + p) * x 2 - P.a * x 3 = 2 * Real.sqrt (P.b + p) * R₂ := by
    field_simp [hs] at e3; linear_combination e3
  set D : ℝ := P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a
  have hD : D ≠ 0 := hne
  have hx2 : x 2 * D = P.a * G₂ + 2 * Real.sqrt (P.b + p) * P.β₂ * R₂ := by
    dsimp only [D]; linear_combination P.a * e1 + P.β₂ * e3'
  have hx3 : x 3 * D = Real.sqrt (P.b + p) * G₂ + -2 * P.α₂ * Real.sqrt (P.b + p) * R₂ := by
    dsimp only [D]; linear_combination Real.sqrt (P.b + p) * e1 - P.α₂ * e3'
  refine ⟨?_, ?_⟩
  · rw [show (P.a / D) * G₂ + (2 * Real.sqrt (P.b + p) * P.β₂ / D) * R₂ =
      (P.a * G₂ + 2 * Real.sqrt (P.b + p) * P.β₂ * R₂) / D by ring, eq_div_iff hD]
    exact hx2
  · rw [show (Real.sqrt (P.b + p) / D) * G₂ + (-2 * P.α₂ * Real.sqrt (P.b + p) / D) * R₂ =
      (Real.sqrt (P.b + p) * G₂ + -2 * P.α₂ * Real.sqrt (P.b + p) * R₂) / D by ring, eq_div_iff hD]
    exact hx3

/-- Exact right-boundary solution of $\mathcal{S}^a(p) x = b$ in the Dirichlet case
$\beta_2 = 0$. -/
theorem reducedSystem_right_eq_of_beta_zero (P : ReactionDiffusionParams)
    (hβ₂ : P.β₂ = 0) (hα₂ : P.α₂ ≠ 0) (ha : P.a ≠ 0) {p : ℝ} (hbp : 0 < P.b + p)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    x 2 = G₂ / P.α₂ ∧ x 3 = (Real.sqrt (P.b + p) / P.a) * (G₂ / P.α₂ - 2 * R₂) := by
  have e1 : P.α₂ * x 2 = G₂ := by simpa [hβ₂] using congr_fun hsys 1
  have e3 : (1 / 2 : ℝ) * x 2 - (P.a / (2 * Real.sqrt (P.b + p))) * x 3 = R₂ := by
    simpa using congr_fun hsys 3
  have hs : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  have e3' : Real.sqrt (P.b + p) * x 2 - P.a * x 3 = 2 * Real.sqrt (P.b + p) * R₂ := by
    field_simp [hs] at e3; linear_combination e3
  exact ⟨by field_simp [hα₂]; linear_combination e1,
    by field_simp [hα₂, ha]; linear_combination Real.sqrt (P.b + p) * e1 - P.α₂ * e3'⟩

private lemma alpha_ne_zero_of_beta_zero {α β : ℝ} (hnd : α ^ 2 + β ^ 2 ≠ 0) (hβ : β = 0) :
    α ≠ 0 := fun hα ↦ hnd (by simp [hα, hβ])

/-- Case 1 ($\beta_1 \ne 0$ and $\beta_2 \ne 0$) exact solution of $\mathcal{S}^a(p) x = b$. -/
theorem reducedSystem_case1_eq (P : ReactionDiffusionParams) {p : ℝ} (hbp : 0 < P.b + p)
    (hL : P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁ ≠ 0)
    (hR : P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a ≠ 0)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    (x 0 = (-P.a / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ +
        (2 * Real.sqrt (P.b + p) * P.β₁ / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * R₁ ∧
      x 1 = (Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ +
        (-2 * P.α₁ * Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * R₁) ∧
    (x 2 = (P.a / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ +
        (2 * Real.sqrt (P.b + p) * P.β₂ / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * R₂ ∧
      x 3 = (Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ +
        (-2 * P.α₂ * Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * R₂) :=
  ⟨reducedSystem_left_eq_of_ne_zero P hbp hL hsys, reducedSystem_right_eq_of_ne_zero P hbp hR hsys⟩

/-- Case 2 ($\beta_1 \ne 0$ and $\beta_2 = 0$) exact solution of $\mathcal{S}^a(p) x = b$. -/
theorem reducedSystem_case2_eq (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    (hβ₂ : P.β₂ = 0) {p : ℝ} (hbp : 0 < P.b + p)
    (hL : P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁ ≠ 0)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    (x 0 = (-P.a / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ +
        (2 * Real.sqrt (P.b + p) * P.β₁ / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * R₁ ∧
      x 1 = (Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ +
        (-2 * P.α₁ * Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * R₁) ∧
    (x 2 = G₂ / P.α₂ ∧ x 3 = (Real.sqrt (P.b + p) / P.a) * (G₂ / P.α₂ - 2 * R₂)) :=
  ⟨reducedSystem_left_eq_of_ne_zero P hbp hL hsys, reducedSystem_right_eq_of_beta_zero P hβ₂
    (alpha_ne_zero_of_beta_zero hP.right_nondeg hβ₂) hP.a_ne_zero hbp hsys⟩

/-- Case 3 ($\beta_1 = 0$ and $\beta_2 \ne 0$) exact solution of $\mathcal{S}^a(p) x = b$. -/
theorem reducedSystem_case3_eq (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    (hβ₁ : P.β₁ = 0) {p : ℝ} (hbp : 0 < P.b + p)
    (hR : P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a ≠ 0)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    (x 0 = G₁ / P.α₁ ∧ x 1 = (Real.sqrt (P.b + p) / P.a) * (2 * R₁ - G₁ / P.α₁)) ∧
    (x 2 = (P.a / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ +
        (2 * Real.sqrt (P.b + p) * P.β₂ / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * R₂ ∧
      x 3 = (Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ +
        (-2 * P.α₂ * Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * R₂) :=
  ⟨reducedSystem_left_eq_of_beta_zero P hβ₁
      (alpha_ne_zero_of_beta_zero hP.left_nondeg hβ₁) hP.a_ne_zero hbp hsys,
    reducedSystem_right_eq_of_ne_zero P hbp hR hsys⟩

/-- Case 4 ($\beta_1 = 0$ and $\beta_2 = 0$) exact solution of $\mathcal{S}^a(p) x = b$. -/
theorem reducedSystem_case4_eq (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    (hβ₁ : P.β₁ = 0) (hβ₂ : P.β₂ = 0) {p : ℝ} (hbp : 0 < P.b + p)
    {x : Fin 4 → ℝ} {G₁ G₂ R₁ R₂ : ℝ}
    (hsys : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R₁, R₂]) :
    (x 0 = G₁ / P.α₁ ∧ x 1 = (Real.sqrt (P.b + p) / P.a) * (2 * R₁ - G₁ / P.α₁)) ∧
    (x 2 = G₂ / P.α₂ ∧ x 3 = (Real.sqrt (P.b + p) / P.a) * (G₂ / P.α₂ - 2 * R₂)) :=
  ⟨reducedSystem_left_eq_of_beta_zero P hβ₁
      (alpha_ne_zero_of_beta_zero hP.left_nondeg hβ₁) hP.a_ne_zero hbp hsys,
    reducedSystem_right_eq_of_beta_zero P hβ₂
      (alpha_ne_zero_of_beta_zero hP.right_nondeg hβ₂) hP.a_ne_zero hbp hsys⟩

/-! ### Section 3: Laplace-Domain Boundary Approximations Across Cases 1--4 -/

private lemma scaled_nondeg_local {a α β : ℝ} (ha : a ≠ 0) (hnd : α ^ 2 + β ^ 2 ≠ 0) :
    (a * α) ^ 2 + β ^ 2 ≠ 0 := by
  intro h
  have h1 : (a * α) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg β]) (sq_nonneg _)
  have h2 : β ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (a * α)]) (sq_nonneg _)
  rcases mul_eq_zero.mp (sq_eq_zero_iff.mp h1) with rfl | hα
  · exact ha rfl
  · exact hnd (by simp [hα, sq_eq_zero_iff.mp h2])

private lemma linear_sqrt_sub_ne_zero_ev (b c d : ℝ) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    ∀ᶠ p : ℝ in atTop, d * Real.sqrt (b + p) - c ≠ 0 := by
  by_cases hd : d = 0
  · exact Eventually.of_forall fun p ↦ by simp [hd, show c ≠ 0 from fun h0 ↦ hcd (by simp [h0, hd])]
  · refine eventually_atTop.mpr ⟨(c / d) ^ 2 + 1 - b, fun p hp ↦ ?_⟩
    have hlt : |c / d| < Real.sqrt (b + p) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    intro hzero
    have heq : Real.sqrt (b + p) = c / d := by
      have h1 : d * Real.sqrt (b + p) = c := sub_eq_zero.mp hzero
      rw [mul_comm] at h1; field_simp [hd]; exact h1
    rw [heq] at hlt; exact (lt_abs.mpr (Or.inl hlt)).false

private lemma isBigO_linear_comb_of_ne_zero {f m₁ m₂ a₁ a₂ G R : ℝ → ℝ}
    (hfg : ∀ᶠ p : ℝ in atTop, f p = m₁ p * G p + m₂ p * R p)
    (hm₁ : (fun p : ℝ ↦ m₁ p - a₁ p) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)))
    (hm₂ : (fun p : ℝ ↦ m₂ p - a₂ p) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)))
    (hG : G =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hR : R =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun p : ℝ ↦ f p - (a₁ p * G p + a₂ p * R p)) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  have hsum : (fun p : ℝ ↦ (m₁ p - a₁ p) * G p + (m₂ p - a₂ p) * R p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by simpa using (hm₁.mul hG).add (hm₂.mul hR)
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hfg] with p hp; rw [hp]; ring

private lemma isBigO_dirichlet_flux_of_intervalIntegral {a b α : ℝ} (ha : a ≠ 0) (hα : α ≠ 0)
    {flux g g' r r' : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g' (volume.restrict (Ioi 0)))
    (hg_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g' volume 0 t)
    (hg_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g' t) (Ioi 0))
    (hg_ftc : ∀ t > (0 : ℝ), g t = g 0 + ∫ τ in (0 : ℝ)..t, g' τ)
    (hr_meas : AEStronglyMeasurable r' (volume.restrict (Ioi 0)))
    (hr_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r' volume 0 t)
    (hr_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r' t) (Ioi 0))
    (hr_ftc : ∀ t > (0 : ℝ), r t = r 0 + ∫ τ in (0 : ℝ)..t, r' τ)
    (hGq : LaplaceTransform.realLaplaceTransform g' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRq : LaplaceTransform.realLaplaceTransform r' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hflux : ∀ᶠ p : ℝ in atTop,
      flux p = (Real.sqrt (b + p) / a) *
        (2 * LaplaceTransform.realLaplaceTransform r p -
          LaplaceTransform.realLaplaceTransform g p / α)) :
    (fun p : ℝ ↦ flux p - (1 / a) * laplaceKernelUxL1 b p *
        (2 * (LaplaceTransform.realLaplaceTransform r' p + r 0) -
          (LaplaceTransform.realLaplaceTransform g' p + g 0) / α)) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
  have hbr : (fun p : ℝ ↦ (1 / a) *
      (2 * (LaplaceTransform.realLaplaceTransform r' p + r 0) -
        α⁻¹ * (LaplaceTransform.realLaplaceTransform g' p + g 0))) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
    (((hRq.add (isBigO_const_const (r 0) (one_ne_zero : (1 : ℝ) ≠ 0) atTop)).const_mul_left
      2).sub ((hGq.add (isBigO_const_const (g 0) (one_ne_zero : (1 : ℝ) ≠ 0) atTop)).const_mul_left
      α⁻¹)).const_mul_left (1 / a)
  have hmul_br : (fun p : ℝ ↦ (Real.sqrt (b + p) / p - laplaceKernelUxL1 b p) *
      ((1 / a) * (2 * (LaplaceTransform.realLaplaceTransform r' p + r 0) -
        α⁻¹ * (LaplaceTransform.realLaplaceTransform g' p + g 0)))) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
    simpa using (isBigO_ratMulUxL1 b).mul hbr
  refine hmul_br.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hg_ev, hr_ev, hflux] with p hp hgp hrp hfl
  have hg_lap := (LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    hg_meas hg_int hgp hp hg_ftc).2
  have hr_lap := (LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    hr_meas hr_int hrp hp hr_ftc).2
  rw [hfl, hg_lap, hr_lap]; field_simp [ha, hα, hp.ne']

/-- Left-boundary value approximation $U^a(l_1, p) - U_{\mathrm{approx}}(l_1, p) = O(p^{-2})$
when $\beta_1 \ne 0$. -/
theorem laplaceApproxUL1_isBigO_of_beta_ne_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ ≠ 0) {x : ℝ → Fin 4 → ℝ}
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) = ![G₁ p, G₂ p, R_l1 p, R_l2 p]) :
    (fun p : ℝ ↦ x p 0 - laplaceApproxUL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  have hnd : (P.a * P.α₁) ^ 2 + P.β₁ ^ 2 ≠ 0 := scaled_nondeg_local hP.a_ne_zero hP.left_nondeg
  have hfg : ∀ᶠ p : ℝ in atTop, x p 0 =
      (-P.a / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ p +
      (2 * Real.sqrt (P.b + p) * P.β₁ / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * R_l1 p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      linear_sqrt_sub_ne_zero_ev P.b (P.a * P.α₁) P.β₁ hnd, hsys] with p hp hne hs
    exact (reducedSystem_left_eq_of_ne_zero P (hP.b_add_pos hp) hne hs).1
  have hO := isBigO_linear_comb_of_ne_zero hfg (isBigO_ratMulU1L1 hβ₁)
    (isBigO_ratMulU2L1 hβ₁) hG₁ hRl1
  refine hO.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [laplaceApproxUL1_of_ne_zero hβ₁]; ring

/-- Left-boundary flux approximation $U_x^a(l_1, p) - U_{x,\mathrm{approx}}(l_1, p) = O(p^{-2})$
when $\beta_1 \ne 0$. -/
theorem laplaceApproxUxL1_isBigO_of_beta_ne_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ ≠ 0) {x : ℝ → Fin 4 → ℝ}
    {G₁ G₂ R_l1 R_l2 G₁q Rq_l1 : ℝ → ℝ} (g₁0 rl1_0 : ℝ)
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) = ![G₁ p, G₂ p, R_l1 p, R_l2 p]) :
    (fun p : ℝ ↦ x p 1 -
        laplaceApproxUxL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  have hnd : (P.a * P.α₁) ^ 2 + P.β₁ ^ 2 ≠ 0 := scaled_nondeg_local hP.a_ne_zero hP.left_nondeg
  have hfg : ∀ᶠ p : ℝ in atTop, x p 1 =
      (Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) * G₁ p +
      (-2 * P.α₁ * Real.sqrt (P.b + p) / (P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁)) *
        R_l1 p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      linear_sqrt_sub_ne_zero_ev P.b (P.a * P.α₁) P.β₁ hnd, hsys] with p hp hne hs
    exact (reducedSystem_left_eq_of_ne_zero P (hP.b_add_pos hp) hne hs).2
  have hO := isBigO_linear_comb_of_ne_zero hfg (isBigO_ratMulUx1L1 hβ₁)
    (isBigO_ratMulUx2L1 hβ₁) hG₁ hRl1
  refine hO.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [laplaceApproxUxL1_of_ne_zero hβ₁]; ring

/-- Exact left-boundary Dirichlet formula $U^a(l_1, p) = U_{\mathrm{approx}}(l_1, p)$ when
$\beta_1 = 0$. -/
theorem laplaceApproxUL1_eq_of_beta_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) {x : ℝ → Fin 4 → ℝ}
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) = ![G₁ p, G₂ p, R_l1 p, R_l2 p]) :
    ∀ᶠ p : ℝ in atTop, x p 0 = laplaceApproxUL1 P.a P.b P.α₁ 0 G₁ R_l1 p := by
  have hα₁ := alpha_ne_zero_of_beta_zero hP.left_nondeg hβ₁
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsys] with p hp hs
  rw [laplaceApproxUL1_zero]
  exact (reducedSystem_left_eq_of_beta_zero P hβ₁ hα₁ hP.a_ne_zero (hP.b_add_pos hp) hs).1

/-- Left-boundary Dirichlet flux approximation
$U_x^a(l_1, p) - U_{x,\mathrm{approx}}(l_1, p) = O(p^{-5/2})$ when $\beta_1 = 0$. -/
theorem laplaceApproxUxL1_isBigO_of_beta_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) {x : ℝ → Fin 4 → ℝ}
    {g₁ g₁' r_l1 r_l1' G₂ R_l2 : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioi 0)))
    (hg₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₁' volume 0 t)
    (hg₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁' t) (Ioi 0))
    (hg₁_ftc : ∀ t > (0 : ℝ), g₁ t = g₁ 0 + ∫ τ in (0 : ℝ)..t, g₁' τ)
    (hr₁_meas : AEStronglyMeasurable r_l1' (volume.restrict (Ioi 0)))
    (hr₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l1' volume 0 t)
    (hr₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l1' t) (Ioi 0))
    (hr₁_ftc : ∀ t > (0 : ℝ), r_l1 t = r_l1 0 + ∫ τ in (0 : ℝ)..t, r_l1' τ)
    (hG₁q : LaplaceTransform.realLaplaceTransform g₁' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₁q : LaplaceTransform.realLaplaceTransform r_l1' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) =
        ![LaplaceTransform.realLaplaceTransform g₁ p, G₂ p,
          LaplaceTransform.realLaplaceTransform r_l1 p, R_l2 p]) :
    (fun p : ℝ ↦ x p 1 - laplaceApproxUxL1 P.a P.b P.α₁ 0
        (LaplaceTransform.realLaplaceTransform g₁) (LaplaceTransform.realLaplaceTransform r_l1)
        (LaplaceTransform.realLaplaceTransform g₁') (LaplaceTransform.realLaplaceTransform r_l1')
        (g₁ 0) (r_l1 0) p) =O[atTop] (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
  have hα₁ := alpha_ne_zero_of_beta_zero hP.left_nondeg hβ₁
  have hflux : ∀ᶠ p : ℝ in atTop, x p 1 =
      (Real.sqrt (P.b + p) / P.a) *
        (2 * LaplaceTransform.realLaplaceTransform r_l1 p -
          LaplaceTransform.realLaplaceTransform g₁ p / P.α₁) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsys] with p hp hs
    exact (reducedSystem_left_eq_of_beta_zero P hβ₁ hα₁ hP.a_ne_zero (hP.b_add_pos hp) hs).2
  simpa only [laplaceApproxUxL1_zero] using
    isBigO_dirichlet_flux_of_intervalIntegral hP.a_ne_zero hα₁
      hg₁_meas hg₁_int hg₁_ev hg₁_ftc hr₁_meas hr₁_int hr₁_ev hr₁_ftc hG₁q hR₁q hflux

/-- Right-boundary value approximation $U^a(l_2, p) - U_{\mathrm{approx}}(l_2, p) = O(p^{-2})$
when $\beta_2 \ne 0$. -/
theorem laplaceApproxUL2_isBigO_of_beta_ne_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₂ : P.β₂ ≠ 0) {x : ℝ → Fin 4 → ℝ}
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) = ![G₁ p, G₂ p, R_l1 p, R_l2 p]) :
    (fun p : ℝ ↦ x p 2 - laplaceApproxUL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  have hnd : (-P.a * P.α₂) ^ 2 + P.β₂ ^ 2 ≠ 0 :=
    scaled_nondeg_local (neg_ne_zero.mpr hP.a_ne_zero) hP.right_nondeg
  have hfg : ∀ᶠ p : ℝ in atTop, x p 2 =
      (P.a / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ p +
      (2 * Real.sqrt (P.b + p) * P.β₂ / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * R_l2 p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      linear_sqrt_sub_ne_zero_ev P.b (-P.a * P.α₂) P.β₂ hnd, hsys] with p hp hne hs
    exact (reducedSystem_right_eq_of_ne_zero P (hP.b_add_pos hp)
      (by convert hne using 1; ring) hs).1
  have hO := isBigO_linear_comb_of_ne_zero hfg (isBigO_ratMulU1L2 hβ₂)
    (isBigO_ratMulU2L2 hβ₂) hG₂ hRl2
  refine hO.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [laplaceApproxUL2_of_ne_zero hβ₂]; ring

/-- Right-boundary flux approximation $U_x^a(l_2, p) - U_{x,\mathrm{approx}}(l_2, p) = O(p^{-2})$
when $\beta_2 \ne 0$. -/
theorem laplaceApproxUxL2_isBigO_of_beta_ne_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₂ : P.β₂ ≠ 0) {x : ℝ → Fin 4 → ℝ}
    {G₁ G₂ R_l1 R_l2 G₂q Rq_l2 : ℝ → ℝ} (g₂0 rl2_0 : ℝ)
    (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) = ![G₁ p, G₂ p, R_l1 p, R_l2 p]) :
    (fun p : ℝ ↦ x p 3 -
        laplaceApproxUxL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  have hnd : (-P.a * P.α₂) ^ 2 + P.β₂ ^ 2 ≠ 0 :=
    scaled_nondeg_local (neg_ne_zero.mpr hP.a_ne_zero) hP.right_nondeg
  have hfg : ∀ᶠ p : ℝ in atTop, x p 3 =
      (Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) * G₂ p +
      (-2 * P.α₂ * Real.sqrt (P.b + p) / (P.β₂ * Real.sqrt (P.b + p) + P.α₂ * P.a)) *
        R_l2 p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      linear_sqrt_sub_ne_zero_ev P.b (-P.a * P.α₂) P.β₂ hnd, hsys] with p hp hne hs
    exact (reducedSystem_right_eq_of_ne_zero P (hP.b_add_pos hp)
      (by convert hne using 1; ring) hs).2
  have hO := isBigO_linear_comb_of_ne_zero hfg (isBigO_ratMulUx1L2 hβ₂)
    (isBigO_ratMulUx2L2 hβ₂) hG₂ hRl2
  refine hO.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [laplaceApproxUxL2_of_ne_zero hβ₂]; ring

/-- Exact right-boundary Dirichlet formula $U^a(l_2, p) = U_{\mathrm{approx}}(l_2, p)$ when
$\beta_2 = 0$. -/
theorem laplaceApproxUL2_eq_of_beta_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₂ : P.β₂ = 0) {x : ℝ → Fin 4 → ℝ}
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) = ![G₁ p, G₂ p, R_l1 p, R_l2 p]) :
    ∀ᶠ p : ℝ in atTop, x p 2 = laplaceApproxUL2 P.a P.b P.α₂ 0 G₂ R_l2 p := by
  have hα₂ := alpha_ne_zero_of_beta_zero hP.right_nondeg hβ₂
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsys] with p hp hs
  rw [laplaceApproxUL2_zero]
  exact (reducedSystem_right_eq_of_beta_zero P hβ₂ hα₂ hP.a_ne_zero (hP.b_add_pos hp) hs).1

/-- Right-boundary Dirichlet flux approximation
$U_x^a(l_2, p) - U_{x,\mathrm{approx}}(l_2, p) = O(p^{-5/2})$ when $\beta_2 = 0$. -/
theorem laplaceApproxUxL2_isBigO_of_beta_zero (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₂ : P.β₂ = 0) {x : ℝ → Fin 4 → ℝ}
    {G₁ R_l1 g₂ g₂' r_l2 r_l2' : ℝ → ℝ}
    (hg₂_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioi 0)))
    (hg₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₂' volume 0 t)
    (hg₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂' t) (Ioi 0))
    (hg₂_ftc : ∀ t > (0 : ℝ), g₂ t = g₂ 0 + ∫ τ in (0 : ℝ)..t, g₂' τ)
    (hr₂_meas : AEStronglyMeasurable r_l2' (volume.restrict (Ioi 0)))
    (hr₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l2' volume 0 t)
    (hr₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l2' t) (Ioi 0))
    (hr₂_ftc : ∀ t > (0 : ℝ), r_l2 t = r_l2 0 + ∫ τ in (0 : ℝ)..t, r_l2' τ)
    (hG₂q : LaplaceTransform.realLaplaceTransform g₂' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₂q : LaplaceTransform.realLaplaceTransform r_l2' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) =
        ![G₁ p, LaplaceTransform.realLaplaceTransform g₂ p,
          R_l1 p, LaplaceTransform.realLaplaceTransform r_l2 p]) :
    (fun p : ℝ ↦ x p 3 - laplaceApproxUxL2 P.a P.b P.α₂ 0
        (LaplaceTransform.realLaplaceTransform g₂) (LaplaceTransform.realLaplaceTransform r_l2)
        (LaplaceTransform.realLaplaceTransform g₂') (LaplaceTransform.realLaplaceTransform r_l2')
        (g₂ 0) (r_l2 0) p) =O[atTop] (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
  have hα₂ := alpha_ne_zero_of_beta_zero hP.right_nondeg hβ₂
  have hflux : ∀ᶠ p : ℝ in atTop, x p 3 =
      (Real.sqrt (P.b + p) / P.a) *
        (2 * LaplaceTransform.realLaplaceTransform (-r_l2) p -
          LaplaceTransform.realLaplaceTransform (-g₂) p / P.α₂) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsys] with p hp hs
    rw [(reducedSystem_right_eq_of_beta_zero P hβ₂ hα₂ hP.a_ne_zero (hP.b_add_pos hp) hs).2,
      LaplaceTransform.realLaplaceTransform_neg, LaplaceTransform.realLaplaceTransform_neg]; ring
  have hneg_g : ∀ t > (0 : ℝ), -g₂ t = -g₂ 0 + ∫ τ in (0 : ℝ)..t, -g₂' τ := fun t ht ↦ by
    rw [intervalIntegral.integral_neg, hg₂_ftc t ht]; ring
  have hneg_r : ∀ t > (0 : ℝ), -r_l2 t = -r_l2 0 + ∫ τ in (0 : ℝ)..t, -r_l2' τ := fun t ht ↦ by
    rw [intervalIntegral.integral_neg, hr₂_ftc t ht]; ring
  have hO := isBigO_dirichlet_flux_of_intervalIntegral hP.a_ne_zero hα₂
    hg₂_meas.neg (fun t ht ↦ (hg₂_int t ht).neg)
    (hg₂_ev.mono fun p hp ↦ IntegrableOn.congr_fun hp.neg
      (fun t _ ↦ by simp only [Pi.neg_apply, mul_neg]) measurableSet_Ioi) hneg_g
    hr₂_meas.neg (fun t ht ↦ (hr₂_int t ht).neg)
    (hr₂_ev.mono fun p hp ↦ IntegrableOn.congr_fun hp.neg
      (fun t _ ↦ by simp only [Pi.neg_apply, mul_neg]) measurableSet_Ioi) hneg_r
    (hG₂q.neg_left.congr'
      (Eventually.of_forall fun p ↦ (LaplaceTransform.realLaplaceTransform_neg g₂' p).symm)
      (Eventually.of_forall fun _ ↦ rfl))
    (hR₂q.neg_left.congr'
      (Eventually.of_forall fun p ↦ (LaplaceTransform.realLaplaceTransform_neg r_l2' p).symm)
      (Eventually.of_forall fun _ ↦ rfl)) hflux
  refine hO.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  simp only [laplaceApproxUxL2_zero, LaplaceTransform.realLaplaceTransform_neg,
    laplaceKernelUxL1_def, laplaceKernelUxL2_def]
  ring

/-- Combined Case 1 ($\beta_1 \ne 0$, $\beta_2 \ne 0$) boundary approximation theorem. -/
theorem laplaceApprox_case1_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ ≠ 0) (hβ₂ : P.β₂ ≠ 0)
    {x : ℝ → Fin 4 → ℝ} {G₁ G₂ R_l1 R_l2 G₁q Rq_l1 G₂q Rq_l2 : ℝ → ℝ}
    (g₁0 rl1_0 g₂0 rl2_0 : ℝ)
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) = ![G₁ p, G₂ p, R_l1 p, R_l2 p]) :
    (fun p : ℝ ↦ x p 0 - laplaceApproxUL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 p) =O[atTop]
        (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
      (fun p : ℝ ↦ x p 1 - laplaceApproxUxL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p)
        =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
      (fun p : ℝ ↦ x p 2 - laplaceApproxUL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 p) =O[atTop]
        (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
      (fun p : ℝ ↦ x p 3 - laplaceApproxUxL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p)
        =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  ⟨laplaceApproxUL1_isBigO_of_beta_ne_zero P hβ₁ hG₁ hRl1 hsys,
    laplaceApproxUxL1_isBigO_of_beta_ne_zero P hβ₁ g₁0 rl1_0 hG₁ hRl1 hsys,
    laplaceApproxUL2_isBigO_of_beta_ne_zero P hβ₂ hG₂ hRl2 hsys,
    laplaceApproxUxL2_isBigO_of_beta_ne_zero P hβ₂ g₂0 rl2_0 hG₂ hRl2 hsys⟩

/-- Combined Case 2 ($\beta_1 \ne 0$, $\beta_2 = 0$) boundary approximation theorem. -/
theorem laplaceApprox_case2_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ ≠ 0) (hβ₂ : P.β₂ = 0)
    {x : ℝ → Fin 4 → ℝ} {G₁ R_l1 G₁q Rq_l1 g₂ g₂' r_l2 r_l2' : ℝ → ℝ} (g₁0 rl1_0 : ℝ)
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hg₂_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioi 0)))
    (hg₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₂' volume 0 t)
    (hg₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂' t) (Ioi 0))
    (hg₂_ftc : ∀ t > (0 : ℝ), g₂ t = g₂ 0 + ∫ τ in (0 : ℝ)..t, g₂' τ)
    (hr₂_meas : AEStronglyMeasurable r_l2' (volume.restrict (Ioi 0)))
    (hr₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l2' volume 0 t)
    (hr₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l2' t) (Ioi 0))
    (hr₂_ftc : ∀ t > (0 : ℝ), r_l2 t = r_l2 0 + ∫ τ in (0 : ℝ)..t, r_l2' τ)
    (hG₂q : LaplaceTransform.realLaplaceTransform g₂' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₂q : LaplaceTransform.realLaplaceTransform r_l2' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) =
        ![G₁ p, LaplaceTransform.realLaplaceTransform g₂ p,
          R_l1 p, LaplaceTransform.realLaplaceTransform r_l2 p]) :
    (fun p : ℝ ↦ x p 0 - laplaceApproxUL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 p) =O[atTop]
        (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
      (fun p : ℝ ↦ x p 1 - laplaceApproxUxL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p)
        =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
      (∀ᶠ p : ℝ in atTop, x p 2 = laplaceApproxUL2 P.a P.b P.α₂ 0
        (LaplaceTransform.realLaplaceTransform g₂) (LaplaceTransform.realLaplaceTransform r_l2) p) ∧
      (fun p : ℝ ↦ x p 3 - laplaceApproxUxL2 P.a P.b P.α₂ 0
          (LaplaceTransform.realLaplaceTransform g₂) (LaplaceTransform.realLaplaceTransform r_l2)
          (LaplaceTransform.realLaplaceTransform g₂') (LaplaceTransform.realLaplaceTransform r_l2')
          (g₂ 0) (r_l2 0) p) =O[atTop] (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) :=
  ⟨laplaceApproxUL1_isBigO_of_beta_ne_zero P hβ₁ hG₁ hRl1 hsys,
    laplaceApproxUxL1_isBigO_of_beta_ne_zero P hβ₁ g₁0 rl1_0 hG₁ hRl1 hsys,
    laplaceApproxUL2_eq_of_beta_zero P hβ₂ hsys,
    laplaceApproxUxL2_isBigO_of_beta_zero P hβ₂
      hg₂_meas hg₂_int hg₂_ev hg₂_ftc hr₂_meas hr₂_int hr₂_ev hr₂_ftc hG₂q hR₂q hsys⟩

/-- Combined Case 3 ($\beta_1 = 0$, $\beta_2 \ne 0$) boundary approximation theorem. -/
theorem laplaceApprox_case3_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) (hβ₂ : P.β₂ ≠ 0)
    {x : ℝ → Fin 4 → ℝ} {g₁ g₁' r_l1 r_l1' G₂ R_l2 G₂q Rq_l2 : ℝ → ℝ} (g₂0 rl2_0 : ℝ)
    (hg₁_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioi 0)))
    (hg₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₁' volume 0 t)
    (hg₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁' t) (Ioi 0))
    (hg₁_ftc : ∀ t > (0 : ℝ), g₁ t = g₁ 0 + ∫ τ in (0 : ℝ)..t, g₁' τ)
    (hr₁_meas : AEStronglyMeasurable r_l1' (volume.restrict (Ioi 0)))
    (hr₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l1' volume 0 t)
    (hr₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l1' t) (Ioi 0))
    (hr₁_ftc : ∀ t > (0 : ℝ), r_l1 t = r_l1 0 + ∫ τ in (0 : ℝ)..t, r_l1' τ)
    (hG₁q : LaplaceTransform.realLaplaceTransform g₁' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₁q : LaplaceTransform.realLaplaceTransform r_l1' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) =
        ![LaplaceTransform.realLaplaceTransform g₁ p, G₂ p,
          LaplaceTransform.realLaplaceTransform r_l1 p, R_l2 p]) :
    (∀ᶠ p : ℝ in atTop, x p 0 = laplaceApproxUL1 P.a P.b P.α₁ 0
        (LaplaceTransform.realLaplaceTransform g₁) (LaplaceTransform.realLaplaceTransform r_l1) p) ∧
      (fun p : ℝ ↦ x p 1 - laplaceApproxUxL1 P.a P.b P.α₁ 0
          (LaplaceTransform.realLaplaceTransform g₁) (LaplaceTransform.realLaplaceTransform r_l1)
          (LaplaceTransform.realLaplaceTransform g₁') (LaplaceTransform.realLaplaceTransform r_l1')
          (g₁ 0) (r_l1 0) p) =O[atTop] (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) ∧
      (fun p : ℝ ↦ x p 2 - laplaceApproxUL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 p) =O[atTop]
        (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
      (fun p : ℝ ↦ x p 3 - laplaceApproxUxL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p)
        =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) :=
  ⟨laplaceApproxUL1_eq_of_beta_zero P hβ₁ hsys,
    laplaceApproxUxL1_isBigO_of_beta_zero P hβ₁
      hg₁_meas hg₁_int hg₁_ev hg₁_ftc hr₁_meas hr₁_int hr₁_ev hr₁_ftc hG₁q hR₁q hsys,
    laplaceApproxUL2_isBigO_of_beta_ne_zero P hβ₂ hG₂ hRl2 hsys,
    laplaceApproxUxL2_isBigO_of_beta_ne_zero P hβ₂ g₂0 rl2_0 hG₂ hRl2 hsys⟩

/-- Combined Case 4 ($\beta_1 = 0$, $\beta_2 = 0$) boundary approximation theorem. -/
theorem laplaceApprox_case4_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) (hβ₂ : P.β₂ = 0)
    {x : ℝ → Fin 4 → ℝ} {g₁ g₁' r_l1 r_l1' g₂ g₂' r_l2 r_l2' : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioi 0)))
    (hg₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₁' volume 0 t)
    (hg₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁' t) (Ioi 0))
    (hg₁_ftc : ∀ t > (0 : ℝ), g₁ t = g₁ 0 + ∫ τ in (0 : ℝ)..t, g₁' τ)
    (hr₁_meas : AEStronglyMeasurable r_l1' (volume.restrict (Ioi 0)))
    (hr₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l1' volume 0 t)
    (hr₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l1' t) (Ioi 0))
    (hr₁_ftc : ∀ t > (0 : ℝ), r_l1 t = r_l1 0 + ∫ τ in (0 : ℝ)..t, r_l1' τ)
    (hG₁q : LaplaceTransform.realLaplaceTransform g₁' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₁q : LaplaceTransform.realLaplaceTransform r_l1' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hg₂_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioi 0)))
    (hg₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₂' volume 0 t)
    (hg₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂' t) (Ioi 0))
    (hg₂_ftc : ∀ t > (0 : ℝ), g₂ t = g₂ 0 + ∫ τ in (0 : ℝ)..t, g₂' τ)
    (hr₂_meas : AEStronglyMeasurable r_l2' (volume.restrict (Ioi 0)))
    (hr₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l2' volume 0 t)
    (hr₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l2' t) (Ioi 0))
    (hr₂_ftc : ∀ t > (0 : ℝ), r_l2 t = r_l2 0 + ∫ τ in (0 : ℝ)..t, r_l2' τ)
    (hG₂q : LaplaceTransform.realLaplaceTransform g₂' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₂q : LaplaceTransform.realLaplaceTransform r_l2' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hsys : ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p) (x p) =
        ![LaplaceTransform.realLaplaceTransform g₁ p, LaplaceTransform.realLaplaceTransform g₂ p,
          LaplaceTransform.realLaplaceTransform r_l1 p,
          LaplaceTransform.realLaplaceTransform r_l2 p]) :
    (∀ᶠ p : ℝ in atTop, x p 0 = laplaceApproxUL1 P.a P.b P.α₁ 0
        (LaplaceTransform.realLaplaceTransform g₁) (LaplaceTransform.realLaplaceTransform r_l1) p) ∧
      (fun p : ℝ ↦ x p 1 - laplaceApproxUxL1 P.a P.b P.α₁ 0
          (LaplaceTransform.realLaplaceTransform g₁) (LaplaceTransform.realLaplaceTransform r_l1)
          (LaplaceTransform.realLaplaceTransform g₁') (LaplaceTransform.realLaplaceTransform r_l1')
          (g₁ 0) (r_l1 0) p) =O[atTop] (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) ∧
      (∀ᶠ p : ℝ in atTop, x p 2 = laplaceApproxUL2 P.a P.b P.α₂ 0
        (LaplaceTransform.realLaplaceTransform g₂) (LaplaceTransform.realLaplaceTransform r_l2) p) ∧
      (fun p : ℝ ↦ x p 3 - laplaceApproxUxL2 P.a P.b P.α₂ 0
          (LaplaceTransform.realLaplaceTransform g₂) (LaplaceTransform.realLaplaceTransform r_l2)
          (LaplaceTransform.realLaplaceTransform g₂') (LaplaceTransform.realLaplaceTransform r_l2')
          (g₂ 0) (r_l2 0) p) =O[atTop] (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) :=
  ⟨laplaceApproxUL1_eq_of_beta_zero P hβ₁ hsys,
    laplaceApproxUxL1_isBigO_of_beta_zero P hβ₁
      hg₁_meas hg₁_int hg₁_ev hg₁_ftc hr₁_meas hr₁_int hr₁_ev hr₁_ftc hG₁q hR₁q hsys,
    laplaceApproxUL2_eq_of_beta_zero P hβ₂ hsys,
    laplaceApproxUxL2_isBigO_of_beta_zero P hβ₂
      hg₂_meas hg₂_int hg₂_ev hg₂_ftc hr₂_meas hr₂_int hr₂_ev hr₂_ftc hG₂q hR₂q hsys⟩

end Papers.arxiv_2305_12911
