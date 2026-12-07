module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v2, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Vertical-Strip Stirling Bounds for `Complex.Gamma` and Vertical-Line Contour Shifts

This module establishes the uniform vertical-strip Stirling estimates for `Complex.Gamma` and
the vertical-line Cauchy and residue contour-shifting theorems used across the Mellin-Barnes
and residue-expansion proofs in `arXiv:2312.03261v2`:

1. **Uniform vertical-strip Stirling bounds**:
   two-sided uniform bounds on closed vertical strips away from the real axis
   (`exists_norm_Gamma_vertical_bounds_of_one_le_abs`), full-line upper and lower bounds on
   positive vertical strips (`exists_norm_Gamma_vertical_le_of_pos`,
   `exists_norm_Gamma_vertical_lower_of_pos`), and factorial-decay upper bounds on negative
   vertical lines separated from the nonpositive integers (`exists_norm_Gamma_neg_shift_le`).
2. **Rectangle pole integrals and vertical-line contour shifts**:
   evaluation of the counterclockwise rectangular boundary integral of `(z - p)⁻¹`
   (`integral_boundary_rect_inv_sub`), equality of vertical-line integrals for holomorphic
   functions vanishing uniformly at vertical infinity
   (`integral_vertical_eq_of_differentiableOn`), and the vertical-strip residue shift formula
   (`integral_vertical_sub_eq_two_pi_mul_sum_residues`).

## Main declarations

* `Papers.«arxiv-2312.03261».exists_norm_Gamma_vertical_bounds_of_one_le_abs`
* `Papers.«arxiv-2312.03261».exists_norm_Gamma_vertical_le_of_pos`
* `Papers.«arxiv-2312.03261».exists_norm_Gamma_vertical_lower_of_pos`
* `Papers.«arxiv-2312.03261».exists_norm_Gamma_neg_shift_le`
* `Papers.«arxiv-2312.03261».integral_boundary_rect_inv_sub`
* `Papers.«arxiv-2312.03261».integral_vertical_eq_of_differentiableOn`
* `Papers.«arxiv-2312.03261».integral_vertical_sub_eq_two_pi_mul_sum_residues`

## Source correspondence

* Analytic Mellin-Barnes preliminaries supporting Theorem 1, Proposition 1, and Examples 1–5
  of `arXiv:2312.03261v2`: Stirling vertical-strip asymptotics for $\Gamma(\sigma + iy)$,
  decay along left-shifted contour lines $\mathrm{Re}(z) = \gamma_k \to -\infty$, and
  vertical-line Cauchy/residue contour shifts.
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory Topology
open scoped Interval

namespace Papers.arxiv_2312_03261

/-! ### Section 1: Uniform Vertical-Strip Stirling Bounds for `Complex.Gamma` -/

private lemma arg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have habs : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hlt := abs_lt.mp habs
  rw [← Complex.tan_arg z, Real.arctan_tan hlt.1 hlt.2]

private lemma pi_mul_abs_div_two_sub_im_mul_arg_bounds {σ y : ℝ} (hσ : 0 < σ) :
    0 ≤ Real.pi * |y| / 2 - y * ((σ : ℂ) + (y : ℂ) * Complex.I).arg ∧
      Real.pi * |y| / 2 - y * ((σ : ℂ) + (y : ℂ) * Complex.I).arg ≤ σ := by
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = y := by simp [z]
  have harg : z.arg = Real.arctan (y / σ) := by
    rw [arg_of_re_pos (hzre.symm ▸ hσ), hzre, hzim]
  rw [harg]
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hny : 0 < -y := neg_pos.mpr hy
    have hdiv : 0 < -y / σ := div_pos hny hσ
    have h1 : y * Real.arctan (y / σ) = (-y) * Real.arctan (-y / σ) := by
      rw [show y / σ = -(-y / σ) by ring, Real.arctan_neg]; ring
    rw [abs_of_neg hy, h1]
    have hinv : Real.pi / 2 - Real.arctan (-y / σ) = Real.arctan (σ / -y) := by
      rw [← Real.arctan_inv_of_pos hdiv, inv_div]
    have hdiff : Real.pi * (-y) / 2 - (-y) * Real.arctan (-y / σ) =
        (-y) * Real.arctan (σ / -y) := by
      rw [← hinv]; ring
    rw [hdiff]
    have hnonneg : 0 ≤ σ / -y := div_nonneg hσ.le hny.le
    refine ⟨mul_nonneg hny.le (Real.arctan_nonneg.mpr hnonneg), ?_⟩
    calc
      (-y) * Real.arctan (σ / -y) ≤ (-y) * (σ / -y) :=
        mul_le_mul_of_nonneg_left (Real.arctan_le_self hnonneg) hny.le
      _ = σ := by field_simp [hy.ne]
  · simp [hσ.le]
  · have hdiv : 0 < y / σ := div_pos hy hσ
    rw [abs_of_pos hy]
    have hinv : Real.pi / 2 - Real.arctan (y / σ) = Real.arctan (σ / y) := by
      rw [← Real.arctan_inv_of_pos hdiv, inv_div]
    have hdiff : Real.pi * y / 2 - y * Real.arctan (y / σ) = y * Real.arctan (σ / y) := by
      rw [← hinv]; ring
    rw [hdiff]
    have hnonneg : 0 ≤ σ / y := div_nonneg hσ.le hy.le
    refine ⟨mul_nonneg hy.le (Real.arctan_nonneg.mpr hnonneg), ?_⟩
    calc
      y * Real.arctan (σ / y) ≤ y * (σ / y) :=
        mul_le_mul_of_nonneg_left (Real.arctan_le_self hnonneg) hy.le
      _ = σ := by field_simp

private lemma Gamma_add_nat {z : ℂ} {N : ℕ} (hz : ∀ j < N, z + (j : ℂ) ≠ 0) :
    Complex.Gamma (z + (N : ℂ)) =
      (∏ j ∈ Finset.range N, (z + (j : ℂ))) * Complex.Gamma z := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : z + (N : ℂ) ≠ 0 := hz N (Nat.lt_succ_self N)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hN,
      ih (fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)), Finset.prod_range_succ]
    ring

private lemma prod_range_sub_eq_factorial (k : ℕ) :
    (∏ j ∈ Finset.range k, ((k - j : ℕ) : ℝ)) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma exists_norm_Gamma_vertical_bounds_of_one_le {σ₂ : ℝ} (hσ₂ : 1 ≤ σ₂) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ σ ∈ Set.Icc (1 : ℝ) σ₂, ∀ y : ℝ,
      c * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) ≤
        ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
  let L : ℝ := -2 - σ₂ * Real.log 2 - σ₂ + Real.log (2 * Real.pi) / 2
  let U : ℝ := 2 + σ₂ * Real.log σ₂ + σ₂ - 1 + Real.log (2 * Real.pi) / 2
  refine ⟨Real.exp L, Real.exp U, Real.exp_pos L, Real.exp_pos U, fun σ hσ y ↦ ?_⟩
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hσpos : 0 < σ := by linarith [hσ.1]
  have hz0 : z ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp [hzre] at this
    linarith
  have hnorm_ge_one : 1 ≤ ‖z‖ := by
    calc
      (1 : ℝ) ≤ σ := hσ.1
      _ ≤ |z.re| := by rw [hzre, abs_of_pos hσpos]
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hnorm_ge_one
  have hy1_pos : 0 < 1 + |y| := by positivity
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hzre.symm ▸ hσpos))
    linarith
  have hstir := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hz0
  rw [hzre, hzim, Real.cos_pi_div_two] at hstir
  have hstir2 : |Real.log ‖Complex.Gamma z‖ - ((σ - 1 / 2) * Real.log ‖z‖ -
      y * z.arg - σ + Real.log (2 * Real.pi) / 2)| ≤ 2 := by
    refine hstir.trans ?_
    have h1 : (1 - (0 : ℝ)) ^ 3 * ‖z‖ = ‖z‖ := by ring
    rw [h1]
    exact div_le_self (by norm_num) hnorm_ge_one
  have hstir_bounds := abs_le.mp hstir2
  have hnorm_lo : (1 / 2 : ℝ) * (1 + |y|) ≤ ‖z‖ := by
    have h1 : σ ≤ ‖z‖ := by
      calc
        σ = |z.re| := by rw [hzre, abs_of_pos hσpos]
        _ ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : |y| ≤ ‖z‖ := by
      simpa [hzim] using Complex.abs_im_le_norm z
    linarith [hσ.1]
  have hnorm_hi : ‖z‖ ≤ σ₂ * (1 + |y|) := by
    have htri : ‖z‖ ≤ σ + |y| := by
      calc
        ‖z‖ ≤ ‖(σ : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = σ + |y| := by
          rw [Complex.norm_real, Real.norm_of_nonneg hσpos.le, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    nlinarith [hσ.2, hσ₂, abs_nonneg y]
  have hlog_lo : -Real.log 2 ≤ Real.log ‖z‖ - Real.log (1 + |y|) := by
    rw [← Real.log_div hnorm_pos.ne' hy1_pos.ne']
    have h1 : (2 : ℝ)⁻¹ ≤ ‖z‖ / (1 + |y|) := by
      rw [le_div_iff₀ hy1_pos]
      linarith
    calc
      -Real.log 2 = Real.log (2 : ℝ)⁻¹ := (Real.log_inv 2).symm
      _ ≤ Real.log (‖z‖ / (1 + |y|)) := Real.log_le_log (by positivity) h1
  have hlog_hi : Real.log ‖z‖ - Real.log (1 + |y|) ≤ Real.log σ₂ := by
    rw [← Real.log_div hnorm_pos.ne' hy1_pos.ne']
    have h1 : ‖z‖ / (1 + |y|) ≤ σ₂ := (div_le_iff₀ hy1_pos).mpr hnorm_hi
    exact Real.log_le_log (div_pos hnorm_pos hy1_pos) h1
  have hlog_term_lo : -(σ₂ * Real.log 2) ≤ (σ - 1 / 2) * (Real.log ‖z‖ - Real.log (1 + |y|)) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hσhalf_pos : 0 ≤ σ - 1 / 2 := by linarith [hσ.1]
    have hσhalf_le : σ - 1 / 2 ≤ σ₂ := by linarith [hσ.2]
    calc
      -(σ₂ * Real.log 2) = σ₂ * (-Real.log 2) := by ring
      _ ≤ (σ - 1 / 2) * (-Real.log 2) := by nlinarith
      _ ≤ (σ - 1 / 2) * (Real.log ‖z‖ - Real.log (1 + |y|)) :=
        mul_le_mul_of_nonneg_left hlog_lo hσhalf_pos
  have hlog_term_hi : (σ - 1 / 2) * (Real.log ‖z‖ - Real.log (1 + |y|)) ≤ σ₂ * Real.log σ₂ := by
    have hlogσ₂ : 0 ≤ Real.log σ₂ := Real.log_nonneg hσ₂
    have hσhalf_pos : 0 ≤ σ - 1 / 2 := by linarith [hσ.1]
    have hσhalf_le : σ - 1 / 2 ≤ σ₂ := by linarith [hσ.2]
    calc
      (σ - 1 / 2) * (Real.log ‖z‖ - Real.log (1 + |y|)) ≤ (σ - 1 / 2) * Real.log σ₂ :=
        mul_le_mul_of_nonneg_left hlog_hi hσhalf_pos
      _ ≤ σ₂ * Real.log σ₂ := by nlinarith
  have harg_term := pi_mul_abs_div_two_sub_im_mul_arg_bounds (y := y) hσpos
  have hdiff_id :
      Real.log ‖Complex.Gamma z‖ - ((σ - 1 / 2) * Real.log (1 + |y|) - Real.pi * |y| / 2) =
        (Real.log ‖Complex.Gamma z‖ - ((σ - 1 / 2) * Real.log ‖z‖ - y * z.arg - σ +
          Real.log (2 * Real.pi) / 2)) +
        (σ - 1 / 2) * (Real.log ‖z‖ - Real.log (1 + |y|)) +
        (Real.pi * |y| / 2 - y * z.arg) - σ + Real.log (2 * Real.pi) / 2 := by
    ring
  have hGpos : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (hzre.symm ▸ hσpos))
  have hexp_main : Real.exp ((σ - 1 / 2) * Real.log (1 + |y|) - Real.pi * |y| / 2) =
      (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hy1_pos, mul_comm (Real.log _)]
  constructor
  · have hL : L + ((σ - 1 / 2) * Real.log (1 + |y|) - Real.pi * |y| / 2) ≤
        Real.log ‖Complex.Gamma z‖ := by
      dsimp only [L]
      linarith [hstir_bounds.1, hlog_term_lo, harg_term.1, hσ.2, hdiff_id]
    have hE := Real.exp_le_exp.mpr hL
    rwa [Real.exp_add, hexp_main, Real.exp_log hGpos, ← mul_assoc] at hE
  · have hU : Real.log ‖Complex.Gamma z‖ ≤
        U + ((σ - 1 / 2) * Real.log (1 + |y|) - Real.pi * |y| / 2) := by
      dsimp only [U]
      linarith [hstir_bounds.2, hlog_term_hi, harg_term.2, hσ.1, hσ.2, hdiff_id]
    have hE := Real.exp_le_exp.mpr hU
    rwa [Real.exp_add, hexp_main, Real.exp_log hGpos, ← mul_assoc] at hE

/-- Uniform two-sided Stirling bounds for `Complex.Gamma` on any closed vertical strip
`σ ∈ [σ₁, σ₂]` away from the real axis (`1 ≤ |y|`). -/
theorem exists_norm_Gamma_vertical_bounds_of_one_le_abs {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ y : ℝ, 1 ≤ |y| →
      c * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) ≤
        ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
  let N : ℕ := Nat.ceil (max (1 - σ₁) 0)
  have hN1 : 1 ≤ σ₁ + (N : ℝ) := by
    have hle : max (1 - σ₁) 0 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (1 - σ₁) 0]
  have hσ₂N : 1 ≤ σ₂ + (N : ℝ) := by linarith
  obtain ⟨c₀, C₀, hc₀, hC₀, hbound⟩ := exists_norm_Gamma_vertical_bounds_of_one_le hσ₂N
  let B : ℝ := max |σ₁| |σ₂| + (N : ℝ) + 1
  have hB1 : 1 ≤ B := by
    have : 0 ≤ max |σ₁| |σ₂| := le_trans (abs_nonneg σ₁) (le_max_left _ _)
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    dsimp only [B]
    linarith
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  refine ⟨c₀ / B ^ N, C₀ * (2 : ℝ) ^ N, by positivity, by positivity, fun σ hσmem y hy ↦ ?_⟩
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy; linarith
  have hz_ne : ∀ j < N, z + (j : ℂ) ≠ 0 := fun j _ h ↦ by
    have him : (z + (j : ℂ)).im = 0 := by simpa using congrArg Complex.im h
    have hy0 : y = 0 := by
      simpa [z] using him
    exact hy_ne hy0
  have hshift := congrArg norm (Gamma_add_nat hz_ne)
  rw [norm_mul, norm_prod] at hshift
  have hzN : z + (N : ℂ) = ((σ + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    simp only [z, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  rw [hzN] at hshift
  have hσN_mem : σ + (N : ℝ) ∈ Set.Icc (1 : ℝ) (σ₂ + (N : ℝ)) :=
    ⟨by linarith [hσmem.1], by linarith [hσmem.2]⟩
  have hbase := hbound (σ + (N : ℝ)) hσN_mem y
  have hy1_pos : 0 < 1 + |y| := by positivity
  have hrpow : (1 + |y|) ^ (σ + (N : ℝ) - 1 / 2) =
      (1 + |y|) ^ (σ - 1 / 2) * (1 + |y|) ^ N := by
    rw [show σ + (N : ℝ) - 1 / 2 = (σ - 1 / 2) + (N : ℝ) by ring,
      Real.rpow_add hy1_pos, Real.rpow_natCast]
  rw [hrpow] at hbase
  have hfac_lo : ∀ j ∈ Finset.range N, (1 / 2 : ℝ) * (1 + |y|) ≤ ‖z + (j : ℂ)‖ := fun j _ ↦ by
    have him : |y| ≤ ‖z + (j : ℂ)‖ := by
      simpa [z] using Complex.abs_im_le_norm (z + (j : ℂ))
    linarith
  have hfac_hi : ∀ j ∈ Finset.range N, ‖z + (j : ℂ)‖ ≤ B * (1 + |y|) := fun j hj ↦ by
    have hjle : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hσabs : |σ| ≤ max |σ₁| |σ₂| := by
      rw [abs_le]
      constructor
      · have := neg_abs_le σ₁
        have := le_max_left |σ₁| |σ₂|
        linarith [hσmem.1]
      · have := le_abs_self σ₂
        have := le_max_right |σ₁| |σ₂|
        linarith [hσmem.2]
    have htri : ‖z + (j : ℂ)‖ ≤ |σ + (j : ℝ)| + |y| := by
      have hEq : z + (j : ℂ) = ((σ + (j : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        simp only [z, Complex.ofReal_add, Complex.ofReal_natCast]
        ring
      rw [hEq]
      calc
        ‖((σ + (j : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤
            ‖((σ + (j : ℝ) : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ + (j : ℝ)| + |y| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one]
    have habs : |σ + (j : ℝ)| ≤ B := by
      calc
        |σ + (j : ℝ)| ≤ |σ| + |(j : ℝ)| := abs_add_le _ _
        _ = |σ| + (j : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
        _ ≤ B := by dsimp only [B]; linarith
    nlinarith [hB1, abs_nonneg y]
  set P : ℝ := ∏ j ∈ Finset.range N, ‖z + (j : ℂ)‖
  have hP_lo : (1 / 2 : ℝ) ^ N * (1 + |y|) ^ N ≤ P := by
    calc
      (1 / 2 : ℝ) ^ N * (1 + |y|) ^ N = ∏ _j ∈ Finset.range N, ((1 / 2 : ℝ) * (1 + |y|)) := by
        rw [Finset.prod_const, Finset.card_range, mul_pow]
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_lo
  have hP_hi : P ≤ B ^ N * (1 + |y|) ^ N := by
    calc
      P ≤ ∏ _j ∈ Finset.range N, (B * (1 + |y|)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac_hi
      _ = B ^ N * (1 + |y|) ^ N := by
        rw [Finset.prod_const, Finset.card_range, mul_pow]
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_lo
  have hG_eq : ‖Complex.Gamma z‖ = ‖Complex.Gamma (((σ + (N : ℝ) : ℝ) : ℂ) +
      (y : ℂ) * Complex.I)‖ / P := by
    rw [eq_div_iff hP_pos.ne', mul_comm, ← hshift]
  rw [hG_eq]
  constructor
  · rw [le_div_iff₀ hP_pos]
    calc
      c₀ / B ^ N * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) * P
          ≤ c₀ / B ^ N * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) *
              (B ^ N * (1 + |y|) ^ N) := by
            gcongr
      _ = c₀ * ((1 + |y|) ^ (σ - 1 / 2) * (1 + |y|) ^ N) * Real.exp (-(Real.pi * |y| / 2)) := by
            field_simp [hBpos.ne']
      _ ≤ ‖Complex.Gamma (((σ + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := hbase.1
  · rw [div_le_iff₀ hP_pos]
    calc
      ‖Complex.Gamma (((σ + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ C₀ * ((1 + |y|) ^ (σ - 1 / 2) * (1 + |y|) ^ N) *
              Real.exp (-(Real.pi * |y| / 2)) := hbase.2
      _ = C₀ * (2 : ℝ) ^ N * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) *
            ((1 / 2 : ℝ) ^ N * (1 + |y|) ^ N) := by
          have h2 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by
            rw [← mul_pow]; norm_num
          calc
            C₀ * ((1 + |y|) ^ (σ - 1 / 2) * (1 + |y|) ^ N) * Real.exp (-(Real.pi * |y| / 2))
                = C₀ * 1 * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) *
                    (1 + |y|) ^ N := by ring
            _ = C₀ * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) * (1 + |y|) ^ (σ - 1 / 2) *
                  Real.exp (-(Real.pi * |y| / 2)) * (1 + |y|) ^ N := by rw [h2]
            _ = _ := by ring
      _ ≤ C₀ * (2 : ℝ) ^ N * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) * P := by
          gcongr

private lemma continuousOn_norm_Gamma_prod {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ‖Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
      (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1) := by
  intro p hp
  have hre : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linarith [hp.1.1]
  have hG : ContinuousAt Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt
    have := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by
    fun_prop
  have hcomp : ContinuousAt (fun q : ℝ × ℝ ↦ Complex.Gamma ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) p :=
    hG.comp (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) hmap.continuousAt
  exact hcomp.norm.continuousWithinAt

/-- Uniform Stirling upper bound for `Complex.Gamma` over all `y : ℝ` on a closed vertical strip
`σ ∈ [σ₁, σ₂]` in the open right half-plane (`0 < σ₁`). -/
theorem exists_norm_Gamma_vertical_le_of_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ y : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
  obtain ⟨_, C₁, _, hC₁, hfar⟩ := exists_norm_Gamma_vertical_bounds_of_one_le_abs hσ
  let K : Set (ℝ × ℝ) := Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(σ₁, 0), ⟨le_rfl, hσ⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hK_comp.exists_isMaxOn hK_ne (continuousOn_norm_Gamma_prod hσ₁)
  let M : ℝ := max ‖Complex.Gamma ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I)‖ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₂ : ℝ := M * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (Real.pi / 2)
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun σ hσmem y ↦ ?_⟩
  by_cases hy : 1 ≤ |y|
  · calc
      ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ C₁ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) :=
            (hfar σ hσmem y hy).2
      _ ≤ max C₁ C₂ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
            gcongr
            exact le_max_left _ _
  · push Not at hy
    have hp_mem : (σ, y) ∈ K := ⟨hσmem, abs_le.mp hy.le⟩
    have hleM : ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M :=
      (hmax hp_mem).trans (le_max_left _ _)
    have h1y_ge : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
    have h1y_le : 1 + |y| ≤ 2 := by linarith
    have hrpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 + |y|) ^ (σ - 1 / 2) := by
      calc
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1y_le (by norm_num)
        _ ≤ (1 + |y|) ^ (σ - 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1y_ge (by linarith [hσmem.1])
    have hexp : Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(Real.pi * |y| / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have h2id : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hexpid : Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    calc
      ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := hleM
      _ = C₂ * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi / 2)) := by
          dsimp only [C₂]
          calc
            M = M * 1 * 1 := by ring
            _ = M * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
                  (Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2))) := by
                rw [h2id, hexpid]
            _ = _ := by ring
      _ ≤ C₂ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by gcongr
      _ ≤ max C₁ C₂ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
          gcongr
          exact le_max_right _ _

/-- Uniform Stirling lower bound for `Complex.Gamma` over all `y : ℝ` on a closed vertical strip
`σ ∈ [σ₁, σ₂]` in the open right half-plane (`0 < σ₁`). -/
theorem exists_norm_Gamma_vertical_lower_of_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ y : ℝ,
      c * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) ≤
        ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨c₁, _, hc₁, _, hfar⟩ := exists_norm_Gamma_vertical_bounds_of_one_le_abs hσ
  let K : Set (ℝ × ℝ) := Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(σ₁, 0), ⟨le_rfl, hσ⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne (continuousOn_norm_Gamma_prod hσ₁)
  let m : ℝ := ‖Complex.Gamma ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I)‖
  have hm_pos : 0 < m := by
    refine norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos ?_)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linarith [hp₀.1.1]
  let c₂ : ℝ := m / (2 : ℝ) ^ σ₂
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun σ hσmem y ↦ ?_⟩
  by_cases hy : 1 ≤ |y|
  · calc
      min c₁ c₂ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2))
          ≤ c₁ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
            gcongr
            exact min_le_left _ _
      _ ≤ ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := (hfar σ hσmem y hy).1
  · push Not at hy
    have hp_mem : (σ, y) ∈ K := ⟨hσmem, abs_le.mp hy.le⟩
    have hge_m : m ≤ ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := hmin hp_mem
    have h1y_ge : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
    have h1y_le : 1 + |y| ≤ 2 := by linarith
    have hrpow : (1 + |y|) ^ (σ - 1 / 2) ≤ (2 : ℝ) ^ σ₂ := by
      calc
        (1 + |y|) ^ (σ - 1 / 2) ≤ (1 + |y|) ^ σ₂ :=
          Real.rpow_le_rpow_of_exponent_le h1y_ge (by linarith [hσmem.2])
        _ ≤ (2 : ℝ) ^ σ₂ :=
          Real.rpow_le_rpow (by positivity) h1y_le (by linarith)
    have hexp : Real.exp (-(Real.pi * |y| / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ Real.pi * |y| / 2 := by positivity
      linarith
    calc
      min c₁ c₂ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2))
          ≤ c₂ * (1 + |y|) ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
            gcongr
            exact min_le_right _ _
      _ ≤ c₂ * (2 : ℝ) ^ σ₂ * 1 := by gcongr
      _ = m := by
          dsimp only [c₂]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ σ₂ := by positivity
          field_simp [h2pos.ne']
      _ ≤ ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := hge_m

/-- Uniform factorial-decay upper bound for `Complex.Gamma` along vertical lines in the left
half-plane `γ < 0` that remain at distance at least `δ` from every nonpositive integer. -/
theorem exists_norm_Gamma_neg_shift_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, γ < 0 → (∀ n : ℕ, δ ≤ |γ - -(n : ℝ)|) → ∀ y : ℝ,
      ‖Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-(Real.pi * |y| / 2)) /
          (δ * ((Nat.floor (-γ)).factorial : ℝ)) := by
  obtain ⟨C, hC, hpos⟩ := exists_norm_Gamma_vertical_le_of_pos hδ (by linarith : δ ≤ 1)
  refine ⟨C, hC, fun γ hγ hsep y ↦ ?_⟩
  let k : ℕ := Nat.floor (-γ)
  let N : ℕ := k + 1
  have hk_le : (k : ℝ) ≤ -γ := Nat.floor_le (by linarith)
  have hlt_N : -γ < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (-γ)
  let α : ℝ := γ + (N : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_le_one : α ≤ 1 := by
    dsimp only [α, N]
    push_cast
    linarith
  have hδ_le_α : δ ≤ α := by
    have h1 := hsep N
    have h2 : γ - -(N : ℝ) = α := by dsimp only [α]; ring
    rw [h2, abs_of_pos hα_pos] at h1
    exact h1
  have hδ_le_sub : δ ≤ 1 - α := by
    have h1 := hsep k
    have h2 : -(γ - -(k : ℝ)) = 1 - α := by
      dsimp only [α, N]
      push_cast
      ring
    rw [← abs_neg, h2, abs_of_nonneg (by linarith)] at h1
    exact h1
  set z : ℂ := (γ : ℂ) + (y : ℂ) * Complex.I
  have hfac_ge : ∀ j < N, ((k - j : ℕ) : ℝ) + δ ≤ ‖z + (j : ℂ)‖ := fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
    have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
    have hre : (z + (j : ℂ)).re = γ + (j : ℝ) := by simp [z]
    have hneg : -(γ + (j : ℝ)) = ((k - j : ℕ) : ℝ) + (1 - α) := by
      rw [hcast]
      dsimp only [α, N]
      push_cast
      ring
    calc
      ((k - j : ℕ) : ℝ) + δ ≤ ((k - j : ℕ) : ℝ) + (1 - α) := by linarith
      _ = -(γ + (j : ℝ)) := hneg.symm
      _ ≤ |γ + (j : ℝ)| := neg_le_abs _
      _ = |(z + (j : ℂ)).re| := by rw [hre]
      _ ≤ ‖z + (j : ℂ)‖ := Complex.abs_re_le_norm _
  have hz_ne : ∀ j < N, z + (j : ℂ) ≠ 0 := fun j hj h ↦ by
    have := hfac_ge j hj
    rw [h, norm_zero] at this
    have : (0 : ℝ) ≤ (k - j : ℕ) := Nat.cast_nonneg _
    linarith
  have hshift := congrArg norm (Gamma_add_nat hz_ne)
  rw [norm_mul, norm_prod] at hshift
  have hzN : z + (N : ℂ) = (α : ℂ) + (y : ℂ) * Complex.I := by
    simp only [z, α, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  rw [hzN] at hshift
  set P : ℝ := ∏ j ∈ Finset.range N, ‖z + (j : ℂ)‖
  have hP_ge : δ * (k.factorial : ℝ) ≤ P := by
    have hsplit : P = (∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖) * ‖z + (k : ℂ)‖ := by
      dsimp only [P, N]
      rw [Finset.prod_range_succ]
    rw [hsplit, mul_comm δ]
    have h1 : (k.factorial : ℝ) ≤ ∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖ := by
      rw [← prod_range_sub_eq_factorial k]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j hj ↦ ?_
      have hjN : j < N := Nat.lt_succ_of_lt (Finset.mem_range.mp hj)
      linarith [hfac_ge j hjN]
    have h2 : δ ≤ ‖z + (k : ℂ)‖ := by
      have := hfac_ge k (Nat.lt_succ_self k)
      simpa using this
    exact mul_le_mul h1 h2 hδ.le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hden_pos : 0 < δ * (k.factorial : ℝ) := by
    have : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have hG_alpha := hpos α ⟨hδ_le_α, hα_le_one⟩ y
  have h1y_ge : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hrpow : (1 + |y|) ^ (α - 1 / 2) ≤ (1 + |y|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1y_ge (by linarith)
  have hG_top : ‖Complex.Gamma ((α : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C * (1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-(Real.pi * |y| / 2)) := by
    refine hG_alpha.trans ?_
    gcongr
  rw [le_div_iff₀ hden_pos]
  calc
    ‖Complex.Gamma z‖ * (δ * (k.factorial : ℝ)) ≤ ‖Complex.Gamma z‖ * P := by gcongr
    _ = ‖Complex.Gamma ((α : ℂ) + (y : ℂ) * Complex.I)‖ := by rw [mul_comm, ← hshift]
    _ ≤ C * (1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-(Real.pi * |y| / 2)) := hG_top

/-! ### Section 2: Rectangle Integral of `(z - p)⁻¹` and Vertical-Line Contour Shifts -/

/-- The counterclockwise rectangular boundary integral of `(z - p)⁻¹` around a point `p` strictly
inside `(a, b) × (c, d)` equals `2πi`. -/
theorem integral_boundary_rect_inv_sub {a b c d : ℝ} (hab : a < b) (hcd : c < d) {p : ℂ}
    (hp_re : p.re ∈ Set.Ioo a b) (hp_im : p.im ∈ Set.Ioo c d) :
    (∫ x in a..b, (((x : ℂ) + (c : ℂ) * Complex.I) - p)⁻¹) -
      (∫ x in a..b, (((x : ℂ) + (d : ℂ) * Complex.I) - p)⁻¹) +
      Complex.I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹) -
      Complex.I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  set z : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
  set w : ℂ := (b : ℂ) + (d : ℂ) * Complex.I
  have hzre : z.re = a := by simp [z]
  have hzim : z.im = c := by simp [z]
  have hwre : w.re = b := by simp [w]
  have hwim : w.im = d := by simp [w]
  have hp_ioo : p ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := by
    rw [hzre, hwre, hzim, hwim]
    exact ⟨hp_re, hp_im⟩
  have hp_not_fr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint : p ∈ interior (Complex.Rectangle z w) := by
      rw [Complex.interior_rectangle (by rw [hzre, hwre]; exact hab.le)
        (by rw [hzim, hwim]; exact hcd.le)]
      exact hp_ioo
    exact disjoint_left.1 disjoint_interior_frontier hint
  have h_avoid : ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ p := fun t _ h ↦
    hp_not_fr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hpw := Complex.isPiecewiseC1On_rectBoundary z w
  have hint : IntervalIntegrable
      (fun t ↦ (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t)
      volume 0 4 :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hpw.continuousOn h_avoid
      hpw.intervalIntegrable_deriv
  have hwind1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one hp_ioo
  have hwind2 := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    hpw.continuousOn h_avoid hint
  rw [hwind1] at hwind2
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcontour : ∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) t • (Complex.rectBoundary z w t - p)⁻¹ =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hmul := congrArg (fun u : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) * u) hwind2.symm
    simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ h2piI, one_mul] at hmul
    rw [← hmul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp [smul_eq_mul, mul_comm]
  have hcont : ContinuousOn (fun s : ℂ ↦ (s - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
      sub_ne_zero.mpr fun h ↦ hp_not_fr ((show s = p from h) ▸ hs)
  have hrect := Complex.integral_rectBoundary hcont
  rw [hzre, hwre, hzim, hwim] at hrect
  simpa only [smul_eq_mul] using hrect.symm.trans hcontour

private lemma tendsto_horizontal_integral_zero {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {f : ℂ → ℂ}
    (hf_vanish : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Set.Icc c₁ c₂, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε) :
    Tendsto (fun T : ℝ ↦
        (∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (c₂ - c₁ + 1))
  have hden : 0 < 2 * (c₂ - c₁ + 1) := by linarith
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨T₀, hT₀⟩ := hf_vanish δ hδ
  refine ⟨max T₀ 0, fun T hT ↦ ?_⟩
  have hT_nonneg : 0 ≤ T := le_trans (le_max_right _ _) hT
  have hT_ge : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hbot : ‖∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ δ * |c₂ - c₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le hc] at hx
    exact hT₀ x ⟨hx.1.le, hx.2⟩ (-T) (by rw [abs_neg, abs_of_nonneg hT_nonneg]; exact hT_ge)
  have htop : ‖∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤ δ * |c₂ - c₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le hc] at hx
    exact hT₀ x ⟨hx.1.le, hx.2⟩ T (by rw [abs_of_nonneg hT_nonneg]; exact hT_ge)
  rw [dist_zero_right]
  have habs : |c₂ - c₁| = c₂ - c₁ := abs_of_nonneg (sub_nonneg.mpr hc)
  have hlt : 2 * (δ * (c₂ - c₁)) < ε := by
    have h1 : c₂ - c₁ < c₂ - c₁ + 1 := by linarith
    have h2 : 2 * (δ * (c₂ - c₁ + 1)) = ε := by
      dsimp only [δ]
      field_simp [hden.ne']
    nlinarith
  calc
    ‖(∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I))‖
        ≤ ‖∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
            ‖∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ δ * |c₂ - c₁| + δ * |c₂ - c₁| := add_le_add hbot htop
    _ = 2 * (δ * (c₂ - c₁)) := by rw [habs]; ring
    _ < ε := hlt

/-- Vertical-line Cauchy shift: if `f` is complex differentiable on the closed vertical strip
`c₁ ≤ Re z ≤ c₂`, integrable on both boundary lines, and vanishes uniformly on the strip as
`|Im z| → ∞`, then its vertical integrals along `Re z = c₁` and `Re z = c₂` coincide. -/
theorem integral_vertical_eq_of_differentiableOn {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | z.re ∈ Set.Icc c₁ c₂})
    (hf_int1 : Integrable (fun y : ℝ ↦ f ((c₁ : ℂ) + (y : ℂ) * Complex.I)))
    (hf_int2 : Integrable (fun y : ℝ ↦ f ((c₂ : ℂ) + (y : ℂ) * Complex.I)))
    (hf_vanish : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Set.Icc c₁ c₂, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε) :
    (∫ y : ℝ, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, f ((c₂ : ℂ) + (y : ℂ) * Complex.I) := by
  have hrect : ∀ T : ℝ,
      (∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := fun T ↦ by
    set z : ℂ := (c₁ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set w : ℂ := (c₂ : ℂ) + (T : ℂ) * Complex.I
    have hzre : z.re = c₁ := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = c₂ := by simp [w]
    have hwim : w.im = T := by simp [w]
    have hsub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ {s : ℂ | s.re ∈ Set.Icc c₁ c₂} := by
      intro s hs
      rw [hzre, hwre, Set.uIcc_of_le hc] at hs
      exact hs.1
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w
      (hf_diff.mono hsub)
    rw [hzre, hwre, hzim, hwim] at h0
    simpa only [smul_eq_mul] using h0
  have hhoriz := tendsto_horizontal_integral_zero hc hf_vanish
  have hv1 : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f ((c₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((c₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hf_int1 tendsto_neg_atTop_atBot tendsto_id
  have hv2 : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f ((c₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((c₂ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hf_int2 tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hhoriz.add (hv2.const_mul Complex.I)).sub (hv1.const_mul Complex.I))
  have hzero : Tendsto (fun T : ℝ ↦
      (∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun T ↦ (hrect T).symm
  have heq := tendsto_nhds_unique hlim hzero
  rw [zero_add, ← mul_sub] at heq
  have hsub0 : (∫ y : ℝ, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp heq).resolve_left Complex.I_ne_zero
  exact (sub_eq_zero.mp hsub0).symm

private lemma differentiableOn_sub_pole_sum_ext {c₁ c₂ : ℝ} {P : Finset ℂ} {res f : ℂ → ℂ}
    (hP_strip : ∀ p ∈ P, p.re ∈ Set.Ioo c₁ c₂)
    (hf_diff : DifferentiableOn ℂ f ({z : ℂ | z.re ∈ Set.Icc c₁ c₂} \ (P : Set ℂ)))
    (hf_res : ∀ p ∈ P, Tendsto (fun z : ℂ ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 (res p))) :
    ∃ gExt : ℂ → ℂ, DifferentiableOn ℂ gExt {z : ℂ | z.re ∈ Set.Icc c₁ c₂} ∧
      ∀ z, z ∉ P → gExt z = f z - ∑ p ∈ P, res p * (z - p)⁻¹ := by
  classical
  let S : Set ℂ := {z : ℂ | z.re ∈ Set.Icc c₁ c₂}
  let g : ℂ → ℂ := fun z ↦ f z - ∑ p ∈ P, res p * (z - p)⁻¹
  let gExt : ℂ → ℂ := fun z ↦ if z ∈ P then limUnder (𝓝[≠] z) g else g z
  have hg_diff : DifferentiableOn ℂ g (S \ (P : Set ℂ)) := by
    refine hf_diff.sub ?_
    refine DifferentiableOn.fun_sum fun p hp ↦ ?_
    refine (differentiableOn_const (res p)).mul ?_
    refine (differentiableOn_id.sub_const p).inv fun z hz ↦ ?_
    exact sub_ne_zero.mpr fun h ↦ hz.2 (by dsimp at h; rw [h]; exact hp)
  refine ⟨gExt, fun z hz ↦ ?_, fun z hz ↦ ite_eq_right (fun h ↦ absurd h hz)⟩
  by_cases hzP : z ∈ P
  · let U : Set ℂ := (Complex.re ⁻¹' Set.Ioo c₁ c₂) \ ((P.erase z : Finset ℂ) : Set ℂ)
    have hU_open : IsOpen U :=
      (isOpen_Ioo.preimage Complex.continuous_re).sdiff (Finset.finite_toSet _).isClosed
    have hzU : z ∈ U := ⟨hP_strip z hzP, by simp⟩
    have hU_nhds : U ∈ 𝓝 z := hU_open.mem_nhds hzU
    have hU_sub : U \ {z} ⊆ S \ (P : Set ℂ) := fun w hw ↦ by
      refine ⟨Set.Ioo_subset_Icc_self hw.1.1, fun hwP ↦ ?_⟩
      exact hw.1.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw.2, hwP⟩))
    have hmul_zero : Tendsto (fun w : ℂ ↦ (w - z) * g w) (𝓝[≠] z) (𝓝 0) := by
      have hsum_cont : ContinuousAt
          (fun w : ℂ ↦ ∑ q ∈ P.erase z, (w - z) * (res q * (w - q)⁻¹)) z := by
        have hsum_on : ContinuousOn
            (fun w : ℂ ↦ ∑ q ∈ P.erase z, (w - z) * (res q * (w - q)⁻¹)) U := by
          refine continuousOn_finsetSum (P.erase z) fun q hq ↦ ?_
          exact (continuousOn_id.sub continuousOn_const).mul <| continuousOn_const.mul <|
            (continuousOn_id.sub continuousOn_const).inv₀ fun w hw ↦
              sub_ne_zero.mpr fun h ↦ hw.2 (Finset.mem_coe.mpr (by dsimp at h; rwa [h]))
        exact hsum_on.continuousAt hU_nhds
      have hsum_zero : Tendsto
          (fun w : ℂ ↦ ∑ q ∈ P.erase z, (w - z) * (res q * (w - q)⁻¹)) (𝓝[≠] z) (𝓝 0) := by
        have hval : (∑ q ∈ P.erase z, (z - z) * (res q * (z - q)⁻¹)) = 0 := by simp
        rw [← hval]
        exact hsum_cont.tendsto.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun w : ℂ ↦ ((w - z) * f w - res z) -
          ∑ q ∈ P.erase z, (w - z) * (res q * (w - q)⁻¹)) (𝓝[≠] z) (𝓝 0) := by
        simpa using ((hf_res z hzP).sub_const (res z)).sub hsum_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw
      dsimp only [g]
      rw [mul_sub, Finset.mul_sum, ← Finset.add_sum_erase _ _ hzP]
      have hcancel : (w - z) * (res z * (w - z)⁻¹) = res z := by
        field_simp [hwz]
      rw [hcancel]
      ring
    have hsub_zero : Tendsto (fun w : ℂ ↦ (w - z) * (g w - g z)) (𝓝[≠] z) (𝓝 0) := by
      have hgz : Tendsto (fun w : ℂ ↦ (w - z) * g z) (𝓝[≠] z) (𝓝 0) := by
        have hcont : ContinuousAt (fun w : ℂ ↦ (w - z) * g z) z :=
          (continuousAt_id.sub continuousAt_const).mul continuousAt_const
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa [mul_sub] using hmul_zero.sub hgz
    have ho : (fun w : ℂ ↦ g w - g z) =o[𝓝[≠] z] fun w : ℂ ↦ (w - z)⁻¹ := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · refine hsub_zero.congr fun w ↦ ?_
        rw [div_inv_eq_mul, mul_comm]
      · filter_upwards [self_mem_nhdsWithin] with w hw hinv
        exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hw)
    have hupd : DifferentiableOn ℂ (Function.update g z (limUnder (𝓝[≠] z) g)) U :=
      Complex.differentiableOn_update_limUnder_of_isLittleO hU_nhds (hg_diff.mono hU_sub) ho
    have hEqOn : gExt =ᶠ[𝓝 z] Function.update g z (limUnder (𝓝[≠] z) g) := by
      filter_upwards [hU_nhds] with w hw
      by_cases hwz : w = z
      · subst hwz
        simp [gExt, hzP]
      · have hwP : w ∉ P := fun h ↦ hw.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, h⟩))
        simp [gExt, hwP, Function.update_of_ne hwz]
    exact (hEqOn.differentiableAt_iff.mpr (hupd.differentiableAt hU_nhds)).differentiableWithinAt
  · have hcompl : (P : Set ℂ)ᶜ ∈ 𝓝 z :=
      (Finset.finite_toSet P).isClosed.isOpen_compl.mem_nhds hzP
    have hmem : S \ (P : Set ℂ) ∈ 𝓝[S] z := by
      rw [Set.sdiff_eq]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hcompl)
    have hEq : gExt =ᶠ[𝓝[S] z] g := by
      filter_upwards [nhdsWithin_le_nhds hcompl] with w hw
      have hwP : w ∉ P := hw
      exact ite_eq_right (fun h ↦ absurd h hwP)
    have hgz : DifferentiableWithinAt ℂ g S z :=
      (hg_diff z ⟨hz, hzP⟩).mono_of_mem_nhdsWithin hmem
    exact hgz.congr_of_eventuallyEq hEq (ite_eq_right (fun h ↦ absurd h hzP))

private lemma intervalIntegral_sub_pole_sum {P : Finset ℂ} {res f gExt : ℂ → ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} {S : Set ℂ} (hγ_cont : Continuous γ) (hf_cont : ContinuousOn f (S \ (P : Set ℂ)))
    (hγ_mem : ∀ t ∈ Set.uIcc a b, γ t ∈ S) (hγ_notP : ∀ t ∈ Set.uIcc a b, γ t ∉ P)
    (hgExt_eq : ∀ z, z ∉ P → gExt z = f z - ∑ p ∈ P, res p * (z - p)⁻¹) :
    (∫ t in a..b, gExt (γ t)) =
      (∫ t in a..b, f (γ t)) - ∑ p ∈ P, res p * ∫ t in a..b, (γ t - p)⁻¹ := by
  have h1 : (∫ t in a..b, gExt (γ t)) =
      ∫ t in a..b, (f (γ t) - ∑ p ∈ P, res p * (γ t - p)⁻¹) :=
    intervalIntegral.integral_congr fun t ht ↦ hgExt_eq (γ t) (hγ_notP t ht)
  rw [h1]
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ f (γ t)) volume a b :=
    (hf_cont.comp hγ_cont.continuousOn fun t ht ↦ ⟨hγ_mem t ht, hγ_notP t ht⟩).intervalIntegrable
  have hp_cont : ∀ p ∈ P,
      ContinuousOn (fun t : ℝ ↦ res p * (γ t - p)⁻¹) (Set.uIcc a b) := fun p hp ↦
    continuousOn_const.mul <| (hγ_cont.continuousOn.sub continuousOn_const).inv₀ fun t ht ↦
      sub_ne_zero.mpr fun h ↦ hγ_notP t ht ((show γ t = p from h) ▸ hp)
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ p ∈ P, res p * (γ t - p)⁻¹) volume a b :=
    (continuousOn_finsetSum P hp_cont).intervalIntegrable
  have hp_int : ∀ p ∈ P, IntervalIntegrable
      (fun t : ℝ ↦ res p * (γ t - p)⁻¹) volume a b := fun p hp ↦
    (hp_cont p hp).intervalIntegrable
  rw [intervalIntegral.integral_sub hf_int hsum_int,
    intervalIntegral.integral_finsetSum hp_int]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _

/-- Vertical-line residue shift: if `f` is complex differentiable on the closed vertical strip
`c₁ ≤ Re z ≤ c₂` away from a finite set `P` of interior simple poles with residues `res p`,
integrable on both boundary lines, and vanishes uniformly on the strip as `|Im z| → ∞`, then
`(2π)⁻¹ (∫_{Re=c₂} f - ∫_{Re=c₁} f) = ∑ p ∈ P, res p`. -/
theorem integral_vertical_sub_eq_two_pi_mul_sum_residues {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {P : Finset ℂ} {res : ℂ → ℂ} {f : ℂ → ℂ}
    (hP_strip : ∀ p ∈ P, p.re ∈ Set.Ioo c₁ c₂)
    (hf_diff : DifferentiableOn ℂ f ({z : ℂ | z.re ∈ Set.Icc c₁ c₂} \ (P : Set ℂ)))
    (hf_res : ∀ p ∈ P, Tendsto (fun z : ℂ ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 (res p)))
    (hf_int1 : Integrable (fun y : ℝ ↦ f ((c₁ : ℂ) + (y : ℂ) * Complex.I)))
    (hf_int2 : Integrable (fun y : ℝ ↦ f ((c₂ : ℂ) + (y : ℂ) * Complex.I)))
    (hf_vanish : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Set.Icc c₁ c₂, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ y : ℝ, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y : ℝ, f ((c₁ : ℂ) + (y : ℂ) * Complex.I))) =
      ∑ p ∈ P, res p := by
  let S : Set ℂ := {z : ℂ | z.re ∈ Set.Icc c₁ c₂}
  obtain ⟨gExt, hgExt_diff, hgExt_eq⟩ := differentiableOn_sub_pole_sum_ext hP_strip hf_diff hf_res
  let T₁ : ℝ := 1 + ∑ p ∈ P, |p.im|
  have hT₁_pos : 0 < T₁ := by
    have : 0 ≤ ∑ p ∈ P, |p.im| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [T₁]
    linarith
  have hrect_f : ∀ T : ℝ, T₁ ≤ T →
      (∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ P, res p := fun T hT ↦ by
    have hT_pos : 0 < T := lt_of_lt_of_le hT₁_pos hT
    have hP_im : ∀ p ∈ P, p.im ∈ Set.Ioo (-T) T := fun p hp ↦ by
      have hle : |p.im| ≤ ∑ q ∈ P, |q.im| :=
        Finset.single_le_sum (f := fun q : ℂ ↦ |q.im|) (fun _ _ ↦ abs_nonneg _) hp
      have hlt : |p.im| < T := by dsimp only [T₁] at hT; linarith
      exact abs_lt.mp hlt
    set z : ℂ := (c₁ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set w : ℂ := (c₂ : ℂ) + (T : ℂ) * Complex.I
    have hzre : z.re = c₁ := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = c₂ := by simp [w]
    have hwim : w.im = T := by simp [w]
    have hsub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ S := fun s hs ↦ by
      rw [hzre, hwre, Set.uIcc_of_le hc.le] at hs
      exact hs.1
    have hgExt0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn gExt z w
      (hgExt_diff.mono hsub)
    rw [hzre, hwre, hzim, hwim] at hgExt0
    simp only [smul_eq_mul] at hgExt0
    have hbot_eq := intervalIntegral_sub_pole_sum (γ := fun x : ℝ ↦ (x : ℂ) +
        ((-T : ℝ) : ℂ) * Complex.I) (a := c₁) (b := c₂) (S := S) (by fun_prop) hf_diff.continuousOn
      (fun x hx ↦ by rw [Set.uIcc_of_le hc.le] at hx; simpa [S] using hx)
      (fun x _ hmem ↦ by have := (hP_im _ hmem).1; simp at this) hgExt_eq
    have htop_eq := intervalIntegral_sub_pole_sum (γ := fun x : ℝ ↦ (x : ℂ) +
        (T : ℂ) * Complex.I) (a := c₁) (b := c₂) (S := S) (by fun_prop) hf_diff.continuousOn
      (fun x hx ↦ by rw [Set.uIcc_of_le hc.le] at hx; simpa [S] using hx)
      (fun x _ hmem ↦ by have := (hP_im _ hmem).2; simp at this) hgExt_eq
    have hright_eq := intervalIntegral_sub_pole_sum (γ := fun y : ℝ ↦ (c₂ : ℂ) +
        (y : ℂ) * Complex.I) (a := -T) (b := T) (S := S) (by fun_prop) hf_diff.continuousOn
      (fun y _ ↦ by simp [S, hc.le])
      (fun y _ hmem ↦ by have := (hP_strip _ hmem).2; simp at this) hgExt_eq
    have hleft_eq := intervalIntegral_sub_pole_sum (γ := fun y : ℝ ↦ (c₁ : ℂ) +
        (y : ℂ) * Complex.I) (a := -T) (b := T) (S := S) (by fun_prop) hf_diff.continuousOn
      (fun y _ ↦ by simp [S, hc.le])
      (fun y _ hmem ↦ by have := (hP_strip _ hmem).1; simp at this) hgExt_eq
    have hpoles :
        (∑ p ∈ P, res p * ∫ x in c₁..c₂, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - p)⁻¹) -
          (∑ p ∈ P, res p * ∫ x in c₁..c₂, (((x : ℂ) + (T : ℂ) * Complex.I) - p)⁻¹) +
          Complex.I * (∑ p ∈ P, res p * ∫ y in (-T)..T, (((c₂ : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹) -
          Complex.I * (∑ p ∈ P, res p * ∫ y in (-T)..T, (((c₁ : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹) =
        2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ P, res p := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hinv := integral_boundary_rect_inv_sub hc (by linarith : -T < T)
        (hP_strip p hp) (hP_im p hp)
      calc
        res p * (∫ x in c₁..c₂, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - p)⁻¹) -
            res p * (∫ x in c₁..c₂, (((x : ℂ) + (T : ℂ) * Complex.I) - p)⁻¹) +
            Complex.I * (res p * ∫ y in (-T)..T, (((c₂ : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹) -
            Complex.I * (res p * ∫ y in (-T)..T, (((c₁ : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹)
            = res p * ((∫ x in c₁..c₂, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - p)⁻¹) -
                (∫ x in c₁..c₂, (((x : ℂ) + (T : ℂ) * Complex.I) - p)⁻¹) +
                Complex.I * (∫ y in (-T)..T, (((c₂ : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹) -
                Complex.I * (∫ y in (-T)..T, (((c₁ : ℂ) + (y : ℂ) * Complex.I) - p)⁻¹)) := by
              ring
        _ = res p * (2 * (Real.pi : ℂ) * Complex.I) := by rw [hinv]
        _ = 2 * (Real.pi : ℂ) * Complex.I * res p := by ring
    rw [hbot_eq, htop_eq, hright_eq, hleft_eq] at hgExt0
    linear_combination hgExt0 + hpoles
  have hhoriz := tendsto_horizontal_integral_zero hc.le hf_vanish
  have hv1 : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f ((c₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((c₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hf_int1 tendsto_neg_atTop_atBot tendsto_id
  have hv2 : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f ((c₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((c₂ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hf_int2 tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hhoriz.add (hv2.const_mul Complex.I)).sub (hv1.const_mul Complex.I))
  have hconst : Tendsto (fun T : ℝ ↦
      (∫ x in c₁..c₂, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in c₁..c₂, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ P, res p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop T₁] with T hT
    exact (hrect_f T hT).symm
  have heq := tendsto_nhds_unique hlim hconst
  rw [zero_add, ← mul_sub] at heq
  have hdiff : (∫ y : ℝ, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * ∑ p ∈ P, res p := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      Complex.I * ((∫ y : ℝ, f ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y : ℝ, f ((c₁ : ℂ) + (y : ℂ) * Complex.I)))
          = 2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ P, res p := heq
      _ = Complex.I * (((2 * Real.pi : ℝ) : ℂ) * ∑ p ∈ P, res p) := by push_cast; ring
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [hdiff, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

end Papers.arxiv_2312_03261
