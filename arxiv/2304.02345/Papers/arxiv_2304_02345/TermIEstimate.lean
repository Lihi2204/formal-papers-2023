module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.AsymptoticsRho
public import Papers.arxiv_2304_02345.Defs
public import Papers.arxiv_2304_02345.JensenTrig
public import Papers.arxiv_2304_02345.TaylorWeight

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Estimate of Term `I` (`arxiv-2304.02345`)

Formalization of the polar-coordinate weight bridge, the asymptotic expansion of
`(a(c₄ + θ) - 1) ρ(√a(c₄ + θ))` near `c₄`, and the quadratic lower bound `m(θ) ≥ 30 ‖θ‖²` for
the term-`I` multiplier on the hyperplane `H = {θ ∈ ℝ³ | θ₀ + θ₁ + θ₂ = 0}` from Lars Becker,
*Sharp Fourier extension for functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Polar-coordinate weight bridges**:
  - `Papers.arxiv_2304_02345.weightA_center4_add_polarTheta_sub_one`,
    `Papers.arxiv_2304_02345.weightA_center4_add_polarTheta_sub_one_eq`,
    `Papers.arxiv_2304_02345.weightA_center2_add_polarTheta_sub_one`,
    `Papers.arxiv_2304_02345.weightA_center3_add_polarTheta_sub_one`.
- **Asymptotic expansion near `c₄`**:
  - `Papers.arxiv_2304_02345.auxilliary3`: quantitative error bound
    `-180 s⁴ log s + 71 s⁴` for `(a(c₄ + θ(s, α)) - 1) ρ(√a(c₄ + θ(s, α)))` on `0 ≤ s ≤ 1 / 20`.
- **Multiplier `m(θ)` and quadratic lower bound**:
  - `Papers.arxiv_2304_02345.multiplierM`, `Papers.arxiv_2304_02345.multiplierM_def`,
    `Papers.arxiv_2304_02345.multiplierM_zero`,
    `Papers.arxiv_2304_02345.multiplierM_cyclicShift3`.
  - `Papers.arxiv_2304_02345.multiplierM_polarTheta_ge`: polar lower bound
    `30 s² ≤ multiplierM (polarTheta s α)` for `0 ≤ s ≤ 1 / 20`.
  - `Papers.arxiv_2304_02345.exists_polarTheta_of_mem_hyperplaneH`: polar representation of every
    vector in `hyperplaneH`.
  - `Papers.arxiv_2304_02345.multiplierM_ge_thirty_norm_sq`,
    `Papers.arxiv_2304_02345.multiplierM_ge_thirty_norm_sq_ball`: lower bound
    `30 ‖θ‖² ≤ multiplierM θ` on the ball of radius `1 / 20` in `hyperplaneH`.

## Source correspondence

In `main.tex`:
- Section 4, equation `\eqref{mdef}` (line 344): `Papers.arxiv_2304_02345.multiplierM`.
- Section 4, Lemma `\label{lem I est}` (lines 320–397):
  `Papers.arxiv_2304_02345.multiplierM_polarTheta_ge`,
  `Papers.arxiv_2304_02345.exists_polarTheta_of_mem_hyperplaneH`,
  `Papers.arxiv_2304_02345.multiplierM_ge_thirty_norm_sq`,
  `Papers.arxiv_2304_02345.multiplierM_ge_thirty_norm_sq_ball`.
- Section 5, Lemma `\label{auxilliary3}` (lines 767–825):
  `Papers.arxiv_2304_02345.auxilliary3`.

## Formalization Notes

In `main.tex` (proof of Lemma `\label{auxilliary3}`, line 795),
the intermediate inequality `|x² - 1| ≤ 2 s²` fails near `α = π / 2`, where
`3 sin² α - cos² α = 3` yields `x² - 1 ≈ 3 s²`. Splitting by the sign of `3 sin² α - cos² α`
(using the sharper `r > 1` estimate `asymptotics_rhoFormula_gt_one` with constants `14, 9` when
`3 sin² α - cos² α > 0`, and using `|3 sin² α - cos² α| ≤ 1` when `3 sin² α - cos² α < 0`)
proves the exact stated bound `-180 s⁴ log s + 71 s⁴`.
-/

@[expose] public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2304_02345

/-! ### 1. Polar-Coordinate Weight Bridges -/

/-- Bridge identifying `weightA (center4 + polarTheta s α) - 1` with `weightC4SubOne s α`. -/
theorem weightA_center4_add_polarTheta_sub_one (s α : ℝ) :
    weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1 = weightC4SubOne s α := by
  rw [weightA_center4_add, weightC4SubOne_def, polarTheta_diff_01, polarTheta_diff_12,
    show polarTheta s α 0 - polarTheta s α 2 = -(polarTheta s α 2 - polarTheta s α 0) by ring,
    Real.cos_neg, polarTheta_diff_20]
  ring

/-- Exact Taylor factorization of `weightA (center4 + polarTheta s α) - 1` in polar coordinates. -/
theorem weightA_center4_add_polarTheta_sub_one_eq (s α : ℝ) :
    weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1 =
      s ^ 2 * angularTrig α * (1 + psiTaylor s α) := by
  rw [weightA_center4_add_polarTheta_sub_one, weightC4SubOne_eq, angularTrig_def]

/-- Bridge identifying `weightA (center2 + polarTheta s α) - 1` with the `4π / 3`-shifted
`weightC4SubOne`. -/
theorem weightA_center2_add_polarTheta_sub_one (s α : ℝ) :
    weightA ((center2 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1 =
      weightC4SubOne s (α + 4 * Real.pi / 3) := by
  rw [weightA_center2_add_polarTheta, weightA_center4_add_polarTheta_sub_one]

/-- Bridge identifying `weightA (center3 + polarTheta s α) - 1` with the `2π / 3`-shifted
`weightC4SubOne`. -/
theorem weightA_center3_add_polarTheta_sub_one (s α : ℝ) :
    weightA ((center3 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1 =
      weightC4SubOne s (α + 2 * Real.pi / 3) := by
  rw [weightA_center3_add_polarTheta, weightA_center4_add_polarTheta_sub_one]

/-! ### 2. Asymptotic Expansion Near `c₄` (`auxilliary3`) -/

private lemma log_twenty_gt : (297 / 100 : ℝ) < Real.log 20 := by
  have h20 : Real.log 20 = 4 * Real.log 2 - Real.log (4 / 5) := by
    rw [show (20 : ℝ) = (2 : ℝ) ^ (4 : ℕ) / (4 / 5) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h45 : Real.log (4 / 5) ≤ -(1 / 5) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  linarith [Real.log_two_gt_d9]

private lemma log_three_le : Real.log 3 ≤ 6 / 5 := by
  have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h32 : Real.log (3 / 2) ≤ 1 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  linarith [Real.log_two_lt_d9]

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 100) :
    |Real.log (1 + u)| ≤ (100 / 99) * |u| := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  have hpos : 0 < 1 + u := by linarith
  have hge : 99 / 100 ≤ 1 + u := by linarith
  rw [abs_le]
  constructor
  · have hinv : -Real.log (1 + u) ≤ (1 + u)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have hfrac : (1 + u)⁻¹ - 1 = -u / (1 + u) := by
      field_simp
      ring
    rw [hfrac] at hinv
    have hbound : -u / (1 + u) ≤ (100 / 99) * |u| := by
      rw [div_le_iff₀ hpos]
      have hneg : -u ≤ |u| := neg_le_abs u
      nlinarith [abs_nonneg u]
    linarith
  · have hup : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    linarith [le_abs_self u, abs_nonneg u]

private lemma neg_mul_log_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1 / 3) :
    -u * Real.log u ≤ -v * Real.log v := by
  have hv0 : 0 < v := lt_of_lt_of_le hu huv
  have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu)
  rw [Real.log_div hv0.ne' hu.ne'] at h1
  have h2 : u * (Real.log v - Real.log u) ≤ v - u := by
    have hm := mul_le_mul_of_nonneg_left h1 hu.le
    have hid : u * (v / u - 1) = v - u := by
      field_simp
    linarith
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlogv : Real.log v ≤ -1 := by
    have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos 1) hexp.le
    have hv_le : v ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      exact hv.trans hinv
    calc
      Real.log v ≤ Real.log (Real.exp (-1)) := Real.log_le_log hv0 hv_le
      _ = -1 := Real.log_exp (-1)
  have h3 : (v - u) * Real.log v ≤ -(v - u) := by
    nlinarith
  nlinarith

private lemma abs_mul_abs_log_le {D : ℝ} (hD0 : D ≠ 0) (hD3 : |D| ≤ 3) :
    |D| * |Real.log (|D|)| ≤ 18 / 5 := by
  set t := |D|
  have ht0 : 0 < t := abs_pos.mpr hD0
  rcases le_or_gt t 1 with ht1 | ht1
  · have hlog_np : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
    rw [abs_of_nonpos hlog_np]
    have hsqrt0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hinv_eq : Real.log t⁻¹ = 2 * Real.log (Real.sqrt t)⁻¹ := by
      rw [show t⁻¹ = ((Real.sqrt t)⁻¹) ^ (2 : ℕ) by
        rw [inv_pow, Real.sq_sqrt ht0.le], Real.log_pow]
      norm_num
    have hlog_le : Real.log (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt0)
    have hmul : t * (-Real.log t) ≤ 2 * Real.sqrt t - 2 * t := by
      rw [← Real.log_inv, hinv_eq]
      have hm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * t)
      have hts : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
        calc
          t * (Real.sqrt t)⁻¹ = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by
            rw [Real.mul_self_sqrt ht0.le]
          _ = Real.sqrt t := by rw [mul_assoc, mul_inv_cancel₀ hsqrt0.ne', mul_one]
      nlinarith
    have hsq : 0 ≤ (Real.sqrt t - 1 / 2) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    nlinarith
  · have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    rw [abs_of_nonneg hlog_nn]
    have hlt3 : Real.log t ≤ Real.log 3 := Real.log_le_log ht0 hD3
    nlinarith [log_three_le]

private lemma abs_psiTaylor_le_three_tenths_sq {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    |psiTaylor s α| ≤ (3 / 10) * s ^ 2 := by
  have hpsi := abs_psiTaylor_le hs0 α
  have hs2 : s ^ 2 ≤ 1 / 400 := by nlinarith
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hexp : Real.exp (Real.sqrt 2 * s) ≤ 3 :=
    (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg 2] : Real.sqrt 2 * s ≤ 1)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hs4 : s ^ 4 ≤ (1 / 400) * s ^ 2 := by
    have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    nlinarith [sq_nonneg s]
  have hs6 : s ^ 6 * Real.exp (Real.sqrt 2 * s) ≤ (3 / 160000) * s ^ 2 := by
    have h6 : s ^ 6 ≤ (1 / 160000) * s ^ 2 := by
      have : s ^ 6 = s ^ 4 * s ^ 2 := by ring
      nlinarith [sq_nonneg s]
    nlinarith [pow_nonneg hs0 6]
  have hcomb :
      (7 / 24) * s ^ 2 + (17 / 720) * ((1 / 400) * s ^ 2) + (3 / 160000) * s ^ 2 ≤
        (3 / 10) * s ^ 2 := by
    nlinarith [sq_nonneg s]
  linarith

private lemma auxilliary3_error_decomp {s α : ℝ} (hs0 : 0 < s) (hD0 : angularTrig α ≠ 0)
    (h1p : 0 < 1 + psiTaylor s α)
    (hw : 0 < weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3)))) :
    let w := weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3)))
    let x := Real.sqrt w
    let D := angularTrig α
    let ψ := psiTaylor s α
    (w - 1) * rhoFormula x -
      (-12 * s ^ 2 * D * Real.log s - 6 * s ^ 2 * D * Real.log |D| +
        18 * Real.log 2 * s ^ 2 * D) =
      (x ^ 2 - 1) * (rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2) +
        6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2) -
        6 * s ^ 2 * D * Real.log (1 + ψ) -
        6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ)) +
        18 * Real.log 2 * s ^ 2 * D * ψ := by
  intro w x D ψ
  have hxsq : x ^ 2 = w := Real.sq_sqrt hw.le
  have hxpos : 0 < x := Real.sqrt_pos.mpr hw
  have hwsub : x ^ 2 - 1 = s ^ 2 * D * (1 + ψ) := by
    rw [hxsq]
    exact weightA_center4_add_polarTheta_sub_one_eq s α
  have hxne : x - 1 ≠ 0 := by
    intro h
    have hx1 : x ^ 2 - 1 = 0 := by nlinarith
    rw [hwsub] at hx1
    have hne : s ^ 2 * D * (1 + ψ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs0.ne') hD0) h1p.ne'
    exact hne hx1
  have hlog_x2_a :
      Real.log |x ^ 2 - 1| = Real.log |x - 1| + Real.log 2 + Real.log (1 + (x - 1) / 2) := by
    have hfac : |x ^ 2 - 1| = |x - 1| * (2 * (1 + (x - 1) / 2)) := by
      rw [show x ^ 2 - 1 = (x - 1) * (2 * (1 + (x - 1) / 2)) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < 2 * (1 + (x - 1) / 2))]
    rw [hfac, Real.log_mul (abs_ne_zero.mpr hxne) (by linarith),
      Real.log_mul (by norm_num) (by linarith)]
    ring
  have hlog_x2_b :
      Real.log |x ^ 2 - 1| = 2 * Real.log s + Real.log |D| + Real.log (1 + ψ) := by
    rw [hwsub, abs_mul, abs_mul, abs_of_pos (pow_pos hs0 2), abs_of_pos h1p,
      Real.log_mul (mul_ne_zero (pow_ne_zero 2 hs0.ne') (abs_ne_zero.mpr hD0)) h1p.ne',
      Real.log_mul (pow_ne_zero 2 hs0.ne') (abs_ne_zero.mpr hD0), Real.log_pow]
    push_cast
    rfl
  have hlog_eq :
      Real.log |x - 1| =
        2 * Real.log s + Real.log |D| + Real.log (1 + ψ) - Real.log 2 -
          Real.log (1 + (x - 1) / 2) := by
    linarith
  rw [← hxsq, hlog_eq]
  linear_combination (-6 * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ)) + 18 * Real.log 2) *
    hwsub

private lemma auxilliary3_taylor_terms_bound {s α : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 20)
    (hD0 : angularTrig α ≠ 0) :
    let D := angularTrig α
    let ψ := psiTaylor s α
    |-6 * s ^ 2 * D * Real.log (1 + ψ) -
      6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ)) +
      18 * Real.log 2 * s ^ 2 * D * ψ| ≤
      11 * s ^ 4 * (-Real.log s) + 25 * s ^ 4 := by
  intro D ψ
  have hD3 : |D| ≤ 3 := abs_angularTrig_le_three α
  have hpsi_sq : |ψ| ≤ (3 / 10) * s ^ 2 := abs_psiTaylor_le_three_tenths_sq hs0.le hs α
  have hs2_le : s ^ 2 ≤ 1 / 400 := by nlinarith
  have hpsi_small : |ψ| ≤ 1 / 100 := by nlinarith
  have hlog_psi : |Real.log (1 + ψ)| ≤ (100 / 99) * |ψ| := abs_log_one_add_le hpsi_small
  have hlog_psi_sq : |Real.log (1 + ψ)| ≤ (10 / 33) * s ^ 2 := by linarith
  have hlog_psi_small : |Real.log (1 + ψ)| ≤ 1 / 100 := by nlinarith
  have hL_nn : 0 ≤ -Real.log s := by
    have : Real.log s ≤ 0 := Real.log_nonpos hs0.le (by linarith)
    linarith
  have hT3 : |-6 * s ^ 2 * D * Real.log (1 + ψ)| ≤ 6 * s ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (sq_nonneg s)]
    have h1 : 6 * s ^ 2 * |D| * |Real.log (1 + ψ)| ≤ 6 * s ^ 2 * 3 * ((10 / 33) * s ^ 2) := by
      gcongr
    nlinarith [sq_nonneg s]
  have hT4 :
      |-6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ))| ≤
        11 * s ^ 4 * (-Real.log s) + 7 * s ^ 4 := by
    have hsplit :
        -6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ)) =
          (-12 * s ^ 2 * D * ψ * Real.log s) + (-6 * s ^ 2 * ψ * (D * Real.log |D|)) +
            (-6 * s ^ 2 * D * ψ * Real.log (1 + ψ)) := by ring
    rw [hsplit]
    have h4a : |-12 * s ^ 2 * D * ψ * Real.log s| ≤ 11 * s ^ 4 * (-Real.log s) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_nonneg (sq_nonneg s),
        abs_of_nonpos (Real.log_nonpos hs0.le (by linarith))]
      have h1 : 12 * s ^ 2 * |D| * |ψ| * (-Real.log s) ≤
          12 * s ^ 2 * 3 * ((3 / 10) * s ^ 2) * (-Real.log s) := by gcongr
      nlinarith [pow_nonneg hs0.le 4]
    have h4b : |-6 * s ^ 2 * ψ * (D * Real.log |D|)| ≤ (162 / 25) * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg (sq_nonneg s)]
      have hDlog : |D| * |Real.log (|D|)| ≤ 18 / 5 := abs_mul_abs_log_le hD0 hD3
      have h1 : 6 * s ^ 2 * |ψ| * (|D| * |Real.log (|D|)|) ≤
          6 * s ^ 2 * ((3 / 10) * s ^ 2) * (18 / 5) := by gcongr
      nlinarith [pow_nonneg hs0.le 4]
    have h4c : |-6 * s ^ 2 * D * ψ * Real.log (1 + ψ)| ≤ (27 / 500) * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg (sq_nonneg s)]
      have h1 : 6 * s ^ 2 * |D| * |ψ| * |Real.log (1 + ψ)| ≤
          6 * s ^ 2 * 3 * ((3 / 10) * s ^ 2) * (1 / 100) := by gcongr
      nlinarith [pow_nonneg hs0.le 4]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    nlinarith [pow_nonneg hs0.le 4]
  have hT5 : |18 * Real.log 2 * s ^ 2 * D * ψ| ≤ 12 * s ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 18),
      abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)), abs_of_nonneg (sq_nonneg s)]
    have hlog2 : Real.log 2 ≤ 7 / 10 := Real.log_two_lt_d9.le.trans (by norm_num)
    have h1 : 18 * Real.log 2 * s ^ 2 * |D| * |ψ| ≤
        18 * (7 / 10) * s ^ 2 * 3 * ((3 / 10) * s ^ 2) := by gcongr
    nlinarith [pow_nonneg hs0.le 4]
  have hrew :
      -6 * s ^ 2 * D * Real.log (1 + ψ) -
        6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ)) +
        18 * Real.log 2 * s ^ 2 * D * ψ =
      (-6 * s ^ 2 * D * Real.log (1 + ψ)) +
        (-6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ))) +
        (18 * Real.log 2 * s ^ 2 * D * ψ) := by ring
  rw [hrew]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

private lemma auxilliary3_rho_terms_neg {x s L : ℝ} (hs_pos : 0 < s) (hs2_le : s ^ 2 ≤ 1 / 400)
    (hx_pos : 0 < x) (hx2_lt : x ^ 2 < 1) (h1mx2_le : 1 - x ^ 2 ≤ (11 / 10) * s ^ 2)
    (hL_eq : L = -Real.log s) :
    |(x ^ 2 - 1) * (rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2) +
      6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2)| ≤
      49 * s ^ 4 * L + 33 * s ^ 4 := by
  have hx_lt : x < 1 := by nlinarith
  have hx_ge : 9 / 10 ≤ x := by nlinarith
  set ε := 1 - x
  have hε0 : 0 < ε := by linarith
  have hε_le : ε ≤ s ^ 2 := by
    have hfac : ε * (x + 1) = 1 - x ^ 2 := by ring
    nlinarith
  have hε_log : -ε * Real.log ε ≤ 2 * s ^ 2 * L := by
    have hmono := neg_mul_log_mono hε0 hε_le (by linarith : s ^ 2 ≤ 1 / 3)
    rw [Real.log_pow] at hmono
    have hcalc : -s ^ 2 * (↑(2 : ℕ) * Real.log s) = 2 * s ^ 2 * L := by
      rw [hL_eq]; push_cast; ring
    linarith
  have hE1 : |rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2| ≤
      44 * s ^ 2 * L + 23 * s ^ 2 := by
    have hlt := asymptotics_rhoFormula_lt_one hx_ge hx_lt
    rw [show |x - 1| = 1 - x by rw [abs_of_neg (by linarith)]; ring]
    linarith
  have hT1 :
      |(x ^ 2 - 1) * (rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2)| ≤
        49 * s ^ 4 * L + 26 * s ^ 4 := by
    rw [abs_mul, abs_of_neg (by linarith : x ^ 2 - 1 < 0), neg_sub]
    have h1 : (1 - x ^ 2) * |rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2| ≤
        ((11 / 10) * s ^ 2) * (44 * s ^ 2 * L + 23 * s ^ 2) :=
      mul_le_mul h1mx2_le hE1 (abs_nonneg _) (by positivity)
    have hL_nn : 0 ≤ L := by
      rw [hL_eq]
      have : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le (by nlinarith)
      linarith
    nlinarith [pow_nonneg hs_pos.le 4]
  have hT2 : |6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2)| ≤ 7 * s ^ 4 := by
    have hu : |(x - 1) / 2| ≤ 1 / 100 := by
      rw [abs_of_neg (by linarith : (x - 1) / 2 < 0)]
      linarith
    have hl := abs_log_one_add_le hu
    rw [show |(x - 1) / 2| = ε / 2 by rw [abs_of_neg (by linarith)]; ring] at hl
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_neg (by linarith : x ^ 2 - 1 < 0), neg_sub]
    have hl2 : |Real.log (1 + (x - 1) / 2)| ≤ (100 / 99) * (s ^ 2 / 2) := by linarith
    have h1 : 6 * (1 - x ^ 2) * |Real.log (1 + (x - 1) / 2)| ≤
        6 * ((11 / 10) * s ^ 2) * ((100 / 99) * (s ^ 2 / 2)) := by gcongr
    nlinarith [pow_nonneg hs_pos.le 4]
  exact (abs_add_le _ _).trans (by linarith)

private lemma auxilliary3_rho_terms_pos {x s L : ℝ} (hs_pos : 0 < s) (hs2_le : s ^ 2 ≤ 1 / 400)
    (hx_pos : 0 < x) (hx2_gt : 1 < x ^ 2) (hx2_sub_le : x ^ 2 - 1 ≤ (301 / 100) * s ^ 2)
    (hL_eq : L = -Real.log s) :
    |(x ^ 2 - 1) * (rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2) +
      6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2)| ≤
      127 * s ^ 4 * L + 55 * s ^ 4 := by
  have hx_gt : 1 < x := by nlinarith
  have hx_le : x ≤ 11 / 10 := by nlinarith
  set ε := x - 1
  have hε0 : 0 < ε := by linarith
  have hε_le : ε ≤ (301 / 200) * s ^ 2 := by
    have hfac : ε * (x + 1) = x ^ 2 - 1 := by ring
    nlinarith
  have hε_log : -ε * Real.log ε ≤ (301 / 100) * s ^ 2 * L := by
    have hmono := neg_mul_log_mono hε0 hε_le (by linarith : (301 / 200) * s ^ 2 ≤ 1 / 3)
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hs_pos.ne'), Real.log_pow] at hmono
    have hlogc : 0 < Real.log (301 / 200) := Real.log_pos (by norm_num)
    have hcalc : -((301 / 200) * s ^ 2) * (Real.log (301 / 200) + ↑(2 : ℕ) * Real.log s) =
        (301 / 100) * s ^ 2 * L - (301 / 200) * s ^ 2 * Real.log (301 / 200) := by
      rw [hL_eq]; push_cast; ring
    nlinarith [sq_nonneg s]
  have hE1 : |rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2| ≤
      (14 * 301 / 100) * s ^ 2 * L + (9 * 301 / 200) * s ^ 2 := by
    have hgt := asymptotics_rhoFormula_gt_one hx_gt hx_le
    rw [abs_of_pos hε0]
    linarith
  have hT1 :
      |(x ^ 2 - 1) * (rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2)| ≤
        127 * s ^ 4 * L + 41 * s ^ 4 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < x ^ 2 - 1)]
    have h1 : (x ^ 2 - 1) * |rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2| ≤
        ((301 / 100) * s ^ 2) * ((14 * 301 / 100) * s ^ 2 * L + (9 * 301 / 200) * s ^ 2) :=
      mul_le_mul hx2_sub_le hE1 (abs_nonneg _) (by positivity)
    have hL_nn : 0 ≤ L := by
      rw [hL_eq]
      have : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le (by nlinarith)
      linarith
    nlinarith [pow_nonneg hs_pos.le 4]
  have hT2 : |6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2)| ≤ 14 * s ^ 4 := by
    have hlog_nn : 0 ≤ Real.log (1 + (x - 1) / 2) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + (x - 1) / 2) ≤ (x - 1) / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (x - 1) / 2)]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (by linarith : 0 < x ^ 2 - 1), abs_of_nonneg hlog_nn]
    have hl2 : Real.log (1 + (x - 1) / 2) ≤ ((301 / 200) * s ^ 2) / 2 := by linarith
    have h1 : 6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2) ≤
        6 * ((301 / 100) * s ^ 2) * (((301 / 200) * s ^ 2) / 2) := by gcongr
    nlinarith [pow_nonneg hs_pos.le 4]
  exact (abs_add_le _ _).trans (by linarith)

/-- Quantitative asymptotic expansion of `(a(c₄ + θ(s, α)) - 1) ρ(√a(c₄ + θ(s, α)))` for
`0 ≤ s ≤ 1 / 20` (Lemma `\label{auxilliary3}` of `arXiv:2304.02345`). -/
theorem auxilliary3 {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    |(weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1) *
        rhoFormula (Real.sqrt (weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))))) -
      (-12 * s ^ 2 * angularTrig α * Real.log s -
        6 * s ^ 2 * angularTrig α * Real.log |angularTrig α| +
        18 * Real.log 2 * s ^ 2 * angularTrig α)| ≤
      -180 * s ^ 4 * Real.log s + 71 * s ^ 4 := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [weightA_center4_add_polarTheta_sub_one_eq]
    simp
  by_cases hD0 : angularTrig α = 0
  · rw [weightA_center4_add_polarTheta_sub_one_eq, hD0]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, abs_zero]
    have hlog_neg : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le (by linarith)
    nlinarith [pow_nonneg hs_pos.le 4]
  let w := weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3)))
  let x := Real.sqrt w
  let D := angularTrig α
  let ψ := psiTaylor s α
  let L := -Real.log s
  have hD_lo : -1 ≤ D := (angularTrig_bounds α).1
  have hD_hi : D ≤ 3 := (angularTrig_bounds α).2
  have hpsi_sq : |ψ| ≤ (3 / 10) * s ^ 2 := abs_psiTaylor_le_three_tenths_sq hs_pos.le hs α
  have hs2_le : s ^ 2 ≤ 1 / 400 := by nlinarith
  have hpsi_small : |ψ| ≤ 1 / 1000 := by nlinarith
  have h1p_lo : 999 / 1000 ≤ 1 + ψ := by linarith [(abs_le.mp hpsi_small).1]
  have h1p_hi : 1 + ψ ≤ 1001 / 1000 := by linarith [(abs_le.mp hpsi_small).2]
  have hwsub_eq : w - 1 = s ^ 2 * D * (1 + ψ) := weightA_center4_add_polarTheta_sub_one_eq s α
  have hD1p_lo : -(1001 / 1000 : ℝ) ≤ D * (1 + ψ) := by nlinarith
  have hw_lo : 9 / 10 < w := by
    have : -(1 / 100 : ℝ) ≤ s ^ 2 * (D * (1 + ψ)) := by nlinarith [sq_nonneg s]
    linarith [show s ^ 2 * D * (1 + ψ) = s ^ 2 * (D * (1 + ψ)) by ring]
  have hw_pos : 0 < w := by linarith
  have hxsq : x ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hw_pos
  have hL_ge : 2 ≤ L := by
    have hlog_le : Real.log s ≤ Real.log (1 / 20) := Real.log_le_log hs_pos hs
    rw [one_div, Real.log_inv] at hlog_le
    linarith [log_twenty_gt]
  have hdecomp := auxilliary3_error_decomp hs_pos hD0 (by linarith) hw_pos
  have htail := auxilliary3_taylor_terms_bound hs_pos hs hD0
  dsimp only at hdecomp htail
  have hgoal_eq :
      -180 * s ^ 4 * Real.log s + 71 * s ^ 4 = 180 * s ^ 4 * L + 71 * s ^ 4 := by
    dsimp [L]; ring
  rw [hgoal_eq]
  change |(w - 1) * rhoFormula x -
    (-12 * s ^ 2 * D * Real.log s - 6 * s ^ 2 * D * Real.log |D| +
      18 * Real.log 2 * s ^ 2 * D)| ≤ 180 * s ^ 4 * L + 71 * s ^ 4
  rw [hdecomp]
  have hregroup :
      (x ^ 2 - 1) * (rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2) +
        6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2) -
        6 * s ^ 2 * D * Real.log (1 + ψ) -
        6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ)) +
        18 * Real.log 2 * s ^ 2 * D * ψ =
      ((x ^ 2 - 1) * (rhoFormula x + 6 * Real.log |x - 1| - 12 * Real.log 2) +
        6 * (x ^ 2 - 1) * Real.log (1 + (x - 1) / 2)) +
      (-6 * s ^ 2 * D * Real.log (1 + ψ) -
        6 * s ^ 2 * D * ψ * (2 * Real.log s + Real.log |D| + Real.log (1 + ψ)) +
        18 * Real.log 2 * s ^ 2 * D * ψ) := by ring
  rw [hregroup]
  refine (abs_add_le _ _).trans ?_
  rcases lt_or_gt_of_ne hD0 with hD_neg | hD_pos
  · have hx2_lt : x ^ 2 < 1 := by
      have : s ^ 2 * D * (1 + ψ) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hs_pos) hD_neg) (by linarith)
      linarith
    have h1mx2_le : 1 - x ^ 2 ≤ (11 / 10) * s ^ 2 := by
      have hmul : -(D * (1 + ψ)) ≤ 11 / 10 := by nlinarith
      have h1 : s ^ 2 * (-(D * (1 + ψ))) ≤ s ^ 2 * (11 / 10) :=
        mul_le_mul_of_nonneg_left hmul (sq_nonneg s)
      linarith [show s ^ 2 * D * (1 + ψ) = s ^ 2 * (D * (1 + ψ)) by ring]
    have hrho := auxilliary3_rho_terms_neg hs_pos hs2_le hx_pos hx2_lt h1mx2_le rfl
    have hL_s4 : 0 ≤ s ^ 4 * L := mul_nonneg (pow_nonneg hs_pos.le 4) (by linarith)
    nlinarith [pow_nonneg hs_pos.le 4]
  · have hx2_gt : 1 < x ^ 2 := by
      have : 0 < s ^ 2 * D * (1 + ψ) := by positivity
      linarith
    have hx2_sub_le : x ^ 2 - 1 ≤ (301 / 100) * s ^ 2 := by
      have hmul : D * (1 + ψ) ≤ 301 / 100 := by nlinarith
      have h1 : s ^ 2 * (D * (1 + ψ)) ≤ s ^ 2 * (301 / 100) :=
        mul_le_mul_of_nonneg_left hmul (sq_nonneg s)
      linarith [show s ^ 2 * D * (1 + ψ) = s ^ 2 * (D * (1 + ψ)) by ring]
    have hrho := auxilliary3_rho_terms_pos hs_pos hs2_le hx_pos hx2_gt hx2_sub_le rfl
    have hL_diff : 9 * s ^ 4 ≤ 42 * s ^ 4 * L := by
      have h1 : s ^ 4 * 9 ≤ s ^ 4 * (42 * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hs_pos.le 4)
      linarith
    linarith

/-! ### 3. Term-`I` Multiplier `m(θ)` and Quadratic Lower Bound (`lem I est`) -/

/-- Radial-sum multiplier `m(θ)` appearing in the estimate of term `I` (eq. `\eqref{mdef}`). -/
noncomputable def multiplierM (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (2 * Real.sqrt 3)) *
    ((weightA ((center2 + θ : EuclideanSpace ℝ (Fin 3))) - 1) *
        rhoFormula (Real.sqrt (weightA ((center2 + θ : EuclideanSpace ℝ (Fin 3))))) +
      (weightA ((center3 + θ : EuclideanSpace ℝ (Fin 3))) - 1) *
        rhoFormula (Real.sqrt (weightA ((center3 + θ : EuclideanSpace ℝ (Fin 3))))) +
      (weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3))) - 1) *
        rhoFormula (Real.sqrt (weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3))))))

/-- Unfolding identity for `multiplierM`. -/
theorem multiplierM_def (θ : EuclideanSpace ℝ (Fin 3)) :
    multiplierM θ =
      (1 / (2 * Real.sqrt 3)) *
        ((weightA ((center2 + θ : EuclideanSpace ℝ (Fin 3))) - 1) *
            rhoFormula (Real.sqrt (weightA ((center2 + θ : EuclideanSpace ℝ (Fin 3))))) +
          (weightA ((center3 + θ : EuclideanSpace ℝ (Fin 3))) - 1) *
            rhoFormula (Real.sqrt (weightA ((center3 + θ : EuclideanSpace ℝ (Fin 3))))) +
          (weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3))) - 1) *
            rhoFormula (Real.sqrt (weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3)))))) :=
  rfl

/-- At `θ = 0`, the multiplier `multiplierM 0` vanishes. -/
@[simp]
theorem multiplierM_zero : multiplierM 0 = 0 := by
  have hp0 : polarTheta 0 0 = 0 := by rw [polarTheta_def]; simp
  rw [multiplierM_def, ← hp0, weightA_center2_add_polarTheta_sub_one,
    weightA_center3_add_polarTheta_sub_one, weightA_center4_add_polarTheta_sub_one,
    weightC4SubOne_zero, weightC4SubOne_zero, weightC4SubOne_zero]
  ring

/-- Invariance of `multiplierM` under the `2π / 3`-rotation `cyclicShift3`. -/
theorem multiplierM_cyclicShift3 (θ : EuclideanSpace ℝ (Fin 3)) :
    multiplierM (cyclicShift3 θ) = multiplierM θ := by
  have h2 : weightA ((center2 + cyclicShift3 θ : EuclideanSpace ℝ (Fin 3))) =
      weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3))) := by
    rw [← cyclicShift3_center4, ← map_add, weightA_cyclicShift3]
  have h3 : weightA ((center3 + cyclicShift3 θ : EuclideanSpace ℝ (Fin 3))) =
      weightA ((center2 + θ : EuclideanSpace ℝ (Fin 3))) := by
    rw [← cyclicShift3_center2, ← map_add, weightA_cyclicShift3]
  have h4 : weightA ((center4 + cyclicShift3 θ : EuclideanSpace ℝ (Fin 3))) =
      weightA ((center3 + θ : EuclideanSpace ℝ (Fin 3))) := by
    rw [← cyclicShift3_center3, ← map_add, weightA_cyclicShift3]
  rw [multiplierM_def, multiplierM_def, h2, h3, h4]
  ring

/-- Quadratic lower bound `30 * s ^ 2 ≤ multiplierM (polarTheta s α)` in polar coordinates for
`0 ≤ s ≤ 1 / 20`. -/
theorem multiplierM_polarTheta_ge {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    30 * s ^ 2 ≤ multiplierM (polarTheta s α) := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hp0 : polarTheta 0 α = 0 := by rw [polarTheta_def]; simp
    rw [hp0, multiplierM_zero]
    norm_num
  rw [multiplierM_def, weightA_center2_add_polarTheta, weightA_center3_add_polarTheta]
  have h4 := (abs_le.mp (auxilliary3 hs_pos.le hs α)).1
  have h2 := (abs_le.mp (auxilliary3 hs_pos.le hs (α + 4 * Real.pi / 3))).1
  have h3 := (abs_le.mp (auxilliary3 hs_pos.le hs (α + 2 * Real.pi / 3))).1
  have hsum_D := angularTrig_add_thirds α
  have hsum_log := angularTrig_mul_log_abs_add_thirds_le α
  set a0 := angularTrig α
  set a4 := angularTrig (α + 4 * Real.pi / 3)
  set a2 := angularTrig (α + 2 * Real.pi / 3)
  set L := -Real.log s
  have hsum_lower :
      36 * s ^ 2 * L - 18 * Real.log 3 * s ^ 2 + 54 * Real.log 2 * s ^ 2 -
        540 * s ^ 4 * L - 213 * s ^ 4 ≤
      (weightA ((center4 + polarTheta s (α + 4 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3))) - 1) *
          rhoFormula
            (Real.sqrt
              (weightA
                ((center4 + polarTheta s (α + 4 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3))))) +
        (weightA ((center4 + polarTheta s (α + 2 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3))) - 1) *
          rhoFormula
            (Real.sqrt
              (weightA
                ((center4 + polarTheta s (α + 2 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3))))) +
        (weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1) *
          rhoFormula
            (Real.sqrt (weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))))) := by
    have hlog_mul :
        -6 * s ^ 2 * (3 * Real.log 3) ≤
          -6 * s ^ 2 * (a0 * Real.log |a0| + a4 * Real.log |a4| + a2 * Real.log |a2|) :=
      mul_le_mul_of_nonpos_left hsum_log (by nlinarith [sq_nonneg s])
    have hmain_id :
        (-12 * s ^ 2 * a4 * Real.log s - 6 * s ^ 2 * a4 * Real.log |a4| +
            18 * Real.log 2 * s ^ 2 * a4) +
          (-12 * s ^ 2 * a2 * Real.log s - 6 * s ^ 2 * a2 * Real.log |a2| +
            18 * Real.log 2 * s ^ 2 * a2) +
          (-12 * s ^ 2 * a0 * Real.log s - 6 * s ^ 2 * a0 * Real.log |a0| +
            18 * Real.log 2 * s ^ 2 * a0) =
        12 * s ^ 2 * (a0 + a4 + a2) * L -
          6 * s ^ 2 * (a0 * Real.log |a0| + a4 * Real.log |a4| + a2 * Real.log |a2|) +
          18 * Real.log 2 * s ^ 2 * (a0 + a4 + a2) := by
      simp [L]; ring
    rw [hsum_D] at hmain_id
    linarith
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_eq : 1 / (2 * Real.sqrt 3) = Real.sqrt 3 / 6 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hmul_lower :=
    mul_le_mul_of_nonneg_left hsum_lower (by positivity : 0 ≤ 1 / (2 * Real.sqrt 3))
  refine le_trans ?_ hmul_lower
  rw [hinv_eq]
  have hL_ge : 297 / 100 ≤ L := by
    have hlog_le : Real.log s ≤ Real.log (1 / 20) := Real.log_le_log hs_pos hs
    rw [one_div, Real.log_inv] at hlog_le
    linarith [log_twenty_gt]
  have hs2_le : s ^ 2 ≤ 1 / 400 := by nlinarith
  have hsqrt3_ge : 173 / 100 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hcoef :
      (231 / 40) * (297 / 100) + 9 * (693 / 1000) - 3 * (6 / 5) - 71 / 800 ≤
        (6 - 90 * s ^ 2) * L + 9 * Real.log 2 - 3 * Real.log 3 - (71 / 2) * s ^ 2 := by
    have hterm1 : (231 / 40) * (297 / 100) ≤ (6 - 90 * s ^ 2) * L := by
      have h6 : (231 / 40 : ℝ) ≤ 6 - 90 * s ^ 2 := by linarith
      nlinarith
    linarith [Real.log_two_gt_d9, log_three_le]
  have h30 : 30 ≤ Real.sqrt 3 *
      ((6 - 90 * s ^ 2) * L + 9 * Real.log 2 - 3 * Real.log 3 - (71 / 2) * s ^ 2) := by
    nlinarith
  have halg :
      Real.sqrt 3 / 6 *
        (36 * s ^ 2 * L - 18 * Real.log 3 * s ^ 2 + 54 * Real.log 2 * s ^ 2 -
          540 * s ^ 4 * L - 213 * s ^ 4) =
      (Real.sqrt 3 *
        ((6 - 90 * s ^ 2) * L + 9 * Real.log 2 - 3 * Real.log 3 - (71 / 2) * s ^ 2)) * s ^ 2 := by
    ring
  rw [halg]
  exact mul_le_mul_of_nonneg_right h30 (sq_nonneg s)

/-- Every vector `θ ∈ hyperplaneH` can be written in polar coordinates `θ = polarTheta ‖θ‖ α`. -/
theorem exists_polarTheta_of_mem_hyperplaneH {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ hyperplaneH) : ∃ α : ℝ, θ = polarTheta ‖θ‖ α := by
  have hsum : θ 0 + θ 1 + θ 2 = 0 := (mem_hyperplaneH_iff θ).mp hθ
  set x : ℝ := ⟪θ, polarBasisE1⟫_ℝ
  set y : ℝ := ⟪θ, polarBasisE2⟫_ℝ
  have hx_eq : x = (θ 0 - θ 1) / Real.sqrt 2 := by
    dsimp only [x]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, polarBasisE1_apply_zero, polarBasisE1_apply_one,
      polarBasisE1_apply_two]
    ring
  have hy_eq : y = (θ 0 + θ 1 - 2 * θ 2) / Real.sqrt 6 := by
    dsimp only [y]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, polarBasisE2_apply_zero, polarBasisE2_apply_one,
      polarBasisE2_apply_two]
    ring
  have hdecomp : θ = x • polarBasisE1 + y • polarBasisE2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := by positivity
    have hne6 : Real.sqrt 6 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        polarBasisE1_apply_zero, polarBasisE2_apply_zero]
      rw [hx_eq, hy_eq]
      field_simp
      rw [h2, h6]
      linarith
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        polarBasisE1_apply_one, polarBasisE2_apply_one]
      rw [hx_eq, hy_eq]
      field_simp
      rw [h2, h6]
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        polarBasisE1_apply_two, polarBasisE2_apply_two, mul_zero, zero_add]
      rw [hy_eq]
      field_simp
      rw [h6]
      linarith
  have hnorm_sq : x ^ 2 + y ^ 2 = ‖θ‖ ^ 2 := by
    conv_rhs => rw [hdecomp]
    rw [@norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, norm_polarBasisE1, norm_polarBasisE2, mul_one,
      inner_smul_left, inner_smul_right, conj_trivial, inner_polarBasisE1_E2, mul_zero, add_zero,
      sq_abs]
  let z : ℂ := ⟨x, y⟩
  have hznorm : ‖z‖ = ‖θ‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, ← sq, hnorm_sq, Real.sqrt_sq (norm_nonneg θ)]
  by_cases hz : z = 0
  · refine ⟨0, ?_⟩
    have hx0 : x = 0 := congrArg Complex.re hz
    have hy0 : y = 0 := congrArg Complex.im hz
    have hθ0 : θ = 0 := by rw [hdecomp, hx0, hy0]; simp
    rw [hθ0, norm_zero, polarTheta_def]
    simp
  · refine ⟨z.arg, ?_⟩
    have hcos : ‖θ‖ * Real.cos z.arg = x := by
      rw [← hznorm, Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    have hsin : ‖θ‖ * Real.sin z.arg = y := by
      rw [← hznorm, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    rw [polarTheta_def, hcos, hsin, ← hdecomp]

/-- Quadratic lower bound `30 * ‖θ‖ ^ 2 ≤ multiplierM θ` on the closed ball of radius `1 / 20` in
`hyperplaneH` (Lemma `\label{lem I est}` of `arXiv:2304.02345`). -/
theorem multiplierM_ge_thirty_norm_sq {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ hyperplaneH) (hnorm : ‖θ‖ ≤ 1 / 20) :
    30 * ‖θ‖ ^ 2 ≤ multiplierM θ := by
  obtain ⟨α, hα⟩ := exists_polarTheta_of_mem_hyperplaneH hθ
  conv_rhs => rw [hα]
  exact multiplierM_polarTheta_ge (norm_nonneg θ) hnorm α

/-- Quadratic lower bound `30 * ‖θ‖ ^ 2 ≤ multiplierM θ` on the open ball of radius `1 / 20` in
`hyperplaneH`. -/
theorem multiplierM_ge_thirty_norm_sq_ball {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ hyperplaneH) (hnorm : ‖θ‖ < 1 / 20) :
    30 * ‖θ‖ ^ 2 ≤ multiplierM θ :=
  multiplierM_ge_thirty_norm_sq hθ hnorm.le

end Papers.arxiv_2304_02345
