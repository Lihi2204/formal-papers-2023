module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. S. C. Prentice, "Determining the Rolle function in Hermite interpolatory approximation by
solving an appropriate differential equation", arXiv:2303.04882 (2023-03-08),
https://arxiv.org/abs/2303.04882v1 (DOI: 10.17654/0972087126094; Far East J. Math. Sci. 143(5),
2026, 1623-1633). Original work copyright (c) 2023 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2303_04882.ExampleCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Verified Numerical Bounds and Error Estimates (`arXiv:2303.04882`)

Verified numerical bounds, root localization, branch-rejection inequalities, maximum error bounds,
cubic spline error bound, and integration error bound for Prentice's Section 4 and Section 5
example $f(x) = e^x \sin x$ on $[0, 3\pi/2]$, building on
`Papers.arxiv_2303_04882.ExampleCalculus`.

## Main declarations

- **Coefficient, ratio, and root localization (`Section 4`)**:
  `Papers.arxiv_2303_04882.exampleX1_gt`, `Papers.arxiv_2303_04882.exampleX1_lt`,
  `Papers.arxiv_2303_04882.exp_exampleX1_gt`, `Papers.arxiv_2303_04882.exp_exampleX1_lt`,
  `Papers.arxiv_2303_04882.abs_exampleA_sub_lt`,
  `Papers.arxiv_2303_04882.abs_exampleB_sub_lt`,
  `Papers.arxiv_2303_04882.exampleTargetRatio_at_xz_gt`,
  `Papers.arxiv_2303_04882.exampleTargetRatio_at_xz_lt`,
  `Papers.arxiv_2303_04882.exists_root_left_mem_Ioo`,
  `Papers.arxiv_2303_04882.existsUnique_root_left`,
  `Papers.arxiv_2303_04882.root_left_mem_Ioo`,
  `Papers.arxiv_2303_04882.abs_root_left_sub_lt`,
  `Papers.arxiv_2303_04882.exists_root_right_mem_Ioo`,
  `Papers.arxiv_2303_04882.existsUnique_root_right`,
  `Papers.arxiv_2303_04882.root_right_mem_Ioo`,
  `Papers.arxiv_2303_04882.abs_root_right_sub_lt`.
- **Branch rejection, maximum error, spline, and integral bounds (`Section 4 & 5`)**:
  `Papers.arxiv_2303_04882.exampleF_negQuarter_lt`,
  `Papers.arxiv_2303_04882.exampleTargetRatio_ge_on_Ioc`,
  `Papers.arxiv_2303_04882.exampleTargetRatio_275_lt_zero`,
  `Papers.arxiv_2303_04882.abs_exampleDelta_max_lower`,
  `Papers.arxiv_2303_04882.abs_exampleDelta_le_on_Icc`,
  `Papers.arxiv_2303_04882.max_abs_iteratedDeriv_eight_exampleF`,
  `Papers.arxiv_2303_04882.abs_iteratedDeriv_eight_exampleF_right`,
  `Papers.arxiv_2303_04882.spline_error_bound_mem_Ioo`,
  `Papers.arxiv_2303_04882.abs_integral_exampleF_sub_exampleH3_mem_Ioo`.

## Source correspondence

- `arXiv:2303.04882` (2023-03-08), Section 4 & Section 5:
  `Hermite_Rolle_Function_arXiv.tex`, lines 135--368.

## Formalization Notes

None (note: line 145 prints $c^x$ for the linear term $cx$, corrected in lines 180 and 188).
-/

public section

namespace Papers.arxiv_2303_04882

/-! ### Verified Taylor / Exponential Helpers -/

private noncomputable def expPoly9 (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 +
    y ^ 6 / 720 + y ^ 7 / 5040 + y ^ 8 / 40320

private lemma exp_bounds_div8 {x lo hi : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) (hlo0 : 0 ≤ lo)
    (hlo : lo ≤ expPoly9 (x / 8) - (x / 8) ^ 9 / 326592)
    (hhi : expPoly9 (x / 8) + (x / 8) ^ 9 / 326592 ≤ hi) :
    lo ^ 8 ≤ Real.exp x ∧ Real.exp x ≤ hi ^ 8 := by
  have hy0 : 0 ≤ x / 8 := by linarith
  have hy_abs : |x / 8| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have hb := Real.exp_bound hy_abs (n := 9) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 9, (x / 8) ^ m / m.factorial = expPoly9 (x / 8) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, expPoly9]
    norm_num
  have herr : |x / 8| ^ 9 * (((9 : ℕ).succ : ℝ) / ((9 : ℕ).factorial * (9 : ℕ))) =
      (x / 8) ^ 9 / 326592 := by
    rw [abs_of_nonneg hy0]; norm_num [Nat.factorial]; ring
  rw [hsum, herr] at hb
  have hlo_y : lo ≤ Real.exp (x / 8) := by linarith [(abs_sub_le_iff.1 hb).2]
  have hhi_y : Real.exp (x / 8) ≤ hi := by linarith [(abs_sub_le_iff.1 hb).1]
  have hexp : Real.exp x = Real.exp (x / 8) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  refine ⟨pow_le_pow_left₀ hlo0 hlo_y 8, pow_le_pow_left₀ (Real.exp_pos _).le hhi_y 8⟩

private lemma exp_ge_of_div8 {x lo res : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) (hlo0 : 0 ≤ lo)
    (hlo : lo ≤ expPoly9 (x / 8) - (x / 8) ^ 9 / 326592) (hres : res ≤ lo ^ 8) :
    res ≤ Real.exp x :=
  hres.trans (exp_bounds_div8 hx0 hx8 hlo0 hlo (le_refl _)).1

private lemma exp_le_of_div8 {x hi res : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8)
    (hhi : expPoly9 (x / 8) + (x / 8) ^ 9 / 326592 ≤ hi) (hres : hi ^ 8 ≤ res) :
    Real.exp x ≤ res := by
  have h0 : 0 ≤ expPoly9 (x / 8) - (x / 8) ^ 9 / 326592 := by
    have hy0 : 0 ≤ x / 8 := by linarith
    have hpow : (x / 8) ^ 9 ≤ 1 := pow_le_one₀ hy0 (by linarith)
    have hpoly : 1 ≤ expPoly9 (x / 8) := by
      simp only [expPoly9]
      nlinarith [sq_nonneg (x / 8), pow_nonneg hy0 3, pow_nonneg hy0 4, pow_nonneg hy0 5,
        pow_nonneg hy0 6, pow_nonneg hy0 7, pow_nonneg hy0 8]
    linarith
  exact (exp_bounds_div8 hx0 hx8 h0 (le_refl _) hhi).2.trans hres

private noncomputable def sinPoly9 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

private noncomputable def cosPoly10 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

private lemma abs_sin_sub_taylor9_le {x : ℝ} (hx : |x| ≤ 5) :
    |Real.sin x - sinPoly9 x| ≤ |x| ^ 9 / 181440 := by
  have hnn : ‖-(x : ℂ) * Complex.I‖ = |x| := by
    rw [Complex.norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hnp : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hb1 := Complex.exp_bound' (n := 9) (by rw [hnn]; norm_num; linarith)
  have hb2 := Complex.exp_bound' (n := 9) (by rw [hnp]; norm_num; linarith)
  have h_eq : ((Real.sin x - sinPoly9 x : ℝ) : ℂ) =
      (Complex.exp (-(x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 9, (-(x : ℂ) * Complex.I) ^ m / m.factorial) * Complex.I / 2 -
      (Complex.exp ((x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 9, ((x : ℂ) * Complex.I) ^ m / m.factorial) * Complex.I / 2 := by
    push_cast [sinPoly9]; rw [Complex.sin]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    grind [Complex.I_sq]
  calc |Real.sin x - sinPoly9 x|
      = ‖((Real.sin x - sinPoly9 x : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(Complex.exp (-(x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 9, (-(x : ℂ) * Complex.I) ^ m / m.factorial) * Complex.I / 2‖ +
        ‖(Complex.exp ((x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 9, ((x : ℂ) * Complex.I) ^ m / m.factorial) * Complex.I / 2‖ := by
        rw [h_eq]; exact norm_sub_le _ _
    _ = ‖Complex.exp (-(x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 9, (-(x : ℂ) * Complex.I) ^ m / m.factorial‖ / 2 +
        ‖Complex.exp ((x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 9, ((x : ℂ) * Complex.I) ^ m / m.factorial‖ / 2 := by
        simp [Complex.norm_I]
    _ ≤ (‖-(x : ℂ) * Complex.I‖ ^ 9 / (9 : ℕ).factorial * 2) / 2 +
        (‖(x : ℂ) * Complex.I‖ ^ 9 / (9 : ℕ).factorial * 2) / 2 := by gcongr
    _ = |x| ^ 9 / 181440 := by rw [hnn, hnp]; norm_num [Nat.factorial]; ring

private lemma abs_cos_sub_taylor10_le {x : ℝ} (hx : |x| ≤ 5) :
    |Real.cos x - cosPoly10 x| ≤ |x| ^ 10 / 1814400 := by
  have hnn : ‖-(x : ℂ) * Complex.I‖ = |x| := by
    rw [Complex.norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hnp : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hb1 := Complex.exp_bound' (n := 10) (by rw [hnp]; norm_num; linarith)
  have hb2 := Complex.exp_bound' (n := 10) (by rw [hnn]; norm_num; linarith)
  have h_eq : ((Real.cos x - cosPoly10 x : ℝ) : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / m.factorial) / 2 +
      (Complex.exp (-(x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 10, (-(x : ℂ) * Complex.I) ^ m / m.factorial) / 2 := by
    push_cast [cosPoly10]; rw [Complex.cos]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    grind [Complex.I_sq]
  calc |Real.cos x - cosPoly10 x|
      = ‖((Real.cos x - cosPoly10 x : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(Complex.exp ((x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / m.factorial) / 2‖ +
        ‖(Complex.exp (-(x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 10, (-(x : ℂ) * Complex.I) ^ m / m.factorial) / 2‖ := by
        rw [h_eq]; exact norm_add_le _ _
    _ = ‖Complex.exp ((x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / m.factorial‖ / 2 +
        ‖Complex.exp (-(x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 10, (-(x : ℂ) * Complex.I) ^ m / m.factorial‖ / 2 := by simp
    _ ≤ (‖(x : ℂ) * Complex.I‖ ^ 10 / (10 : ℕ).factorial * 2) / 2 +
        (‖-(x : ℂ) * Complex.I‖ ^ 10 / (10 : ℕ).factorial * 2) / 2 := by gcongr
    _ = |x| ^ 10 / 1814400 := by rw [hnn, hnp]; norm_num [Nat.factorial]; ring

private lemma sin_bounds_direct {x sl sh : ℝ} (hx0 : 0 ≤ x) (hx5 : x ≤ 5)
    (hsl : sl ≤ sinPoly9 x - x ^ 9 / 181440) (hsh : sinPoly9 x + x ^ 9 / 181440 ≤ sh) :
    sl ≤ Real.sin x ∧ Real.sin x ≤ sh := by
  have hb := abs_sin_sub_taylor9_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx5)
  rw [abs_of_nonneg hx0] at hb
  exact ⟨by linarith [(abs_sub_le_iff.1 hb).2], by linarith [(abs_sub_le_iff.1 hb).1]⟩

private lemma sin_bounds_pi_sub {x sl sh : ℝ} (hx1 : 1.58 ≤ x) (hx2 : x ≤ 3.141592)
    (hsl : sl ≤ sinPoly9 (3.141592 - x) - (3.141592 - x) ^ 9 / 181440)
    (hsh : sinPoly9 (3.141593 - x) + (3.141593 - x) ^ 9 / 181440 ≤ sh) :
    sl ≤ Real.sin x ∧ Real.sin x ≤ sh := by
  have hpi_lo : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hsin_lo := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith : -(Real.pi / 2) ≤ 3.141592 - x) (by linarith : Real.pi - x ≤ Real.pi / 2)
    (by linarith)
  have hsin_hi := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith : -(Real.pi / 2) ≤ Real.pi - x) (by linarith : 3.141593 - x ≤ Real.pi / 2)
    (by linarith)
  rw [Real.sin_pi_sub] at hsin_lo hsin_hi
  have hb1 := (sin_bounds_direct (x := 3.141592 - x) (by linarith) (by linarith) hsl
    (le_refl _)).1
  have hb2 := (sin_bounds_direct (x := 3.141593 - x) (by linarith) (by linarith) (le_refl _)
    hsh).2
  exact ⟨hb1.trans hsin_lo, hsin_hi.trans hb2⟩

private lemma sin_bounds_sub_pi {x sl sh : ℝ} (hx1 : 3.141593 ≤ x) (hx2 : x ≤ 4.71)
    (hsl : -(sinPoly9 (x - 3.141592) + (x - 3.141592) ^ 9 / 181440) ≥ sl)
    (hsh : -(sinPoly9 (x - 3.141593) - (x - 3.141593) ^ 9 / 181440) ≤ sh) :
    sl ≤ Real.sin x ∧ Real.sin x ≤ sh := by
  have hpi_lo : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hsin_lo := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith : -(Real.pi / 2) ≤ x - 3.141593) (by linarith : x - Real.pi ≤ Real.pi / 2)
    (by linarith)
  have hsin_hi := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith : -(Real.pi / 2) ≤ x - Real.pi) (by linarith : x - 3.141592 ≤ Real.pi / 2)
    (by linarith)
  have hneg : Real.sin x = -Real.sin (x - Real.pi) := by simp [Real.sin_sub_pi]
  have hb1 := (sin_bounds_direct (x := x - 3.141593) (by linarith) (by linarith) (le_refl _)
    (le_refl _)).1
  have hb2 := (sin_bounds_direct (x := x - 3.141592) (by linarith) (by linarith) (le_refl _)
    (le_refl _)).2
  rw [hneg]
  exact ⟨by linarith, by linarith⟩

private lemma cos_bounds_sub_pi {x cl ch : ℝ} (hx1 : 3.141593 ≤ x) (hx2 : x ≤ 4.71)
    (hcl : -(cosPoly10 (x - 3.141593) + (x - 3.141593) ^ 10 / 1814400) ≥ cl)
    (hch : -(cosPoly10 (x - 3.141592) - (x - 3.141592) ^ 10 / 1814400) ≤ ch) :
    cl ≤ Real.cos x ∧ Real.cos x ≤ ch := by
  have hpi_lo : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hcos_lo := Real.cos_le_cos_of_nonneg_of_le_pi (x := x - 3.141593) (y := x - Real.pi)
    (by linarith) (by linarith) (by linarith)
  have hcos_hi := Real.cos_le_cos_of_nonneg_of_le_pi (x := x - Real.pi) (y := x - 3.141592)
    (by linarith) (by linarith) (by linarith)
  have hneg : Real.cos x = -Real.cos (x - Real.pi) := by simp [Real.cos_sub_pi]
  have hc1 := abs_cos_sub_taylor10_le (x := x - 3.141593)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hc2 := abs_cos_sub_taylor10_le (x := x - 3.141592)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have h_abs1 : |x - 3.141593| = x - 3.141593 := abs_of_nonneg (by linarith)
  have h_abs2 : |x - 3.141592| = x - 3.141592 := abs_of_nonneg (by linarith)
  rw [h_abs1] at hc1; rw [h_abs2] at hc2
  have hb1 : Real.cos (x - 3.141593) ≤
      cosPoly10 (x - 3.141593) + (x - 3.141593) ^ 10 / 1814400 := by
    linarith [(abs_sub_le_iff.1 hc1).1]
  have hb2 : cosPoly10 (x - 3.141592) - (x - 3.141592) ^ 10 / 1814400 ≤
      Real.cos (x - 3.141592) := by
    linarith [(abs_sub_le_iff.1 hc2).2]
  rw [hneg]
  exact ⟨by linarith, by linarith⟩

/-! ### Verified Section 4 & Section 5 Numerical Bounds -/

theorem exampleX1_gt : 4.712388 < exampleX1 := by
  rw [exampleX1_def]
  linarith [Real.pi_gt_d6]

theorem exampleX1_lt : exampleX1 < 4.7123895 := by
  rw [exampleX1_def]
  linarith [Real.pi_lt_d6]

theorem exp_exampleX1_gt : 111.31764 < Real.exp exampleX1 := by
  have hb := exp_ge_of_div8 (x := 4.712388) (lo := 1.80227268) (res := 111.317641)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
  exact lt_of_lt_of_le (by norm_num) (hb.trans (Real.exp_lt_exp.mpr exampleX1_gt).le)

theorem exp_exampleX1_lt : Real.exp exampleX1 < 111.31784 := by
  have hb := exp_le_of_div8 (x := 4.7123895) (hi := 1.80227308) (res := 111.317839)
    (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
  exact (Real.exp_lt_exp.mpr exampleX1_lt).trans_le (hb.trans (by norm_num))

private lemma exampleA_bounds : -2.840287 < exampleA ∧ exampleA < -2.840276 := by
  have hx0 : 0 < exampleX1 := exampleX1_pos
  have hx_lo := exampleX1_gt; have hx_hi := exampleX1_lt
  have hx3_lo : (4.712388 : ℝ) ^ 3 < exampleX1 ^ 3 := by gcongr
  have hx3_hi : exampleX1 ^ 3 < (4.7123895 : ℝ) ^ 3 := by gcongr
  have he_lo := exp_exampleX1_gt; have he_hi := exp_exampleX1_lt
  rw [exampleA_def]
  exact ⟨(lt_div_iff₀ (pow_pos hx0 3)).2 (by nlinarith),
    (div_lt_iff₀ (pow_pos hx0 3)).2 (by nlinarith)⟩

private lemma exampleB_bounds : 8.159470 < exampleB ∧ exampleB < 8.159499 := by
  have hx0 : 0 < exampleX1 := exampleX1_pos
  have hx_lo := exampleX1_gt; have hx_hi := exampleX1_lt
  have hx2_lo : (4.712388 : ℝ) ^ 2 < exampleX1 ^ 2 := by gcongr
  have hx2_hi : exampleX1 ^ 2 < (4.7123895 : ℝ) ^ 2 := by gcongr
  have he_lo := exp_exampleX1_gt; have he_hi := exp_exampleX1_lt
  rw [exampleB_def]
  exact ⟨(lt_div_iff₀ (pow_pos hx0 2)).2 (by nlinarith),
    (div_lt_iff₀ (pow_pos hx0 2)).2 (by nlinarith)⟩

/-- Four-decimal-place verification $a = -2.8403$ within $5 \times 10^{-5}$. -/
theorem abs_exampleA_sub_lt : |exampleA - (-2.8403 : ℝ)| < 5e-5 := by
  have ⟨h1, h2⟩ := exampleA_bounds
  rw [abs_lt]; constructor <;> linarith

/-- Four-decimal-place verification $b = 8.1595$ within $5 \times 10^{-5}$. -/
theorem abs_exampleB_sub_lt : |exampleB - (8.1595 : ℝ)| < 5e-5 := by
  have ⟨h1, h2⟩ := exampleB_bounds
  rw [abs_lt]; constructor <;> linarith

private lemma exampleTargetRatio_at_xz_bounds :
    1.93440 < exampleTargetRatio 1e-5 ∧ exampleTargetRatio 1e-5 < 1.93444 := by
  let x : ℝ := 1e-5
  have he_b := Real.exp_bound (x := x) (by norm_num [x]) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / m.factorial = 1 + x + x ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num [x]
  have herr : |x| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) = 2 * x ^ 3 / 9 := by
    norm_num [Nat.factorial, x]
  rw [hsum, herr] at he_b
  have he_lo : 1 + x + x ^ 2 / 2 - 2 * x ^ 3 / 9 ≤ Real.exp x := by
    linarith [(abs_sub_le_iff.1 he_b).2]
  have he_hi : Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9 := by
    linarith [(abs_sub_le_iff.1 he_b).1]
  have hs_b := Real.sin_bound (x := x) (by norm_num [x])
  rw [show |x| = x by norm_num [x]] at hs_b
  have hs_lo : x - x ^ 3 / 6 - x ^ 5 / 100 ≤ Real.sin x := by linarith [(abs_sub_le_iff.1 hs_b).2]
  have hs_hi : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 100 := by linarith [(abs_sub_le_iff.1 hs_b).1]
  have hexp_pos : 0 ≤ 1 + x + x ^ 2 / 2 - 2 * x ^ 3 / 9 := by norm_num [x]
  have hsin_pos : 0 ≤ x - x ^ 3 / 6 - x ^ 5 / 100 := by norm_num [x]
  have hmul_lo : (1 + x + x ^ 2 / 2 - 2 * x ^ 3 / 9) * (x - x ^ 3 / 6 - x ^ 5 / 100) ≤
      Real.exp x * Real.sin x := by gcongr
  have hmul_hi : Real.exp x * Real.sin x ≤
      (1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9) * (x - x ^ 3 / 6 + x ^ 5 / 100) := by gcongr
  have ⟨ha_lo, ha_hi⟩ := exampleA_bounds
  have ⟨hb_lo, hb_hi⟩ := exampleB_bounds
  have hx1_lo := exampleX1_gt; have hx1_hi := exampleX1_lt
  have hx_lt : x < 4.712388 := by norm_num [x]
  have hB_pos : 0 < examplePolyB x :=
    examplePolyB_pos_of_mem_Ioo ⟨by norm_num [x], hx_lt.trans hx1_lo⟩
  have hA3_lo : -2.840287 * x ^ 3 < exampleA * x ^ 3 := by
    nlinarith only [ha_lo, show 0 < x ^ 3 by norm_num [x]]
  have hA3_hi : exampleA * x ^ 3 < -2.840276 * x ^ 3 := by
    nlinarith only [ha_hi, show 0 < x ^ 3 by norm_num [x]]
  have hB2_lo : 8.159470 * x ^ 2 < exampleB * x ^ 2 := by
    nlinarith only [hb_lo, show 0 < x ^ 2 by norm_num [x]]
  have hB2_hi : exampleB * x ^ 2 < 8.159499 * x ^ 2 := by
    nlinarith only [hb_hi, show 0 < x ^ 2 by norm_num [x]]
  have hd_lo_c : (1 + x + x ^ 2 / 2 - 2 * x ^ 3 / 9) * (x - x ^ 3 / 6 - x ^ 5 / 100) -
      (-2.840276 * x ^ 3 + 8.159499 * x ^ 2 + x) > -7.15947e-10 := by norm_num [x]
  have hd_hi_c : (1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9) * (x - x ^ 3 / 6 + x ^ 5 / 100) -
      (-2.840287 * x ^ 3 + 8.159470 * x ^ 2 + x) < -7.15943e-10 := by norm_num [x]
  have hd_num_lo : -7.15947e-10 < exampleDelta x := by
    rw [exampleDelta_apply, exampleF_apply, exampleH3_apply]
    linarith only [hmul_lo, hA3_hi, hB2_hi, hd_lo_c]
  have hd_num_hi : exampleDelta x < -7.15943e-10 := by
    rw [exampleDelta_apply, exampleF_apply, exampleH3_apply]
    linarith only [hmul_hi, hA3_lo, hB2_lo, hd_hi_c]
  have hdiff_lo : 4.712388 - x < exampleX1 - x := sub_lt_sub_right hx1_lo x
  have hdiff_hi : exampleX1 - x < 4.7123895 - x := sub_lt_sub_right hx1_hi x
  have hsq_lo : (4.712388 - x) ^ 2 < (x - exampleX1) ^ 2 := by
    rw [show (x - exampleX1) ^ 2 = (exampleX1 - x) ^ 2 by ring]
    exact sq_lt_sq' (by linarith [show (0 : ℝ) < 4.712388 - x by norm_num [x]]) hdiff_lo
  have hsq_hi : (x - exampleX1) ^ 2 < (4.7123895 - x) ^ 2 := by
    rw [show (x - exampleX1) ^ 2 = (exampleX1 - x) ^ 2 by ring]
    exact sq_lt_sq' (by linarith [sub_pos.mpr (hx_lt.trans hx1_lo)]) hdiff_hi
  have hx2_pos : 0 < x ^ 2 := by norm_num [x]
  change 1.93440 < exampleTargetRatio x ∧ exampleTargetRatio x < 1.93444
  rw [exampleTargetRatio_apply]
  constructor
  · rw [lt_div_iff₀ hB_pos, examplePolyB_eq]
    have hnum : (1.93440 : ℝ) * (x ^ 2 * (4.7123895 - x) ^ 2) < -6 * (-7.15943e-10) := by
      norm_num [x]
    nlinarith only [mul_lt_mul_of_pos_left hsq_hi hx2_pos, hd_num_hi, hnum]
  · rw [div_lt_iff₀ hB_pos, examplePolyB_eq]
    have hnum : -6 * (-7.15947e-10 : ℝ) < (1.93444 : ℝ) * (x ^ 2 * (4.712388 - x) ^ 2) := by
      norm_num [x]
    nlinarith only [mul_lt_mul_of_pos_left hsq_lo hx2_pos, hd_num_lo, hnum]

theorem exampleTargetRatio_at_xz_gt : 1.93440 < exampleTargetRatio 1e-5 :=
  exampleTargetRatio_at_xz_bounds.1

theorem exampleTargetRatio_at_xz_lt : exampleTargetRatio 1e-5 < 1.93444 :=
  exampleTargetRatio_at_xz_bounds.2

private lemma exampleF_09022_lt : exampleF 0.9022 < 1.93440 := by
  have he := exp_le_of_div8 (x := 0.9022) (hi := 1.1193801) (res := 2.465022)
    (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
  have ⟨hs0, hs⟩ := sin_bounds_direct (x := 0.9022) (sl := 0) (sh := 0.784694)
    (by norm_num) (by norm_num) (by norm_num [sinPoly9]) (by norm_num [sinPoly9])
  rw [exampleF_apply]
  have hmul : Real.exp 0.9022 * Real.sin 0.9022 ≤ 2.465022 * 0.784694 := by gcongr
  linarith [show (2.465022 : ℝ) * 0.784694 < 1.93440 by norm_num]

private lemma exampleF_090225_gt : 1.93444 < exampleF 0.90225 := by
  have he := exp_ge_of_div8 (x := 0.90225) (lo := 1.1193870) (res := 2.46514)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
  have ⟨hs, _⟩ := sin_bounds_direct (x := 0.90225) (sl := 0.784720) (sh := 1)
    (by norm_num) (by norm_num) (by norm_num [sinPoly9]) (by norm_num [sinPoly9])
  rw [exampleF_apply]
  have hmul : (2.46514 : ℝ) * 0.784720 ≤ Real.exp 0.90225 * Real.sin 0.90225 := by gcongr
  linarith [show (1.93444 : ℝ) < 2.46514 * 0.784720 by norm_num]

private lemma exampleF_30498_gt : 1.93444 < exampleF 3.0498 := by
  have he := exp_ge_of_div8 (x := 3.0498) (lo := 1.4640769) (res := 21.11111)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
  have ⟨hs, _⟩ := sin_bounds_pi_sub (x := 3.0498) (sl := 0.091663) (sh := 1)
    (by norm_num) (by norm_num) (by norm_num [sinPoly9]) (by norm_num [sinPoly9])
  rw [exampleF_apply]
  have hmul : (21.11111 : ℝ) * 0.091663 ≤ Real.exp 3.0498 * Real.sin 3.0498 := by gcongr
  linarith [show (1.93444 : ℝ) < 21.11111 * 0.091663 by norm_num]

private lemma exampleF_304985_lt : exampleF 3.04985 < 1.93440 := by
  have he := exp_le_of_div8 (x := 3.04985) (hi := 1.4640862) (res := 21.112186)
    (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
  have ⟨hs0, hs⟩ := sin_bounds_pi_sub (x := 3.04985) (sl := 0) (sh := 0.091615)
    (by norm_num) (by norm_num) (by norm_num [sinPoly9]) (by norm_num [sinPoly9])
  rw [exampleF_apply]
  have hmul : Real.exp 3.04985 * Real.sin 3.04985 ≤ 21.112186 * 0.091615 := by gcongr
  linarith [show (21.112186 : ℝ) * 0.091615 < 1.93440 by norm_num]

/-- Existence of the lower root $\xi_1 \in (0.9022, 0.90225)$ for $x_z = 10^{-5}$. -/
theorem exists_root_left_mem_Ioo :
    ∃ ξ ∈ Set.Ioo (0.9022 : ℝ) 0.90225, exampleF ξ = exampleTargetRatio 1e-5 := by
  have h1 : exampleF 0.9022 < exampleTargetRatio 1e-5 :=
    exampleF_09022_lt.trans exampleTargetRatio_at_xz_gt
  have h2 : exampleTargetRatio 1e-5 < exampleF 0.90225 :=
    exampleTargetRatio_at_xz_lt.trans exampleF_090225_gt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc (by norm_num : (0.9022 : ℝ) ≤ 0.90225)
    contDiff_exampleF.continuous.continuousOn ⟨h1.le, h2.le⟩
  refine ⟨ξ, ⟨lt_of_le_of_ne hξ_mem.1 ?_, lt_of_le_of_ne hξ_mem.2 ?_⟩, hξ_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- Uniqueness and existence of the lower root on $[0, 3\pi/4]$. -/
theorem existsUnique_root_left :
    ∃! ξ ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 4), exampleF ξ = exampleTargetRatio 1e-5 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_root_left_mem_Ioo
  have hξ_icc : ξ ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 4) :=
    ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2, Real.pi_gt_d6]⟩
  refine ⟨ξ, ⟨hξ_icc, hξ_eq⟩, fun η ⟨hη_icc, hη_eq⟩ ↦ ?_⟩
  exact strictMonoOn_exampleF_Icc_left.injOn hη_icc hξ_icc (hη_eq.trans hξ_eq.symm)

/-- Localization of the unique lower root on $[0, 3\pi/4]$ inside $(0.9022, 0.90225)$. -/
theorem root_left_mem_Ioo {ξ : ℝ} (hξ_icc : ξ ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 4))
    (hξ_eq : exampleF ξ = exampleTargetRatio 1e-5) : ξ ∈ Set.Ioo (0.9022 : ℝ) 0.90225 := by
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_root_left_mem_Ioo
  have hξ₁_icc : ξ₁ ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 4) :=
    ⟨by linarith [hξ₁_mem.1], by linarith [hξ₁_mem.2, Real.pi_gt_d6]⟩
  rwa [strictMonoOn_exampleF_Icc_left.injOn hξ_icc hξ₁_icc (hξ_eq.trans hξ₁_eq.symm)]

theorem abs_root_left_sub_lt {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0.9022 : ℝ) 0.90225) :
    |ξ - 0.9022| < 5e-5 := by
  rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2]

/-- Existence of the upper root $\xi_2 \in (3.0498, 3.04985)$ for $x_z = 10^{-5}$. -/
theorem exists_root_right_mem_Ioo :
    ∃ ξ ∈ Set.Ioo (3.0498 : ℝ) 3.04985, exampleF ξ = exampleTargetRatio 1e-5 := by
  have h1 : exampleTargetRatio 1e-5 < exampleF 3.0498 :=
    exampleTargetRatio_at_xz_lt.trans exampleF_30498_gt
  have h2 : exampleF 3.04985 < exampleTargetRatio 1e-5 :=
    exampleF_304985_lt.trans exampleTargetRatio_at_xz_gt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' (by norm_num : (3.0498 : ℝ) ≤ 3.04985)
    contDiff_exampleF.continuous.continuousOn ⟨h2.le, h1.le⟩
  refine ⟨ξ, ⟨lt_of_le_of_ne hξ_mem.1 ?_, lt_of_le_of_ne hξ_mem.2 ?_⟩, hξ_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- Uniqueness and existence of the upper root on $[3\pi/4, 3\pi/2]$. -/
theorem existsUnique_root_right :
    ∃! ξ ∈ Set.Icc (3 * Real.pi / 4) exampleX1, exampleF ξ = exampleTargetRatio 1e-5 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_root_right_mem_Ioo
  have hξ_icc : ξ ∈ Set.Icc (3 * Real.pi / 4) exampleX1 :=
    ⟨by linarith [hξ_mem.1, Real.pi_lt_d6], by linarith [hξ_mem.2, exampleX1_gt]⟩
  refine ⟨ξ, ⟨hξ_icc, hξ_eq⟩, fun η ⟨hη_icc, hη_eq⟩ ↦ ?_⟩
  exact strictAntiOn_exampleF_Icc_right.injOn hη_icc hξ_icc (hη_eq.trans hξ_eq.symm)

/-- Localization of the unique upper root on $[3\pi/4, 3\pi/2]$ inside $(3.0498, 3.04985)$. -/
theorem root_right_mem_Ioo {ξ : ℝ} (hξ_icc : ξ ∈ Set.Icc (3 * Real.pi / 4) exampleX1)
    (hξ_eq : exampleF ξ = exampleTargetRatio 1e-5) : ξ ∈ Set.Ioo (3.0498 : ℝ) 3.04985 := by
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_root_right_mem_Ioo
  have hξ₂_icc : ξ₂ ∈ Set.Icc (3 * Real.pi / 4) exampleX1 :=
    ⟨by linarith [hξ₂_mem.1, Real.pi_lt_d6], by linarith [hξ₂_mem.2, exampleX1_gt]⟩
  rwa [strictAntiOn_exampleF_Icc_right.injOn hξ_icc hξ₂_icc (hξ_eq.trans hξ₂_eq.symm)]

theorem abs_root_right_sub_lt {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (3.0498 : ℝ) 3.04985) :
    |ξ - 3.0498| < 5e-5 := by
  rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2]

/-! ### Branch Rejection, Maximum Error, Spline Bound, and Integral Bound -/

/-- Negative-domain value confirming the lower-branch ODE trajectory crosses $f(-\pi/4) < -0.3$
when $\xi(x) < 0$. -/
theorem exampleF_negQuarter_lt : exampleF (-Real.pi / 4) < -0.3 := by
  have he_pi4 : Real.exp (Real.pi / 4) ≤ 2.1940 :=
    (Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d6])).trans
      (exp_le_of_div8 (x := 0.7854) (hi := 1.1032) (res := 2.1940) (by norm_num) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num))
  have he_neg : 1 / 2.1940 ≤ Real.exp (-Real.pi / 4) := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) he_pi4
  have hsqrt2 : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsin : Real.sin (-Real.pi / 4) < -0.707 := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
    linarith
  rw [exampleF_apply]
  have hprod : Real.exp (-Real.pi / 4) * Real.sin (-Real.pi / 4) ≤
      (1 / 2.1940) * (-0.707) := by nlinarith [he_neg, hsin, Real.exp_pos (-Real.pi / 4)]
  linarith [show (1 / 2.1940 : ℝ) * (-0.707) < -0.3 by norm_num]

private lemma exampleH3_bounds_at {x hl hh : ℝ} (hx : 0 ≤ x)
    (hhl : hl ≤ -2.840287 * x ^ 3 + 8.159470 * x ^ 2 + x)
    (hhh : -2.840276 * x ^ 3 + 8.159499 * x ^ 2 + x ≤ hh) :
    hl ≤ exampleH3 x ∧ exampleH3 x ≤ hh := by
  have ⟨ha_lo, ha_hi⟩ := exampleA_bounds
  have ⟨hb_lo, hb_hi⟩ := exampleB_bounds
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  have hx2 : 0 ≤ x ^ 2 := pow_nonneg hx 2
  rw [exampleH3_apply]
  exact ⟨by nlinarith only [ha_lo, hb_lo, hx3, hx2, hhl],
    by nlinarith only [ha_hi, hb_hi, hx3, hx2, hhh]⟩

private lemma exampleF_le_peak_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ exampleX1) :
    exampleF x ≤ 7.5 := by
  have hpeak_le : exampleF x ≤ exampleF (3 * Real.pi / 4) := by
    rcases le_or_gt x (3 * Real.pi / 4) with h | h
    · exact strictMonoOn_exampleF_Icc_left.monotoneOn ⟨hx0, h⟩ ⟨by positivity, le_rfl⟩ h
    · exact strictAntiOn_exampleF_Icc_right.antitoneOn
        ⟨le_rfl, by rw [exampleX1_def]; linarith [Real.pi_pos]⟩ ⟨h.le, hx1⟩ h.le
  have he_pk : Real.exp (3 * Real.pi / 4) ≤ 10.5516 :=
    (Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d6])).trans
      (exp_le_of_div8 (x := 2.3562) (hi := 1.3425) (res := 10.5516) (by norm_num) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num))
  have hs_pk : Real.sin (3 * Real.pi / 4) < 0.7075 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
    have hsqrt2 : Real.sqrt 2 < 1.415 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hs0 : 0 ≤ Real.sin (3 * Real.pi / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  simp only [exampleF_apply] at hpeak_le ⊢
  have hpk : Real.exp (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4) ≤ 7.5 := by
    nlinarith only [he_pk, hs_pk, hs0, Real.exp_pos (3 * Real.pi / 4)]
  exact hpeak_le.trans hpk

private lemma exampleH3Deriv_antitoneOn :
    AntitoneOn (fun x ↦ 3 * exampleA * x ^ 2 + 2 * exampleB * x + 1) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hd : HasDerivAt (fun t ↦ 3 * exampleA * t ^ 2 + 2 * exampleB * t + 1)
      (6 * exampleA * x + 2 * exampleB) x := by
    have h1 : HasDerivAt (fun t ↦ 3 * exampleA * t ^ 2) (6 * exampleA * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (3 * exampleA) using 1; ring
    have h2 : HasDerivAt (fun t ↦ 2 * exampleB * t) (2 * exampleB) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * exampleB)
    convert (h1.fun_add h2).fun_add (hasDerivAt_const x 1) using 1; ring
  rw [hd.deriv]
  have hx1 : (1 : ℝ) < x := hx
  have ⟨_, ha_hi⟩ := exampleA_bounds; have ⟨_, hb_hi⟩ := exampleB_bounds
  nlinarith only [hx1, ha_hi, hb_hi]

private lemma exampleH3_monoOn_Icc : MonotoneOn exampleH3 (Set.Icc 0 1.9) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by rw [exampleH3_def]; fun_prop)
    (by rw [exampleH3_def]; fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rcases hx with ⟨hx0, hx1⟩
  rw [(hasDerivAt_exampleH3 x).deriv]
  have ⟨ha_lo, _⟩ := exampleA_bounds; have ⟨hb_lo, _⟩ := exampleB_bounds
  rcases le_or_gt x 1 with h_le | h_gt
  · have hlin : 0 ≤ 3 * exampleA * x + 2 * exampleB :=
      by nlinarith only [hx0, h_le, ha_lo, hb_lo]
    linarith [mul_nonneg hx0.le hlin]
  · have hanti := exampleH3Deriv_antitoneOn h_gt.le (by norm_num : (1 : ℝ) ≤ 1.9) hx1.le
    have h19 : 0 ≤ 3 * exampleA * 1.9 ^ 2 + 2 * exampleB * 1.9 + 1 := by
      nlinarith only [ha_lo, hb_lo]
    linarith

private lemma exampleH3_antiOn_Ici : AntitoneOn exampleH3 (Set.Ici 2.0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 2.0) (by rw [exampleH3_def]; fun_prop)
    (by rw [exampleH3_def]; fun_prop) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_exampleH3 x).deriv]
  have hx2 : (2.0 : ℝ) < x := hx
  have ⟨_, ha_hi⟩ := exampleA_bounds; have ⟨_, hb_hi⟩ := exampleB_bounds
  have hanti := exampleH3Deriv_antitoneOn (by norm_num : (1 : ℝ) ≤ 2.0)
    (Set.mem_Ici.mpr (by linarith [hx2])) hx2.le
  have h20 : 3 * exampleA * 2.0 ^ 2 + 2 * exampleB * 2.0 + 1 ≤ 0 := by
    nlinarith only [ha_hi, hb_hi]
  linarith

private lemma exampleH3_ge_min_of_Icc {u v x : ℝ} (hu : 1 ≤ u) (hux : u ≤ x) (hxv : x ≤ v) :
    min (exampleH3 u) (exampleH3 v) ≤ exampleH3 x := by
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have hux' : u < x := lt_of_le_of_ne hux (by rintro rfl; linarith [hlt.1])
  have hxv' : x < v := lt_of_le_of_ne hxv (by rintro rfl; linarith [hlt.2])
  have hcont : ContinuousOn exampleH3 (Set.Icc u v) := by rw [exampleH3_def]; fun_prop
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope exampleH3
    (fun t ↦ 3 * exampleA * t ^ 2 + 2 * exampleB * t + 1) hux'
    (hcont.mono (Set.Icc_subset_Icc_right hxv)) fun t _ ↦ hasDerivAt_exampleH3 t
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope exampleH3
    (fun t ↦ 3 * exampleA * t ^ 2 + 2 * exampleB * t + 1) hxv'
    (hcont.mono (Set.Icc_subset_Icc_left hux)) fun t _ ↦ hasDerivAt_exampleH3 t
  have hneg : 3 * exampleA * c₁ ^ 2 + 2 * exampleB * c₁ + 1 < 0 := by
    rw [hslope₁]; exact div_neg_of_neg_of_pos (sub_neg.mpr hlt.1) (sub_pos.mpr hux')
  have hpos : 0 < 3 * exampleA * c₂ ^ 2 + 2 * exampleB * c₂ + 1 := by
    rw [hslope₂]; exact div_pos (sub_pos.mpr hlt.2) (sub_pos.mpr hxv')
  have hanti := exampleH3Deriv_antitoneOn (hu.trans hc₁.1.le) (hu.trans (hux'.le.trans hc₂.1.le))
    (hc₁.2.le.trans hc₂.1.le)
  linarith

private lemma exp_le_one_add_sq_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / m.factorial = 1 + x + x ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; ring
  rw [hsum] at hb
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  norm_num [Nat.factorial] at hb
  linarith [sq_nonneg x]

private lemma examplePolyB_ge_on_25_275 {x : ℝ} (hx1 : 2.5 ≤ x) (hx2 : x ≤ 2.75) :
    (29.1 : ℝ) ≤ examplePolyB x := by
  rw [examplePolyB_eq, show x ^ 2 * (x - exampleX1) ^ 2 = (x * (exampleX1 - x)) ^ 2 by ring]
  have hx1_gt := exampleX1_gt
  have hprod_eq : x * (exampleX1 - x) = (exampleX1 / 2) ^ 2 - (x - exampleX1 / 2) ^ 2 := by ring
  have h275_eq : 2.75 * (exampleX1 - 2.75) =
      (exampleX1 / 2) ^ 2 - (2.75 - exampleX1 / 2) ^ 2 := by ring
  have hhalf : exampleX1 / 2 < 2.5 := by linarith [exampleX1_lt]
  have hsq : (x - exampleX1 / 2) ^ 2 ≤ (2.75 - exampleX1 / 2) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hge : 2.75 * (4.712388 - 2.75) ≤ x * (exampleX1 - x) := by linarith
  have hpow : (2.75 * (4.712388 - 2.75)) ^ 2 ≤ (x * (exampleX1 - x)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hge 2
  linarith [show (29.1 : ℝ) ≤ (2.75 * (4.712388 - 2.75)) ^ 2 by norm_num]

private lemma exampleF_lo_direct {x elo sl fl : ℝ} (hx0 : 0 ≤ x) (hx5 : x ≤ 5) (helo0 : 0 ≤ elo)
    (hsl0 : 0 ≤ sl) (helo : elo ≤ expPoly9 (x / 8) - (x / 8) ^ 9 / 326592)
    (hsl : sl ≤ sinPoly9 x - x ^ 9 / 181440) (hfl : fl ≤ elo ^ 8 * sl) : fl ≤ exampleF x := by
  have he := exp_ge_of_div8 hx0 (by linarith) helo0 helo (le_refl _)
  have hs := (sin_bounds_direct hx0 hx5 hsl (le_refl _)).1
  rw [exampleF_apply]
  exact hfl.trans (mul_le_mul he hs hsl0 (Real.exp_pos _).le)

private lemma exampleF_lo_pi_sub {x elo sl fl : ℝ} (hx1 : 1.58 ≤ x) (hx2 : x ≤ 3.141592)
    (helo0 : 0 ≤ elo) (hsl0 : 0 ≤ sl) (helo : elo ≤ expPoly9 (x / 8) - (x / 8) ^ 9 / 326592)
    (hsl : sl ≤ sinPoly9 (3.141592 - x) - (3.141592 - x) ^ 9 / 181440)
    (hfl : fl ≤ elo ^ 8 * sl) : fl ≤ exampleF x := by
  have he := exp_ge_of_div8 (by linarith) (by linarith) helo0 helo (le_refl _)
  have hs := (sin_bounds_pi_sub hx1 hx2 hsl (le_refl _)).1
  rw [exampleF_apply]
  exact hfl.trans (mul_le_mul he hs hsl0 (Real.exp_pos _).le)

private lemma exampleF_hi_pi_sub {x ehi sh fh : ℝ} (hx1 : 1.58 ≤ x) (hx2 : x ≤ 3.141592)
    (hehi : expPoly9 (x / 8) + (x / 8) ^ 9 / 326592 ≤ ehi)
    (hsh : sinPoly9 (3.141593 - x) + (3.141593 - x) ^ 9 / 181440 ≤ sh)
    (hfh : ehi ^ 8 * sh ≤ fh) : exampleF x ≤ fh := by
  have he := exp_le_of_div8 (by linarith) (by linarith) hehi (le_refl _)
  have hs := (sin_bounds_pi_sub hx1 hx2 (le_refl _) hsh).2
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (hx2.trans Real.pi_gt_d6.le)
  have hle : 0 ≤ ehi ^ 8 := (Real.exp_pos x).le.trans he
  rw [exampleF_apply]
  exact (mul_le_mul he hs hs0 hle).trans hfh

private lemma exampleF_lo_sub_pi {x ehi sl fl : ℝ} (hx1 : 3.141593 ≤ x) (hx2 : x ≤ 4.71)
    (hehi : expPoly9 (x / 8) + (x / 8) ^ 9 / 326592 ≤ ehi)
    (hsl : -(sinPoly9 (x - 3.141592) + (x - 3.141592) ^ 9 / 181440) ≥ sl)
    (hfl : fl ≤ ehi ^ 8 * sl) : fl ≤ exampleF x := by
  have he := exp_le_of_div8 (by linarith) (by linarith) hehi (le_refl _)
  have hs := (sin_bounds_sub_pi hx1 hx2 hsl (le_refl _)).1
  have hs0 : Real.sin x ≤ 0 := by
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_lt_d6])
      (by linarith [Real.pi_gt_d6] : x - Real.pi ≤ Real.pi)
    have hneg : Real.sin x = -Real.sin (x - Real.pi) := by simp [Real.sin_sub_pi]
    linarith
  rw [exampleF_apply]
  nlinarith only [he, hs, hs0, Real.exp_pos x, hfl]

private lemma exampleF_hi_sub_pi {x elo sh fh : ℝ} (hx1 : 3.141593 ≤ x) (hx2 : x ≤ 4.71)
    (helo0 : 0 ≤ elo) (helo : elo ≤ expPoly9 (x / 8) - (x / 8) ^ 9 / 326592)
    (hsh : -(sinPoly9 (x - 3.141593) - (x - 3.141593) ^ 9 / 181440) ≤ sh)
    (hsh0 : sh ≤ 0) (hfh : elo ^ 8 * sh ≤ fh) : exampleF x ≤ fh := by
  have he := exp_ge_of_div8 (by linarith) (by linarith) helo0 helo (le_refl _)
  have hs := (sin_bounds_sub_pi hx1 hx2 (le_refl _) hsh).2
  rw [exampleF_apply]
  have he0 : 0 ≤ elo ^ 8 := pow_nonneg helo0 8
  nlinarith only [he, hs, hsh0, he0, hfh]

private lemma exampleDelta_nonpos_on_0_25 :
    ∀ x ∈ Set.Icc (0 : ℝ) 2.5, exampleDelta x ≤ 0 := by
  intro x ⟨hx0, hx25⟩
  have hx1_mem : x ≤ exampleX1 := by linarith [exampleX1_gt]
  rw [exampleDelta_apply]
  rcases le_or_gt x 1 with h1 | h1
  · have he := exp_le_one_add_sq_on_unit hx0 h1
    have hs : Real.sin x ≤ x := Real.sin_le hx0
    have hs0 : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_d2])
    have hf : exampleF x ≤ x * (1 + x + x ^ 2) := by
      rw [exampleF_apply]; nlinarith only [he, hs, hs0, Real.exp_pos x]
    have ⟨ha_lo, _⟩ := exampleA_bounds; have ⟨hb_lo, _⟩ := exampleB_bounds
    have hquad : 0 ≤ (exampleA - 1) * x + (exampleB - 1) := by
      nlinarith only [hx0, h1, ha_lo, hb_lo]
    have hh : x * (1 + x + x ^ 2) ≤ exampleH3 x := by
      rw [exampleH3_apply]; nlinarith only [hquad, sq_nonneg x]
    linarith
  · rcases le_or_gt x 1.5 with h15 | h15
    · have he : Real.exp x ≤ 4.484 :=
        (Real.exp_le_exp.mpr h15).trans (exp_le_of_div8 (x := 1.5) (hi := 1.2063) (res := 4.484)
          (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num))
      have hf : exampleF x ≤ 4.484 := by
        rw [exampleF_apply]; nlinarith only [he, Real.sin_le_one x, Real.exp_pos x]
      have hh1 := (exampleH3_bounds_at (x := 1) (hl := 6.319) (hh := 6.4) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hh := exampleH3_monoOn_Icc ⟨by norm_num, by norm_num⟩ ⟨hx0, by linarith⟩ h1.le
      linarith
    · have hf := exampleF_le_peak_of_mem_Icc hx0 hx1_mem
      have hh15 := (exampleH3_bounds_at (x := 1.5) (hl := 10.27) (hh := 10.3) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hh25 := (exampleH3_bounds_at (x := 2.5) (hl := 9.11) (hh := 9.2) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hh := exampleH3_ge_min_of_Icc (u := 1.5) (v := 2.5) (by norm_num) h15.le hx25
      have hh_min : 9.11 ≤ min (exampleH3 1.5) (exampleH3 2.5) := le_min (by linarith) hh25
      linarith

private lemma exampleDelta_le_131_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 2.75, exampleDelta x ≤ 1.31 := by
  intro x ⟨hx0, hx275⟩
  rcases le_or_gt x 2.5 with h25 | h25
  · exact (exampleDelta_nonpos_on_0_25 x ⟨hx0, h25⟩).trans (by norm_num)
  · have hx1_mem : x ≤ exampleX1 := by linarith [exampleX1_gt]
    have hf_anti_34 : 3 * Real.pi / 4 < 2.5 := by linarith [Real.pi_lt_d6]
    rw [exampleDelta_apply]
    rcases le_or_gt x 2.65 with h265 | h265
    · have hf_le := strictAntiOn_exampleF_Icc_right.antitoneOn
        ⟨hf_anti_34.le, by linarith [exampleX1_gt]⟩ ⟨by linarith, hx1_mem⟩ h25.le
      have hf25 := exampleF_hi_pi_sub (x := 2.5) (ehi := 1.366838) (sh := 0.598473) (fh := 7.291)
        (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num [sinPoly9]) (by norm_num)
      have hh_le := exampleH3_antiOn_Ici (by linarith : (2.0 : ℝ) ≤ x) (by norm_num) h265
      have hh265 := (exampleH3_bounds_at (x := 2.65) (hl := 7.093) (hh := 7.1)
        (by norm_num) (by norm_num) (by norm_num)).1
      linarith
    · have hf_le := strictAntiOn_exampleF_Icc_right.antitoneOn
        ⟨by linarith, by linarith [exampleX1_gt]⟩ ⟨by linarith, hx1_mem⟩ h265.le
      have hf265 := exampleF_hi_pi_sub (x := 2.65) (ehi := 1.392708) (sh := 0.472031)
        (fh := 6.682) (by norm_num) (by norm_num) (by norm_num [expPoly9])
        (by norm_num [sinPoly9]) (by norm_num)
      have hh_le := exampleH3_antiOn_Ici (by linarith : (2.0 : ℝ) ≤ x) (by norm_num) hx275
      have hh275 := (exampleH3_bounds_at (x := 2.75) (hl := 5.386) (hh := 5.4)
        (by norm_num) (by norm_num) (by norm_num)).1
      linarith

/-- Lower bound $-0.28 \le \mathrm{exampleTargetRatio}(x)$ on $(0, 2.75]$, showing that the
first root $\xi_1 \approx 0.9022$ cannot avoid hitting negative values if integrated onward. -/
theorem exampleTargetRatio_ge_on_Ioc :
    ∀ x ∈ Set.Ioc (0 : ℝ) 2.75, -0.28 ≤ exampleTargetRatio x := by
  intro x ⟨hx0, hx275⟩
  have hx_mem : x ∈ Set.Ioo 0 exampleX1 := ⟨hx0, by linarith [exampleX1_gt]⟩
  have hB_pos : 0 < examplePolyB x := examplePolyB_pos_of_mem_Ioo hx_mem
  rw [exampleTargetRatio_apply, le_div_iff₀ hB_pos]
  rcases le_or_gt x 2.5 with h25 | h25
  · have hd0 := exampleDelta_nonpos_on_0_25 x ⟨hx0.le, h25⟩
    nlinarith only [hd0, hB_pos]
  · have hd := exampleDelta_le_131_on_Icc x ⟨hx0.le, hx275⟩
    have hB29 := examplePolyB_ge_on_25_275 h25.le hx275
    nlinarith only [hd, hB29]

/-- At $x = 2.75$, the target ratio is already strictly negative, forcing any continuous Rolle
branch starting from $\xi_1 \approx 0.9022$ below $0$ by $x = 2.75$. -/
theorem exampleTargetRatio_275_lt_zero : exampleTargetRatio 2.75 < 0 := by
  have hx_mem : (2.75 : ℝ) ∈ Set.Ioo 0 exampleX1 := ⟨by norm_num, by linarith [exampleX1_gt]⟩
  have hB_pos : 0 < examplePolyB 2.75 := examplePolyB_pos_of_mem_Ioo hx_mem
  have hf275 := exampleF_lo_pi_sub (x := 2.75) (elo := 1.410226) (sl := 0.381660) (fl := 5.970)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
    (by norm_num [sinPoly9]) (by norm_num)
  have hh275 := (exampleH3_bounds_at (x := 2.75) (hl := 5.3) (hh := 5.388) (by norm_num)
    (by norm_num) (by norm_num)).2
  rw [exampleTargetRatio_apply, div_neg_iff]
  right
  refine ⟨?_, hB_pos⟩
  rw [exampleDelta_apply]; linarith

/-- Lower bound confirming maximum Hermite error exceeds $7.039$ near $x = 3.6785$ (line 300:
$7.04$). -/
theorem abs_exampleDelta_max_lower : 7.039 < |exampleDelta 3.6785| := by
  have hf := exampleF_lo_sub_pi (x := 3.6785) (ehi := 1.583778) (sl := -0.511482)
    (fl := -20.24815) (by norm_num) (by norm_num) (by norm_num [expPoly9])
    (by norm_num [sinPoly9]) (by norm_num)
  have hh := (exampleH3_bounds_at (x := 3.6785) (hl := -27.289) (hh := -27.28743)
    (by norm_num) (by norm_num) (by norm_num)).2
  rw [exampleDelta_apply]
  exact (by linarith : 7.039 < exampleF 3.6785 - exampleH3 3.6785).trans_le (le_abs_self _)

private lemma hasDerivAt_exampleDelta (x : ℝ) :
    HasDerivAt exampleDelta
      (Real.exp x * (Real.sin x + Real.cos x) - (3 * exampleA * x ^ 2 + 2 * exampleB * x + 1))
      x := by
  rw [exampleDelta_def]
  exact (hasDerivAt_exampleF x).fun_sub (hasDerivAt_exampleH3 x)

private lemma hasDerivAt_exampleDeltaDeriv (x : ℝ) :
    HasDerivAt
      (fun t ↦ Real.exp t * (Real.sin t + Real.cos t) -
        (3 * exampleA * t ^ 2 + 2 * exampleB * t + 1))
      (2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB)) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp t * (Real.sin t + Real.cos t))
      (2 * Real.exp x * Real.cos x) x := by
    convert (Real.hasDerivAt_exp x).fun_mul
      ((Real.hasDerivAt_sin x).fun_add (Real.hasDerivAt_cos x)) using 1; ring
  have h2a : HasDerivAt (fun t ↦ 3 * exampleA * t ^ 2) (6 * exampleA * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (3 * exampleA) using 1; ring
  have h2b : HasDerivAt (fun t ↦ 2 * exampleB * t) (2 * exampleB) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * exampleB)
  have h2 : HasDerivAt (fun t ↦ 3 * exampleA * t ^ 2 + 2 * exampleB * t + 1)
      (6 * exampleA * x + 2 * exampleB) x := by
    convert (h2a.fun_add h2b).fun_add (hasDerivAt_const x 1) using 1; ring
  exact h1.fun_sub h2

private lemma deltaDeriv_antitoneOn_of_d2_nonpos {u v : ℝ}
    (hd2 : ∀ x ∈ Set.Icc u v, 2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB) ≤ 0) :
    AntitoneOn (fun t ↦ Real.exp t * (Real.sin t + Real.cos t) -
        (3 * exampleA * t ^ 2 + 2 * exampleB * t + 1)) (Set.Icc u v) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc u v) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_exampleDeltaDeriv x).deriv]
  exact hd2 x ⟨hx.1.le, hx.2.le⟩

private lemma deltaDeriv_monotoneOn_of_d2_nonneg {u v : ℝ}
    (hd2 : ∀ x ∈ Set.Icc u v, 0 ≤ 2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB)) :
    MonotoneOn (fun t ↦ Real.exp t * (Real.sin t + Real.cos t) -
        (3 * exampleA * t ^ 2 + 2 * exampleB * t + 1)) (Set.Icc u v) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc u v) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_exampleDeltaDeriv x).deriv]
  exact hd2 x ⟨hx.1.le, hx.2.le⟩

private lemma cos_monoOn_pi_two_pi : MonotoneOn Real.cos (Set.Icc Real.pi (2 * Real.pi)) := by
  intro x hx y hy hxy
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (x := x - Real.pi) (y := y - Real.pi)
    (by linarith [hx.1]) (by linarith [hy.2]) (by linarith)
  have hx_eq : Real.cos x = -Real.cos (x - Real.pi) := by simp [Real.cos_sub_pi]
  have hy_eq : Real.cos y = -Real.cos (y - Real.pi) := by simp [Real.cos_sub_pi]
  linarith

private lemma d2_nonpos_sub_pi {u v elo res_e ch : ℝ} (hu : 3.141593 ≤ u) (hv : v ≤ 4.71)
    (huv : u ≤ v) (helo0 : 0 ≤ elo)
    (helo : elo ≤ expPoly9 (u / 8) - (u / 8) ^ 9 / 326592) (hres_e : res_e ≤ elo ^ 8)
    (hch : -(cosPoly10 (v - 3.141592) - (v - 3.141592) ^ 10 / 1814400) ≤ ch) (hch0 : ch ≤ 0)
    (hc_ineq : 2 * res_e * ch - (6 * (-2.840287) * v + 2 * 8.159470) ≤ 0) :
    ∀ x ∈ Set.Icc u v, 2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB) ≤ 0 := by
  intro x ⟨hux, hxv⟩
  have he_x : res_e ≤ Real.exp x :=
    (exp_ge_of_div8 (by linarith) (by linarith) helo0 helo hres_e).trans
      (Real.exp_le_exp.mpr hux)
  have hc_v : Real.cos v ≤ ch := (cos_bounds_sub_pi (by linarith) hv (le_refl _) hch).2
  have hc_x : Real.cos x ≤ ch :=
    (cos_monoOn_pi_two_pi ⟨by linarith [Real.pi_lt_d6], by linarith [Real.pi_gt_d6]⟩
      ⟨by linarith [Real.pi_lt_d6], by linarith [Real.pi_gt_d6]⟩ hxv).trans hc_v
  have h2ec : 2 * Real.exp x * Real.cos x ≤ 2 * res_e * ch := by
    nlinarith only [he_x, hc_x, hch0, Real.exp_pos x]
  have ⟨ha_lo, _⟩ := exampleA_bounds; have ⟨hb_lo, _⟩ := exampleB_bounds
  have hlin : 6 * (-2.840287) * v + 2 * 8.159470 ≤ 6 * exampleA * x + 2 * exampleB := by
    nlinarith only [ha_lo, hb_lo, hxv, hu, hux]
  linarith

private lemma d2_nonpos_30_pi :
    ∀ x ∈ Set.Icc (3.0 : ℝ) 3.141593,
      2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB) ≤ 0 := by
  intro x ⟨hx3, hxpi⟩
  have he_x : 20.075 ≤ Real.exp x :=
    (exp_ge_of_div8 (x := 3.0) (lo := 1.454991) (res := 20.075) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [expPoly9]) (by norm_num)).trans (Real.exp_le_exp.mpr hx3)
  have hc_x : Real.cos x ≤ -0.989 := by
    rcases le_or_gt x Real.pi with hle | hgt
    · have hc3 : Real.cos 3.0 ≤ -0.989 := by
        have h1 : Real.cos 0.142 ≤ Real.cos (Real.pi - 3.0) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_gt_d6])
            (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_lt_d6])
        have hcb := Real.cos_bound (x := (0.142 : ℝ)) (by norm_num)
        rw [show |(0.142 : ℝ)| = 0.142 by norm_num] at hcb
        have hpi_sub : Real.cos (3.0 : ℝ) = -Real.cos (Real.pi - 3.0) := by simp [Real.cos_pi_sub]
        linarith [(abs_sub_le_iff.1 hcb).2,
          show (0.989 : ℝ) ≤ 1 - 0.142 ^ 2 / 2 - 0.142 ^ 4 * (5 / 96) by norm_num]
      exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hle hx3).trans hc3
    · have hsub : 0 ≤ x - Real.pi ∧ x - Real.pi ≤ 0.001 :=
        ⟨by linarith, by linarith [Real.pi_gt_d6]⟩
      have hcb := Real.cos_bound (x := x - Real.pi) (by rw [abs_of_nonneg hsub.1]; linarith)
      rw [abs_of_nonneg hsub.1] at hcb
      have hpow4 : (x - Real.pi) ^ 4 ≤ 0.001 ^ 4 :=
        (pow_le_pow_left₀ hsub.1 hsub.2 4).trans (by norm_num)
      have hsq : (x - Real.pi) ^ 2 ≤ 0.001 ^ 2 := by nlinarith
      have hneg : Real.cos x = -Real.cos (x - Real.pi) := by simp [Real.cos_sub_pi]
      linarith [(abs_sub_le_iff.1 hcb).2,
        show (0.99 : ℝ) ≤ 1 - 0.001 ^ 2 / 2 - 0.001 ^ 4 * (5 / 96) by norm_num]
  have ⟨ha_lo, _⟩ := exampleA_bounds; have ⟨hb_lo, _⟩ := exampleB_bounds
  nlinarith only [he_x, hc_x, ha_lo, hb_lo, hx3, hxpi]

private lemma sin_add_cos_monoOn :
    MonotoneOn (fun x ↦ Real.sin x + Real.cos x) (Set.Icc (5 * Real.pi / 4) (3 * Real.pi / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun t ↦ Real.sin t + Real.cos t) (Real.cos x - Real.sin x) x :=
    (Real.hasDerivAt_sin x).fun_add (Real.hasDerivAt_cos x)
  rw [hd.deriv]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 2 - (x - Real.pi))
    (y := x - Real.pi) (by linarith [hx.2]) (by linarith [hx.2, Real.pi_pos]) (by linarith [hx.1])
  rw [Real.cos_pi_div_two_sub] at hcos
  have hsin_eq : Real.sin x = -Real.sin (x - Real.pi) := by simp [Real.sin_sub_pi]
  have hcos_eq : Real.cos x = -Real.cos (x - Real.pi) := by simp [Real.cos_sub_pi]
  linarith

private lemma d2_nonpos_314_36 : ∀ x ∈ Set.Icc (3.141593 : ℝ) 3.6,
    2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB) ≤ 0 := by
  intro x hx
  rcases le_or_gt x 3.4 with h34 | h34
  · exact d2_nonpos_sub_pi (u := 3.141593) (v := 3.4) (elo := 1.4809) (res_e := 23.13)
      (ch := -0.9667) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expPoly9]) (by norm_num) (by norm_num [cosPoly10]) (by norm_num)
      (by norm_num) x ⟨hx.1, h34⟩
  · exact d2_nonpos_sub_pi (u := 3.4) (v := 3.6) (elo := 1.529590) (res_e := 29.94)
      (ch := -0.8967) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expPoly9]) (by norm_num) (by norm_num [cosPoly10]) (by norm_num)
      (by norm_num) x ⟨h34.le, hx.2⟩

private lemma d2_nonpos_36_376 : ∀ x ∈ Set.Icc (3.6 : ℝ) 3.76,
    2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB) ≤ 0 :=
  d2_nonpos_sub_pi (u := 3.6) (v := 3.76) (elo := 1.568312) (res_e := 36.59)
    (ch := -0.8148) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num) (by norm_num [cosPoly10]) (by norm_num) (by norm_num)

private lemma d2_nonpos_376_425 : ∀ x ∈ Set.Icc (3.76 : ℝ) 4.25,
    2 * Real.exp x * Real.cos x - (6 * exampleA * x + 2 * exampleB) ≤ 0 := by
  intro x hx
  rcases le_or_gt x 4.0 with h40 | h40
  · exact d2_nonpos_sub_pi (u := 3.76) (v := 4.0) (elo := 1.599994) (res_e := 42.92)
      (ch := -0.6536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expPoly9]) (by norm_num) (by norm_num [cosPoly10]) (by norm_num)
      (by norm_num) x ⟨hx.1, h40⟩
  · rcases le_or_gt x 4.15 with h415 | h415
    · exact d2_nonpos_sub_pi (u := 4.0) (v := 4.15) (elo := 1.648721) (res_e := 54.59)
        (ch := -0.5332) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num) (by norm_num [cosPoly10]) (by norm_num)
        (by norm_num) x ⟨h40.le, h415⟩
    · exact d2_nonpos_sub_pi (u := 4.15) (v := 4.25) (elo := 1.679926) (res_e := 63.42)
        (ch := -0.4460) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num) (by norm_num [cosPoly10]) (by norm_num)
        (by norm_num) x ⟨h415.le, hx.2⟩

private lemma dp_nonpos_5pi4 {u v elo res_e sh ch h3p_lb : ℝ} (hu : 4.15 ≤ u) (hv : v ≤ 4.45)
    (huv : u ≤ v) (helo0 : 0 ≤ elo) (helo : elo ≤ expPoly9 (u / 8) - (u / 8) ^ 9 / 326592)
    (hres_e : res_e ≤ elo ^ 8) (hsh0 : sh + ch ≤ 0)
    (hsh : -(sinPoly9 (v - 3.141593) - (v - 3.141593) ^ 9 / 181440) ≤ sh)
    (hch : -(cosPoly10 (v - 3.141592) - (v - 3.141592) ^ 10 / 1814400) ≤ ch)
    (hh3p : h3p_lb ≤ 3 * (-2.840287) * v ^ 2 + 2 * 8.159470 * v + 1)
    (h_ineq : res_e * (sh + ch) - h3p_lb ≤ 0) :
    ∀ x ∈ Set.Icc u v,
      Real.exp x * (Real.sin x + Real.cos x) - (3 * exampleA * x ^ 2 + 2 * exampleB * x + 1) ≤
        0 := by
  intro x ⟨hux, hxv⟩
  have h5pi4 : 5 * Real.pi / 4 < u := by linarith [Real.pi_lt_d6]
  have h3pi2 : v < 3 * Real.pi / 2 := by linarith [Real.pi_gt_d6]
  have he_x : res_e ≤ Real.exp x :=
    (exp_ge_of_div8 (by linarith) (by linarith) helo0 helo hres_e).trans
      (Real.exp_le_exp.mpr hux)
  have hs := (sin_bounds_sub_pi (by linarith) (by linarith) (le_refl _) hsh).2
  have hc := (cos_bounds_sub_pi (by linarith) (by linarith) (le_refl _) hch).2
  have hsc := sin_add_cos_monoOn
    ⟨by linarith only [h5pi4, hux], by linarith only [hxv, h3pi2]⟩
    ⟨by linarith only [h5pi4, huv], by linarith only [h3pi2]⟩ hxv
  dsimp only at hsc
  have hsc_ub : Real.sin x + Real.cos x ≤ sh + ch := by linarith
  have hH3p := exampleH3Deriv_antitoneOn (Set.mem_Ici.mpr (by linarith only [hu, hux]))
    (Set.mem_Ici.mpr (by linarith only [hu, hux, hxv])) hxv
  dsimp only at hH3p
  have ⟨ha_lo, _⟩ := exampleA_bounds; have ⟨hb_lo, _⟩ := exampleB_bounds
  have hH3p_v : h3p_lb ≤ 3 * exampleA * v ^ 2 + 2 * exampleB * v + 1 := by
    nlinarith only [hh3p, ha_lo, hb_lo, hu, huv]
  have hmul : Real.exp x * (Real.sin x + Real.cos x) ≤ res_e * (sh + ch) := by
    nlinarith only [he_x, hsc_ub, hsh0, Real.exp_pos x]
  linarith

private lemma continuous_exampleDelta : Continuous exampleDelta := by
  rw [exampleDelta_def, exampleF_def, exampleH3_def]
  fun_prop

private lemma exampleDelta_monoOn_30_36 : MonotoneOn exampleDelta (Set.Icc 3.0 3.6) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    continuous_exampleDelta.continuousOn
    (Differentiable.differentiableOn fun t ↦ (hasDerivAt_exampleDelta t).differentiableAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_exampleDelta x).deriv]
  have h36 : 0 ≤ Real.exp 3.6 * (Real.sin 3.6 + Real.cos 3.6) -
      (3 * exampleA * 3.6 ^ 2 + 2 * exampleB * 3.6 + 1) := by
    have he36 := exp_le_of_div8 (x := 3.6) (hi := 1.5684) (res := 36.615)
      (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
    have hs36 := (sin_bounds_sub_pi (x := 3.6) (sl := -0.443) (sh := 0) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [sinPoly9])).1
    have hc36 := (cos_bounds_sub_pi (x := 3.6) (cl := -0.897) (ch := 0) (by norm_num) (by norm_num)
      (by norm_num [cosPoly10]) (by norm_num [cosPoly10])).1
    have ⟨_, ha_hi⟩ := exampleA_bounds; have ⟨_, hb_hi⟩ := exampleB_bounds
    have hsc : -1.34 ≤ Real.sin 3.6 + Real.cos 3.6 := by linarith
    nlinarith only [he36, hsc, ha_hi, hb_hi, Real.exp_pos (3.6 : ℝ)]
  rcases le_or_gt x 3.141593 with hle | hgt
  · have h1 := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_30_pi ⟨hx.1.le, hle⟩
      ⟨by norm_num, le_rfl⟩ hle
    have h2 := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_314_36 ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩ (by norm_num : (3.141593 : ℝ) ≤ 3.6)
    linarith
  · have h2 := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_314_36 ⟨hgt.le, hx.2.le⟩
      ⟨by norm_num, le_rfl⟩ hx.2.le
    linarith

private lemma exampleDelta_antiOn_37_end : AntitoneOn exampleDelta (Set.Icc 3.7 exampleX1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    continuous_exampleDelta.continuousOn
    (Differentiable.differentiableOn fun t ↦ (hasDerivAt_exampleDelta t).differentiableAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_exampleDelta x).deriv]
  rcases le_or_gt x 4.25 with h425 | h425
  · have h37 : Real.exp 3.7 * (Real.sin 3.7 + Real.cos 3.7) -
        (3 * exampleA * 3.7 ^ 2 + 2 * exampleB * 3.7 + 1) ≤ 0 := by
      have he37 := exp_ge_of_div8 (x := 3.7) (lo := 1.5880) (res := 40.439)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num)
      have hs37 := (sin_bounds_sub_pi (x := 3.7) (sl := -1) (sh := -0.5298) (by norm_num)
        (by norm_num) (by norm_num [sinPoly9]) (by norm_num [sinPoly9])).2
      have hc37 := (cos_bounds_sub_pi (x := 3.7) (cl := -1) (ch := -0.8480) (by norm_num)
        (by norm_num) (by norm_num [cosPoly10]) (by norm_num [cosPoly10])).2
      have ⟨ha_lo, _⟩ := exampleA_bounds; have ⟨hb_lo, _⟩ := exampleB_bounds
      have hsc : Real.sin 3.7 + Real.cos 3.7 ≤ -1.3778 := by linarith
      nlinarith only [he37, hsc, ha_lo, hb_lo]
    rcases le_or_gt x 3.76 with h376 | h376
    · have hanti := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_36_376 ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hx.1], h376⟩ hx.1.le
      linarith
    · have h1 := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_36_376 ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, le_rfl⟩ (by norm_num : (3.7 : ℝ) ≤ 3.76)
      have h2 := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_376_425 ⟨le_rfl, by norm_num⟩
        ⟨h376.le, h425⟩ h376.le
      linarith
  · rcases le_or_gt x 4.45 with h445 | h445
    · rcases le_or_gt x 4.32 with h432 | h432
      · exact dp_nonpos_5pi4 (u := 4.25) (v := 4.32) (elo := 1.701057) (res_e := 70.10)
          (sh := -0.9239) (ch := -0.3823) (h3p_lb := -87.53) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
          (by norm_num [sinPoly9]) (by norm_num [cosPoly10]) (by norm_num) (by norm_num)
          x ⟨h425.le, h432⟩
      · rcases le_or_gt x 4.39 with h439 | h439
        · exact dp_nonpos_5pi4 (u := 4.32) (v := 4.39) (elo := 1.716006) (res_e := 75.18)
            (sh := -0.9484) (ch := -0.3168) (h3p_lb := -91.58) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
            (by norm_num [sinPoly9]) (by norm_num [cosPoly10]) (by norm_num) (by norm_num)
            x ⟨h432.le, h439⟩
        · exact dp_nonpos_5pi4 (u := 4.39) (v := 4.45) (elo := 1.731087) (res_e := 80.64)
            (sh := -0.9656) (ch := -0.2593) (h3p_lb := -95.12) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
            (by norm_num [sinPoly9]) (by norm_num [cosPoly10]) (by norm_num) (by norm_num)
            x ⟨h439.le, h445⟩
    · have d2_ge : ∀ t ∈ Set.Icc (4.45 : ℝ) exampleX1,
          0 ≤ 2 * Real.exp t * Real.cos t - (6 * exampleA * t + 2 * exampleB) := by
        intro t ⟨ht1, ht2⟩
        have ⟨_, ha_hi⟩ := exampleA_bounds; have ⟨_, hb_hi⟩ := exampleB_bounds
        rcases le_or_gt t 4.58 with h458 | h458
        · have he458 : Real.exp t ≤ 97.518 :=
            (Real.exp_le_exp.mpr h458).trans (exp_le_of_div8 (x := 4.58) (hi := 1.7727)
              (res := 97.518) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num))
          have hc445 := (cos_bounds_sub_pi (x := 4.45) (cl := -0.260) (ch := 0) (by norm_num)
            (by norm_num) (by norm_num [cosPoly10]) (by norm_num [cosPoly10])).1
          have hc_t := hc445.trans (cos_monoOn_pi_two_pi
            ⟨by linarith [Real.pi_lt_d6], by linarith [Real.pi_gt_d6]⟩
            ⟨by linarith [Real.pi_lt_d6], by linarith [Real.pi_gt_d6, exampleX1_lt]⟩ ht1)
          have hlin : 6 * exampleA * t + 2 * exampleB ≤
              6 * (-2.840276) * 4.45 + 2 * 8.159499 := by nlinarith only [ha_hi, hb_hi, ht1]
          nlinarith only [he458, hc_t, hlin, Real.exp_pos t]
        · have he_x1 : Real.exp t ≤ 111.31784 :=
            (Real.exp_le_exp.mpr ht2).trans exp_exampleX1_lt.le
          have hc458 := (cos_bounds_sub_pi (x := 4.58) (cl := -0.1321) (ch := 0) (by norm_num)
            (by norm_num) (by norm_num [cosPoly10]) (by norm_num [cosPoly10])).1
          have hc_t := hc458.trans (cos_monoOn_pi_two_pi
            ⟨by linarith [Real.pi_lt_d6], by linarith [Real.pi_gt_d6]⟩
            ⟨by linarith [Real.pi_lt_d6], by linarith [Real.pi_gt_d6, exampleX1_lt]⟩ h458.le)
          have hlin : 6 * exampleA * t + 2 * exampleB ≤
              6 * (-2.840276) * 4.58 + 2 * 8.159499 := by nlinarith only [ha_hi, hb_hi, h458]
          nlinarith only [he_x1, hc_t, hlin, Real.exp_pos t]
      have hmono := deltaDeriv_monotoneOn_of_d2_nonneg d2_ge
        ⟨h445.le, hx.2.le⟩ ⟨by linarith [exampleX1_gt], le_rfl⟩ hx.2.le
      have h_end : Real.exp exampleX1 * (Real.sin exampleX1 + Real.cos exampleX1) -
          (3 * exampleA * exampleX1 ^ 2 + 2 * exampleB * exampleX1 + 1) = 0 := by
        have := exampleH3_deriv_right
        rw [(hasDerivAt_exampleH3 exampleX1).deriv, (hasDerivAt_exampleF exampleX1).deriv] at this
        linarith
      linarith

private lemma exampleDelta_on_36_37 {x : ℝ} (hx36 : 3.6 ≤ x) (hx37 : x ≤ 3.7) :
    0 ≤ exampleDelta x ∧ exampleDelta x ≤ 7.05 := by
  have hcont_full : ContinuousOn exampleDelta (Set.Icc 3.6 3.7) :=
    continuous_exampleDelta.continuousOn
  have h_nonneg : 0 ≤ exampleDelta x := by
    have h3pi4 : 3 * Real.pi / 4 < 3.6 := by linarith [Real.pi_lt_d6]
    have hx_end : x ≤ exampleX1 := by linarith [exampleX1_gt]
    have hf_ge := strictAntiOn_exampleF_Icc_right.antitoneOn ⟨by linarith, hx_end⟩
      ⟨by linarith, by linarith [exampleX1_gt]⟩ hx37
    have hf37 := exampleF_lo_sub_pi (x := 3.7) (ehi := 1.588040) (sl := -0.529837)
      (fl := -21.44) (by norm_num) (by norm_num) (by norm_num [expPoly9])
      (by norm_num [sinPoly9]) (by norm_num)
    have hh_le := exampleH3_antiOn_Ici (by norm_num : (2.0 : ℝ) ≤ 3.6)
      (by linarith [hx36] : (2.0 : ℝ) ≤ x) hx36
    have hh36 := (exampleH3_bounds_at (x := 3.6) (hl := -23.175) (hh := -23.168)
      (by norm_num) (by norm_num) (by norm_num)).2
    rw [exampleDelta_apply]; linarith
  have hd_at : exampleDelta 3.6785 ≤ 7.0406 := by
    have hf := exampleF_hi_sub_pi (x := 3.6785) (elo := 1.583776) (sh := -0.511480)
      (fh := -20.24780) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
      (by norm_num [sinPoly9]) (by norm_num) (by norm_num)
    have hh := (exampleH3_bounds_at (x := 3.6785) (hl := -27.2884) (hh := -27.0)
      (by norm_num) (by norm_num) (by norm_num)).1
    rw [exampleDelta_apply]; linarith
  have hd'_at : |Real.exp 3.6785 * (Real.sin 3.6785 + Real.cos 3.6785) -
      (3 * exampleA * 3.6785 ^ 2 + 2 * exampleB * 3.6785 + 1)| ≤ 0.01 := by
    have he := exp_bounds_div8 (x := 3.6785) (lo := 1.583776) (hi := 1.583778)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num [expPoly9])
    have ⟨hs1, hs2⟩ := sin_bounds_sub_pi (x := 3.6785) (sl := -0.511482) (sh := -0.511480)
      (by norm_num) (by norm_num) (by norm_num [sinPoly9]) (by norm_num [sinPoly9])
    have ⟨hc1, hc2⟩ := cos_bounds_sub_pi (x := 3.6785) (cl := -0.859295) (ch := -0.859294)
      (by norm_num) (by norm_num) (by norm_num [cosPoly10]) (by norm_num [cosPoly10])
    have ⟨ha_lo, ha_hi⟩ := exampleA_bounds; have ⟨hb_lo, hb_hi⟩ := exampleB_bounds
    have he_lo : 39.5867 ≤ Real.exp 3.6785 :=
      (by norm_num : (39.5867 : ℝ) ≤ 1.583776 ^ 8).trans he.1
    have he_hi : Real.exp 3.6785 ≤ 39.5872 :=
      he.2.trans (by norm_num : (1.583778 : ℝ) ^ 8 ≤ 39.5872)
    have hsc1 : -1.370777 ≤ Real.sin 3.6785 + Real.cos 3.6785 := by linarith
    have hsc2 : Real.sin 3.6785 + Real.cos 3.6785 ≤ -1.370774 := by linarith
    have hfp_lo : -54.266 ≤ Real.exp 3.6785 * (Real.sin 3.6785 + Real.cos 3.6785) := by
      nlinarith only [he_hi, hsc1, Real.exp_pos (3.6785 : ℝ)]
    have hfp_hi : Real.exp 3.6785 * (Real.sin 3.6785 + Real.cos 3.6785) ≤ -54.264 := by
      nlinarith only [he_lo, hsc2]
    have hhp_lo : -54.270 ≤ 3 * exampleA * 3.6785 ^ 2 + 2 * exampleB * 3.6785 + 1 := by
      nlinarith only [ha_lo, hb_lo]
    have hhp_hi : 3 * exampleA * 3.6785 ^ 2 + 2 * exampleB * 3.6785 + 1 ≤ -54.268 := by
      nlinarith only [ha_hi, hb_hi]
    rw [abs_le]; constructor <;> linarith
  have h_le : exampleDelta x ≤ 7.05 := by
    rcases lt_trichotomy x 3.6785 with hlt | heq | hgt
    · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope exampleDelta _ hlt
        (hcont_full.mono (Set.Icc_subset_Icc hx36 (by norm_num)))
        fun t _ ↦ hasDerivAt_exampleDelta t
      have hanti := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_36_376
        ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ hc.2.le
      have hc_ge : -0.01 ≤ Real.exp c * (Real.sin c + Real.cos c) -
          (3 * exampleA * c ^ 2 + 2 * exampleB * c + 1) := by linarith [(abs_le.1 hd'_at).1]
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hs
      nlinarith only [hd_at, hs, hc_ge, hx36, hlt]
    · subst heq; linarith
    · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope exampleDelta _ hgt
        (hcont_full.mono (Set.Icc_subset_Icc (by norm_num) hx37))
        fun t _ ↦ hasDerivAt_exampleDelta t
      have hanti := deltaDeriv_antitoneOn_of_d2_nonpos d2_nonpos_36_376 ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1.le
      have hc_le : Real.exp c * (Real.sin c + Real.cos c) -
          (3 * exampleA * c ^ 2 + 2 * exampleB * c + 1) ≤ 0.01 := by linarith [(abs_le.1 hd'_at).2]
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hs
      nlinarith only [hd_at, hs, hc_le, hx37, hgt]
  exact ⟨h_nonneg, h_le⟩

private lemma exampleDelta_nonneg_and_le_on_30_471 :
    ∀ x ∈ Set.Icc (3.0 : ℝ) exampleX1, 0 ≤ exampleDelta x ∧ exampleDelta x ≤ 7.05 := by
  have hd_30 : 3.0 ≤ exampleDelta 3.0 := by
    have hf30 := exampleF_lo_pi_sub (x := 3.0) (elo := 1.454991) (sl := 0.14111) (fl := 2.83)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
      (by norm_num [sinPoly9]) (by norm_num)
    have hh30 := (exampleH3_bounds_at (x := 3.0) (hl := -0.3) (hh := -0.25) (by norm_num)
      (by norm_num) (by norm_num)).2
    rw [exampleDelta_apply]; linarith
  have hd_36 : exampleDelta 3.6 ≤ 7.0 := by
    have hf36 := exampleF_hi_sub_pi (x := 3.6) (elo := 1.568312) (sh := -0.442520) (fh := -16.19)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
      (by norm_num [sinPoly9]) (by norm_num) (by norm_num)
    have hh36 := (exampleH3_bounds_at (x := 3.6) (hl := -23.175) (hh := -23.0) (by norm_num)
      (by norm_num) (by norm_num)).1
    rw [exampleDelta_apply]; linarith
  have hd_37 : exampleDelta 3.7 ≤ 7.05 := by
    have hf37 := exampleF_hi_sub_pi (x := 3.7) (elo := 1.588039) (sh := -0.529835) (fh := -21.42)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
      (by norm_num [sinPoly9]) (by norm_num) (by norm_num)
    have hh37 := (exampleH3_bounds_at (x := 3.7) (hl := -28.47) (hh := -28.0) (by norm_num)
      (by norm_num) (by norm_num)).1
    rw [exampleDelta_apply]; linarith
  have hd_end : exampleDelta exampleX1 = 0 := by
    rw [exampleDelta_apply, exampleH3_interp_right, sub_self]
  intro x ⟨hx30, hxend⟩
  rcases le_or_gt x 3.6 with h36 | h36
  · exact ⟨(by norm_num : (0 : ℝ) ≤ 3.0).trans
        (hd_30.trans (exampleDelta_monoOn_30_36 ⟨le_rfl, by norm_num⟩ ⟨hx30, h36⟩ hx30)),
      (exampleDelta_monoOn_30_36 ⟨hx30, h36⟩ ⟨by norm_num, le_rfl⟩ h36).trans
        (hd_36.trans (by norm_num))⟩
  · rcases le_or_gt x 3.7 with h37 | h37
    · exact exampleDelta_on_36_37 h36.le h37
    · exact ⟨hd_end.symm.le.trans (exampleDelta_antiOn_37_end ⟨h37.le, hxend⟩
        ⟨by linarith [exampleX1_gt], le_rfl⟩ hxend),
        (exampleDelta_antiOn_37_end ⟨le_rfl, by linarith [exampleX1_gt]⟩
          ⟨h37.le, hxend⟩ h37.le).trans hd_37⟩

private lemma delta_ge_mono_interval {u v x fl hh : ℝ} (hu0 : 0 ≤ u) (hv19 : v ≤ 1.9)
    (hux : u ≤ x) (hxv : x ≤ v) (hfl : fl ≤ exampleF u) (hhh : exampleH3 v ≤ hh)
    (hbd : -7.05 ≤ fl - hh) : -7.05 ≤ exampleDelta x := by
  have hvpi : v ≤ 3 * Real.pi / 4 := by linarith [Real.pi_gt_d2]
  have hf := strictMonoOn_exampleF_Icc_left.monotoneOn ⟨hu0, by linarith⟩
    ⟨hu0.trans hux, hxv.trans hvpi⟩ hux
  have hh := exampleH3_monoOn_Icc ⟨hu0.trans hux, hxv.trans hv19⟩ ⟨hu0.trans (hux.trans hxv), hv19⟩
    hxv
  rw [exampleDelta_apply]; linarith

private lemma exampleDelta_ge_neg705_on_0_275 :
    ∀ x ∈ Set.Icc (0 : ℝ) 2.75, -7.05 ≤ exampleDelta x := by
  intro x ⟨hx0, hx275⟩
  rcases le_or_gt x 1.0 with h10 | h10
  · have hf0 : 0 ≤ exampleF x := by
      rw [exampleF_apply]
      exact mul_nonneg (Real.exp_pos _).le
        (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_d2]))
    have hh := exampleH3_monoOn_Icc ⟨hx0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h10
    have hh10 := (exampleH3_bounds_at (x := 1.0) (hl := 6.0) (hh := 6.4)
      (by norm_num) (by norm_num) (by norm_num)).2
    rw [exampleDelta_apply]; linarith
  · rcases le_or_gt x 1.32 with h132 | h132
    · exact delta_ge_mono_interval (by norm_num) (by norm_num) h10.le h132
        (exampleF_lo_direct (x := 1.0) (elo := 1.133148) (sl := 0.841) (fl := 2.28)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
          (by norm_num [sinPoly9]) (by norm_num))
        (exampleH3_bounds_at (x := 1.32) (hl := 8.5) (hh := 9.05) (by norm_num)
          (by norm_num) (by norm_num)).2 (by norm_num)
    · rcases le_or_gt x 1.56 with h156 | h156
      · exact delta_ge_mono_interval (by norm_num) (by norm_num) h132.le h156
          (exampleF_lo_direct (x := 1.32) (elo := 1.179393) (sl := 0.9686) (fl := 3.62)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
            (by norm_num [sinPoly9]) (by norm_num))
          (exampleH3_bounds_at (x := 1.56) (hl := 10.5) (hh := 10.65) (by norm_num)
            (by norm_num) (by norm_num)).2 (by norm_num)
      · rcases le_or_gt x 1.82 with h182 | h182
        · exact delta_ge_mono_interval (by norm_num) (by norm_num) h156.le h182
            (exampleF_lo_direct (x := 1.56) (elo := 1.215310) (sl := 0.999) (fl := 4.75)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
              (by norm_num [sinPoly9]) (by norm_num))
            (exampleH3_bounds_at (x := 1.82) (hl := 11.5) (hh := 11.75) (by norm_num)
              (by norm_num) (by norm_num)).2 (by norm_num)
        · rcases le_or_gt x 2.0 with h20 | h20
          · have hf_ge := strictMonoOn_exampleF_Icc_left.monotoneOn
              ⟨by norm_num, by linarith [Real.pi_gt_d2]⟩ ⟨hx0, by linarith [Real.pi_gt_d2]⟩ h182.le
            have hf182 := exampleF_lo_pi_sub (x := 1.82) (elo := 1.255457) (sl := 0.969)
              (fl := 5.98) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [expPoly9]) (by norm_num [sinPoly9]) (by norm_num)
            have hh_le : exampleH3 x ≤ exampleH3 2.0 + 0.5 := by
              rcases eq_or_lt_of_le h20 with rfl | hlt20
              · linarith
              · have hcont : ContinuousOn exampleH3 (Set.Icc x 2.0) := by
                  rw [exampleH3_def]; fun_prop
                obtain ⟨c, ⟨hc1, hc2⟩, hs⟩ := exists_hasDerivAt_eq_slope exampleH3 _ hlt20 hcont
                  fun t _ ↦ hasDerivAt_exampleH3 t
                have hanti := exampleH3Deriv_antitoneOn
                  (Set.mem_Ici.mpr (by linarith only [hc1, h182]))
                  (Set.mem_Ici.mpr (by norm_num)) hc2.le
                dsimp only at hanti
                have ⟨ha_lo, _⟩ := exampleA_bounds; have ⟨hb_lo, _⟩ := exampleB_bounds
                have h20_ge : -0.5 ≤ 3 * exampleA * 2.0 ^ 2 + 2 * exampleB * 2.0 + 1 := by
                  nlinarith only [ha_lo, hb_lo]
                rw [eq_div_iff (sub_pos.mpr hlt20).ne'] at hs
                nlinarith only [hs, hanti, h20_ge, sub_pos.mpr hlt20, h182]
            have hh20 := (exampleH3_bounds_at (x := 2.0) (hl := 11.0) (hh := 11.92)
              (by norm_num) (by norm_num) (by norm_num)).2
            rw [exampleDelta_apply]; linarith
          · rcases le_or_gt x 2.5 with h25 | h25
            · have hf_ge : exampleF 2.0 ≤ exampleF x := by
                rcases le_or_gt x (3 * Real.pi / 4) with h34 | h34
                · exact strictMonoOn_exampleF_Icc_left.monotoneOn
                    ⟨by norm_num, by linarith [Real.pi_gt_d6]⟩ ⟨hx0, h34⟩ h20.le
                · have hf20 := exampleF_hi_pi_sub (x := 2.0) (ehi := 1.284026) (sh := 0.90931)
                    (fh := 6.72) (by norm_num) (by norm_num) (by norm_num [expPoly9])
                    (by norm_num [sinPoly9]) (by norm_num)
                  have hf25 := exampleF_lo_pi_sub (x := 2.5) (elo := 1.366837) (sl := 0.5984)
                    (fl := 7.28) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num [expPoly9]) (by norm_num [sinPoly9]) (by norm_num)
                  have hanti := strictAntiOn_exampleF_Icc_right.antitoneOn
                    ⟨h34.le, by linarith [exampleX1_gt]⟩
                    ⟨by linarith [Real.pi_lt_d6], by linarith [exampleX1_gt]⟩ h25
                  linarith
              have hf20 := exampleF_lo_pi_sub (x := 2.0) (elo := 1.284025) (sl := 0.9092)
                (fl := 6.71) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [expPoly9]) (by norm_num [sinPoly9]) (by norm_num)
              have hh_le := exampleH3_antiOn_Ici (le_refl _) h20.le h20.le
              have hh20 := (exampleH3_bounds_at (x := 2.0) (hl := 11.0) (hh := 11.92)
                (by norm_num) (by norm_num) (by norm_num)).2
              rw [exampleDelta_apply]; linarith
            · have hf_ge := strictAntiOn_exampleF_Icc_right.antitoneOn
                ⟨by linarith [Real.pi_lt_d6], by linarith [exampleX1_gt]⟩
                ⟨by linarith [Real.pi_lt_d6], by linarith [exampleX1_gt]⟩ hx275
              have hf275 := exampleF_lo_pi_sub (x := 2.75) (elo := 1.410226) (sl := 0.38166)
                (fl := 5.97) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [expPoly9]) (by norm_num [sinPoly9]) (by norm_num)
              have hh_le := exampleH3_antiOn_Ici (by norm_num : (2.0 : ℝ) ≤ 2.5)
                (by linarith : (2.0 : ℝ) ≤ x) h25.le
              have hh25 := (exampleH3_bounds_at (x := 2.5) (hl := 9.0) (hh := 9.12)
                (by norm_num) (by norm_num) (by norm_num)).2
              rw [exampleDelta_apply]; linarith

/-- Uniform bound $\lvert \Delta(x \mid H_3) \rvert \le 7.05$ on $[0, 3\pi/2]$ (line 300: max error
$7.04$). -/
theorem abs_exampleDelta_le_on_Icc :
    ∀ x ∈ Set.Icc (0 : ℝ) exampleX1, |exampleDelta x| ≤ 7.05 := by
  intro x ⟨hx0, hxend⟩
  rw [abs_le]
  rcases le_or_gt x 3.0 with h30 | h30
  · rcases le_or_gt x 2.75 with h275 | h275
    · exact ⟨exampleDelta_ge_neg705_on_0_275 x ⟨hx0, h275⟩,
        (exampleDelta_le_131_on_Icc x ⟨hx0, h275⟩).trans (by norm_num)⟩
    · have h3pi4 : 3 * Real.pi / 4 < 2.75 := by linarith [Real.pi_lt_d6]
      have hf_ge := strictAntiOn_exampleF_Icc_right.antitoneOn ⟨by linarith [h3pi4], hxend⟩
        ⟨by linarith [Real.pi_lt_d6], by linarith [exampleX1_gt]⟩ h30
      have hf_le := strictAntiOn_exampleF_Icc_right.antitoneOn
        ⟨h3pi4.le, by linarith [exampleX1_gt]⟩ ⟨by linarith [h3pi4], hxend⟩ h275.le
      have hf30 := exampleF_lo_pi_sub (x := 3.0) (elo := 1.454991) (sl := 0.1411) (fl := 2.83)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9])
        (by norm_num [sinPoly9]) (by norm_num)
      have hf275 := exampleF_hi_pi_sub (x := 2.75) (ehi := 1.410227) (sh := 0.381662) (fh := 5.98)
        (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num [sinPoly9]) (by norm_num)
      have hh_ge := exampleH3_antiOn_Ici (by linarith : (2.0 : ℝ) ≤ x) (by norm_num) h30
      have hh_le := exampleH3_antiOn_Ici (by norm_num) (by linarith : (2.0 : ℝ) ≤ x) h275.le
      have hh30 := (exampleH3_bounds_at (x := 3.0) (hl := -0.26) (hh := 0) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hh275 := (exampleH3_bounds_at (x := 2.75) (hl := 5.3) (hh := 5.39) (by norm_num)
        (by norm_num) (by norm_num)).2
      rw [exampleDelta_apply]; exact ⟨by linarith, by linarith⟩
  · have h := exampleDelta_nonneg_and_le_on_30_471 x ⟨h30.le, hxend⟩
    exact ⟨by linarith, h.2⟩

/-- Maximum of $\lvert f^{(8)}(x) \rvert$ on $[0, 3\pi/2]$ is attained at the right endpoint
$x_1 = 3\pi/2$. -/
theorem max_abs_iteratedDeriv_eight_exampleF :
    ∀ x ∈ Set.Icc (0 : ℝ) exampleX1,
      |iteratedDeriv 8 exampleF x| ≤ |iteratedDeriv 8 exampleF exampleX1| := by
  intro x ⟨_, hx1⟩
  rw [iteratedDeriv_eight_exampleF, iteratedDeriv_eight_exampleF, sin_exampleX1]
  have h1 : |16 * Real.exp x * Real.sin x| = 16 * Real.exp x * |Real.sin x| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
  have h2 : |16 * Real.exp exampleX1 * (-1)| = 16 * Real.exp exampleX1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _), abs_neg,
      abs_one, mul_one]
  rw [h1, h2]
  nlinarith only [Real.exp_le_exp.mpr hx1, Real.abs_sin_le_one x, Real.exp_pos x]

theorem abs_iteratedDeriv_eight_exampleF_right :
    |iteratedDeriv 8 exampleF exampleX1| = 16 * Real.exp exampleX1 := by
  rw [iteratedDeriv_eight_exampleF, sin_exampleX1, abs_mul, abs_mul, abs_of_pos (by norm_num),
    abs_of_pos (Real.exp_pos _), abs_neg, abs_one, mul_one]

/-- Verification of the clamped cubic spline error bound (line 313: $1.14 \times 10^{-16}$) for
$h = \frac{3\pi/2}{100000}$. -/
theorem spline_error_bound_mem_Ioo :
    5 * (16 * Real.exp exampleX1) / 384 * (exampleX1 / 100000) ^ 4 ∈
      Set.Ioo (1.14e-16 : ℝ) 1.15e-16 := by
  have he_lo := exp_exampleX1_gt; have he_hi := exp_exampleX1_lt
  have hx_lo := exampleX1_gt; have hx_hi := exampleX1_lt
  have hx4_lo : (4.712388 / 100000 : ℝ) ^ 4 < (exampleX1 / 100000) ^ 4 := by gcongr
  have hx4_hi : (exampleX1 / 100000 : ℝ) ^ 4 < (4.7123895 / 100000) ^ 4 := by gcongr
  constructor
  · have h_num : (1.14e-16 : ℝ) < 5 * (16 * 111.31764) / 384 * (4.712388 / 100000) ^ 4 := by
      norm_num
    nlinarith only [h_num, he_lo, hx4_lo, show (0 : ℝ) < (4.712388 / 100000) ^ 4 by norm_num]
  · have h_num : 5 * (16 * 111.31784 : ℝ) / 384 * (4.7123895 / 100000) ^ 4 < 1.15e-16 := by
      norm_num
    nlinarith only [h_num, he_hi, hx4_hi, Real.exp_pos exampleX1]

/-- Verification of the numerical integration error magnitude on $[0, 3\pi/2]$ (line 360:
$\sim 0.7$). -/
theorem abs_integral_exampleF_sub_exampleH3_mem_Ioo :
    |(∫ x in (0 : ℝ)..exampleX1, exampleF x) - ∫ x in (0 : ℝ)..exampleX1, exampleH3 x| ∈
      Set.Ioo (0.72 : ℝ) 0.73 := by
  rw [integral_exampleF_eq, integral_exampleH3_eq_simplified]
  have heq : (1 - Real.exp exampleX1) / 2 -
      exampleX1 * (exampleX1 - 6 * Real.exp exampleX1 + exampleX1 * Real.exp exampleX1) / 12 =
      (6 - exampleX1 ^ 2 - ((exampleX1 - 3) ^ 2 - 3) * Real.exp exampleX1) / 12 := by ring
  rw [heq]
  have hx_lo := exampleX1_gt; have hx_hi := exampleX1_lt
  have he_lo := exp_exampleX1_gt; have he_hi := exp_exampleX1_lt
  have hsq_lo : (4.712388 : ℝ) ^ 2 < exampleX1 ^ 2 := by gcongr
  have hsq_hi : exampleX1 ^ 2 < (4.7123895 : ℝ) ^ 2 := by gcongr
  have hc_lo : (1.712388 : ℝ) ^ 2 - 3 < (exampleX1 - 3) ^ 2 - 3 := by
    have : (1.712388 : ℝ) < exampleX1 - 3 := by linarith
    gcongr
  have hc_hi : (exampleX1 - 3) ^ 2 - 3 < (1.7123895 : ℝ) ^ 2 - 3 := by
    have : exampleX1 - 3 < (1.7123895 : ℝ) := by linarith
    have : 0 ≤ exampleX1 - 3 := by linarith
    gcongr
  have hc_neg : (exampleX1 - 3) ^ 2 - 3 < 0 := by
    linarith [hc_hi, show (1.7123895 : ℝ) ^ 2 - 3 < 0 by norm_num]
  have hprod_lo : ((1.712388 : ℝ) ^ 2 - 3) * 111.31784 <
      ((exampleX1 - 3) ^ 2 - 3) * Real.exp exampleX1 := by
    nlinarith only [hc_lo, he_hi, hc_neg, Real.exp_pos exampleX1]
  have hprod_hi : ((exampleX1 - 3) ^ 2 - 3) * Real.exp exampleX1 <
      ((1.7123895 : ℝ) ^ 2 - 3) * 111.31764 := by
    nlinarith only [hc_hi, he_lo, hc_neg, Real.exp_pos exampleX1]
  have hdiff_lo : -0.73 <
      (6 - exampleX1 ^ 2 - ((exampleX1 - 3) ^ 2 - 3) * Real.exp exampleX1) / 12 := by
    linarith [hsq_hi, hprod_hi,
      show (-0.73 : ℝ) < (6 - 4.7123895 ^ 2 - (1.7123895 ^ 2 - 3) * 111.31764) / 12 by norm_num]
  have hdiff_hi : (6 - exampleX1 ^ 2 - ((exampleX1 - 3) ^ 2 - 3) * Real.exp exampleX1) / 12 <
      -0.72 := by
    linarith [hsq_lo, hprod_lo,
      show (6 - 4.712388 ^ 2 - (1.712388 ^ 2 - 3) * 111.31784) / 12 < (-0.72 : ℝ) by norm_num]
  rw [abs_of_neg (by linarith)]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2303_04882
