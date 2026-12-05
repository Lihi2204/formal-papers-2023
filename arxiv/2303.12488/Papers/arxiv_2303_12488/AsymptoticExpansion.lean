/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the distribution function of a strictly stable law at large X", arXiv:2303.12488,
   https://arxiv.org/abs/2303.12488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12488.SeriesExpansion

/-!
# Asymptotic and Global Remainder Bounds for Strictly Stable Laws

This module proves the global `x ≠ 0` remainder bounds for `0 < α < 1` and `|θ| < 1` via the
rotated ray `z = (τ / |x|) exp(i π (1 - |θ|) / 2)`, together with Theorems 1 and 2 as `|x| → ∞`
throughout the regular parameter domain `0 < α ≤ 2`, `θ ≠ ±1`.

## Main declarations

* `Papers.arxiv_2303_12488.abs_stableFormCPDF_sub_seriesSum_le_of_lt_one_pos`,
  `Papers.arxiv_2303_12488.abs_stableFormCPDF_sub_seriesSum_le_of_lt_one`: global `x > 0` and
  two-sided `x ≠ 0` PDF remainder bounds for `0 < α < 1` and `|θ| < 1`.
* `Papers.arxiv_2303_12488.abs_one_sub_stableFormCCDF_sub_seriesSum_le_of_lt_one_pos`,
  `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_seriesSum_le_of_lt_one`: global `x > 0` and
  two-sided `x ≠ 0` CDF remainder bounds for `0 < α < 1`, `|θ| < 1`, and `1 ≤ N`.
* `Papers.arxiv_2303_12488.abs_stableFormCPDF_sub_seriesSum_le_eventually_atTop`,
  `abs_stableFormCPDF_sub_seriesSum_le_eventually`: Theorem 1 as `x → ∞` and as `|x| → ∞`
  (`cocompact ℝ`).
* `Papers.arxiv_2303_12488.abs_one_sub_stableFormCCDF_sub_seriesSum_le_eventually_atTop`,
  `abs_stableFormCCDF_sub_seriesSum_le_eventually`: Theorem 2 as `x → ∞` and as
  `|x| → ∞` (`cocompact ℝ`).

## Source correspondence

* `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`):
  * `\label{theor:pdfExpansion}`:
    `Papers.arxiv_2303_12488.abs_stableFormCPDF_sub_seriesSum_le_eventually`.
  * `\label{theor:cdfExpansion}`:
    `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_seriesSum_le_eventually`.

## Formalization Notes

* Both `\label{theor:pdfExpansion}` and `\label{theor:cdfExpansion}` state their remainder bounds
  for all `x > 0`, whereas the proof relies on `τ / x → 0`. For `0 < α < 1`, global `x ≠ 0`
  bounds hold with an additional factor `(cos (π * |θ| / 2)) ^ (-(α * N + 1))`
  (`abs_stableFormCPDF_sub_seriesSum_le_of_lt_one`,
  `abs_stableFormCCDF_sub_seriesSum_le_of_lt_one`); for all `0 < α ≤ 2` and `θ ≠ ±1`, the exact
  stated `1 / (π * N!)` bounds hold as `|x| → ∞`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Interval NNReal Topology

namespace Papers.arxiv_2303_12488

/-! ### Shared series-term magnitude bounds -/

private lemma theta_lt_one_adm {α θ : ℝ} (hα : α ∈ Ioo 0 1) (hθ : |θ| < 1) :
    |θ| ≤ min 1 (2 / α - 1) := by
  have h2 : 1 ≤ 2 / α - 1 := by
    have : 2 ≤ 2 / α := (le_div_iff₀ hα.1).mpr (by linarith [hα.2])
    linarith
  exact le_min hθ.le (hθ.le.trans h2)

private lemma reg_of_theta_ne {α θ : ℝ} (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) :
    α ≠ 1 ∨ |θ| < 1 := by
  by_cases h1 : α = 1
  · exact Or.inr (lt_of_le_of_ne (hθ.trans (min_le_left _ _)) hθ_ne)
  · exact Or.inl h1

private lemma abs_pdfSeriesTerm_le {α θ x : ℝ} (hα : 0 < α) (hx : 0 < x) (k : ℕ) :
    |Real.pi⁻¹ * ((-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
        Real.Gamma (α * (k : ℝ) + 1) * Real.sin (Real.pi / 2 * α * (k : ℝ) * (1 + θ)) *
        x ^ (-(α * (k : ℝ) + 1)))| ≤
      Real.Gamma (α * (k : ℝ) + 1) / (Real.pi * (k.factorial : ℝ)) *
        x ^ (-(α * (k : ℝ) + 1)) := by
  have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := by
    refine Real.Gamma_pos_of_pos ?_
    have : 0 ≤ α * (k : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg k)
    linarith
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hxp : 0 < x ^ (-(α * (k : ℝ) + 1)) := Real.rpow_pos_of_pos hx _
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
    abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hfac, abs_of_pos hG, abs_of_pos hxp]
  have hsin := Real.abs_sin_le_one (Real.pi / 2 * α * (k : ℝ) * (1 + θ))
  have h1 : Real.pi⁻¹ * ((1 / (k.factorial : ℝ) * Real.Gamma (α * (k : ℝ) + 1) *
        |Real.sin (Real.pi / 2 * α * (k : ℝ) * (1 + θ))|) * x ^ (-(α * (k : ℝ) + 1))) ≤
      Real.pi⁻¹ * ((1 / (k.factorial : ℝ) * Real.Gamma (α * (k : ℝ) + 1) * 1) *
        x ^ (-(α * (k : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsin (by positivity)) hxp.le) (inv_pos.mpr Real.pi_pos).le
  refine h1.trans_eq ?_
  ring

private lemma abs_cdfSeriesTerm_le {α θ x : ℝ} (hα : 0 < α) (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    |Real.pi⁻¹ * ((-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
        Real.Gamma (α * (k : ℝ)) * Real.sin (Real.pi / 2 * α * (k : ℝ) * (1 + θ)) *
        x ^ (-(α * (k : ℝ))))| ≤
      Real.Gamma (α * (k : ℝ)) / (Real.pi * (k.factorial : ℝ)) * x ^ (-(α * (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hG : 0 < Real.Gamma (α * (k : ℝ)) := Real.Gamma_pos_of_pos (mul_pos hα hkpos)
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hxp : 0 < x ^ (-(α * (k : ℝ))) := Real.rpow_pos_of_pos hx _
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
    abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hfac, abs_of_pos hG, abs_of_pos hxp]
  have hsin := Real.abs_sin_le_one (Real.pi / 2 * α * (k : ℝ) * (1 + θ))
  have h1 : Real.pi⁻¹ * ((1 / (k.factorial : ℝ) * Real.Gamma (α * (k : ℝ)) *
        |Real.sin (Real.pi / 2 * α * (k : ℝ) * (1 + θ))|) * x ^ (-(α * (k : ℝ)))) ≤
      Real.pi⁻¹ * ((1 / (k.factorial : ℝ) * Real.Gamma (α * (k : ℝ)) * 1) *
        x ^ (-(α * (k : ℝ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsin (by positivity)) hxp.le) (inv_pos.mpr Real.pi_pos).le
  refine h1.trans_eq ?_
  ring

/-! ### Global `x ≠ 0` remainder bounds for `0 < α < 1`, `|θ| < 1` -/

/-- Global `x > 0` PDF remainder bound for `0 < α < 1` and `|θ| < 1`, obtained by tilting
the contour to `δ = π / 2 * (1 - |θ|)`. -/
theorem abs_stableFormCPDF_sub_seriesSum_le_of_lt_one_pos {α θ x : ℝ}
    (hα : α ∈ Ioo 0 1) (hθ : |θ| < 1) (hx : 0 < x) (N : ℕ) :
    |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ N| ≤
      Real.cos (Real.pi * |θ| / 2) ^ (-(α * (N : ℝ) + 1)) * Real.Gamma (α * (N : ℝ) + 1) /
        (Real.pi * (N.factorial : ℝ)) * x ^ (-(α * (N : ℝ) + 1)) := by
  let δ : ℝ := Real.pi / 2 * (1 - |θ|)
  have hθ1 := theta_lt_one_adm hα hθ
  have hδ0 : 0 < δ := mul_pos (by positivity) (sub_pos.mpr hθ)
  have hδ1 : δ ≤ Real.pi / 2 := by dsimp [δ]; nlinarith [Real.pi_pos, abs_nonneg θ]
  have hδ2 : α * (δ + Real.pi / 2 * |θ|) < Real.pi / 2 := by
    rw [show δ + Real.pi / 2 * |θ| = Real.pi / 2 by dsimp [δ]; ring]
    nlinarith [hα.2, Real.pi_pos]
  have hcos_eq : Real.cos (δ - Real.pi / 2) = Real.cos (Real.pi * |θ| / 2) := by
    rw [show δ - Real.pi / 2 = -(Real.pi * |θ| / 2) by dsimp [δ]; ring, Real.cos_neg]
  simpa only [hcos_eq] using
    abs_stableFormCPDF_sub_seriesSum_le_ray ⟨hα.1, hα.2.le.trans one_le_two⟩ hθ1 (Or.inl hα.2.ne)
      hx hδ0 hδ1 hδ2 N

private lemma abs_tail_CDF_sub_seriesSum_le_of_pdf_bound {α θ x : ℝ}
    (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) (hreg : α ≠ 1 ∨ |θ| < 1)
    (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) {C : ℝ}
    (hpdf : ∀ ξ ≥ x, |stableFormCPDF α θ 1 ξ - stableFormCPDFSeriesSum ξ α θ N| ≤
      C * Real.Gamma (α * (N : ℝ) + 1) / (Real.pi * (N.factorial : ℝ)) *
        ξ ^ (-(α * (N : ℝ) + 1))) :
    |1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ N| ≤
      C * Real.Gamma (α * (N : ℝ)) / (Real.pi * (N.factorial : ℝ)) * x ^ (-(α * (N : ℝ))) := by
  have _ := isProbabilityMeasure_stableFormCMeasure hα hθ one_pos
  let f : ℝ → ℝ := fun ξ ↦ stableFormCPDF α θ 1 ξ - stableFormCPDFSeriesSum ξ α θ N
  have hcdf_eq : 1 - stableFormCCDF α θ 1 x = ∫ ξ in Ioi x, stableFormCPDF α θ 1 ξ := by
    have hint := integrable_stableFormCPDF α θ 1
    have hdisj : Disjoint (Iic x) (Ioi x) := Iic_disjoint_Ioi le_rfl
    have hunion : Iic x ∪ Ioi x = (univ : Set ℝ) := Iic_union_Ioi
    have htot := setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [hunion, setIntegral_univ] at htot
    have h1 : ∫ y : ℝ, stableFormCPDF α θ 1 y = 1 := by
      have hcdf_lim : Tendsto (fun n : ℕ ↦ stableFormCCDF α θ 1 (n : ℝ)) atTop (𝓝 1) := by
        simp_rw [stableFormCCDF_def]
        exact (tendsto_cdf_atTop (stableFormCMeasure α θ 1)).comp tendsto_natCast_atTop_atTop
      have hlim_int : Tendsto (fun n : ℕ ↦ ∫ y in Iic (n : ℝ), stableFormCPDF α θ 1 y) atTop
          (𝓝 (∫ y : ℝ, stableFormCPDF α θ 1 y)) := by
        simp_rw [← MeasureTheory.integral_indicator measurableSet_Iic]
        refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖stableFormCPDF α θ 1 y‖)
          (fun n ↦ hint.aestronglyMeasurable.indicator measurableSet_Iic) hint.norm
          (fun n ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _) (ae_of_all _ fun y ↦ ?_)
        obtain ⟨M, hM⟩ := exists_nat_ge y
        exact tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun n hn ↦
          (indicator_of_mem (hM.trans (Nat.cast_le.mpr hn)) _).symm)
      have heq : ∀ n : ℕ, stableFormCCDF α θ 1 (n : ℝ) =
          ∫ y in Iic (n : ℝ), stableFormCPDF α θ 1 y := fun n ↦
        stableFormCCDF_eq_integral hα hθ one_pos hreg n
      simp_rw [heq] at hcdf_lim
      exact tendsto_nhds_unique hlim_int hcdf_lim
    rw [h1, ← stableFormCCDF_eq_integral hα hθ one_pos hreg x] at htot
    linarith
  have hterm_integrable : ∀ n : ℕ, 1 ≤ n →
      IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-(α * (n : ℝ) + 1))) (Ioi x) := fun n hn ↦
    integrableOn_Ioi_rpow_of_lt (by
      have : 0 < α * (n : ℝ) := mul_pos hα.1 (by positivity)
      linarith) hx
  have hpdf_ico : ∀ ξ : ℝ, stableFormCPDFSeriesSum ξ α θ N =
      ∑ n ∈ Finset.Ico 1 N,
        (Real.pi⁻¹ * ((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
          Real.Gamma (α * (n : ℝ) + 1) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)))) *
          ξ ^ (-(α * (n : ℝ) + 1)) := by
    intro ξ
    rw [stableFormCPDFSeriesSum_def, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hsum_eq : stableFormCCDFSeriesSum x α θ N =
      ∫ ξ in Ioi x, stableFormCPDFSeriesSum ξ α θ N := by
    have hterm_int : ∀ n : ℕ, 1 ≤ n →
        (∫ ξ in Ioi x, ξ ^ (-(α * (n : ℝ) + 1))) = (α * (n : ℝ))⁻¹ * x ^ (-(α * (n : ℝ))) := by
      intro n hn
      have hpow_neg : -(α * (n : ℝ) + 1) < -1 := by
        have : 0 < α * (n : ℝ) := mul_pos hα.1 (by positivity); linarith
      have hi := integral_Ioi_rpow_of_lt hpow_neg hx
      rw [show -(α * (n : ℝ) + 1) + 1 = -(α * (n : ℝ)) by ring] at hi
      rw [hi]
      have hαn : (α * (n : ℝ)) ≠ 0 := (mul_pos hα.1 (by exact_mod_cast hn)).ne'
      field_simp [hαn]
    simp_rw [hpdf_ico]
    rw [integral_finsetSum _ fun n hn ↦
        (hterm_integrable n (Finset.mem_Ico.mp hn).1).const_mul _,
      stableFormCCDFSeriesSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hαn : 0 < α * (n : ℝ) := mul_pos hα.1 (by positivity)
    rw [MeasureTheory.integral_const_mul, hterm_int n hn1, Real.Gamma_add_one hαn.ne']
    field_simp [hα.1.ne', (by positivity : (0 : ℝ) < (n : ℝ)).ne', Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have hint_ser : IntegrableOn (fun ξ ↦ stableFormCPDFSeriesSum ξ α θ N) (Ioi x) := by
    simp_rw [hpdf_ico]
    exact integrable_finsetSum _ fun n hn ↦
      (hterm_integrable n (Finset.mem_Ico.mp hn).1).const_mul _
  have hint_f : IntegrableOn f (Ioi x) :=
    (integrable_stableFormCPDF α θ 1).integrableOn.sub hint_ser
  have hint_rhs : IntegrableOn (fun ξ : ℝ ↦
      (C * Real.Gamma (α * (N : ℝ) + 1) / (Real.pi * (N.factorial : ℝ))) *
        ξ ^ (-(α * (N : ℝ) + 1))) (Ioi x) :=
    (hterm_integrable N hN).const_mul _
  have hdiff_eq : 1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ N =
      ∫ ξ in Ioi x, f ξ := by
    rw [hcdf_eq, hsum_eq, ← MeasureTheory.integral_sub
      (integrable_stableFormCPDF α θ 1).integrableOn hint_ser]
  rw [hdiff_eq]
  have hnorm_le : |∫ ξ in Ioi x, f ξ| ≤ ∫ ξ in Ioi x, |f ξ| := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (f := f)
  have hmono : ∫ ξ in Ioi x, |f ξ| ≤ ∫ ξ in Ioi x,
      (C * Real.Gamma (α * (N : ℝ) + 1) / (Real.pi * (N.factorial : ℝ))) *
        ξ ^ (-(α * (N : ℝ) + 1)) := by
    refine setIntegral_mono_on hint_f.abs hint_rhs measurableSet_Ioi fun ξ (hξ : x < ξ) ↦ ?_
    simpa [f, mul_assoc] using hpdf ξ hξ.le
  have hval :
      ∫ ξ in Ioi x,
        (C * Real.Gamma (α * (N : ℝ) + 1) / (Real.pi * (N.factorial : ℝ))) *
          ξ ^ (-(α * (N : ℝ) + 1)) =
        C * Real.Gamma (α * (N : ℝ)) / (Real.pi * (N.factorial : ℝ)) * x ^ (-(α * (N : ℝ))) := by
    have hαN : 0 < α * (N : ℝ) := mul_pos hα.1 (by positivity)
    have hi := integral_Ioi_rpow_of_lt (by linarith : -(α * (N : ℝ) + 1) < -1) hx
    rw [show -(α * (N : ℝ) + 1) + 1 = -(α * (N : ℝ)) by ring] at hi
    rw [MeasureTheory.integral_const_mul, hi, Real.Gamma_add_one hαN.ne']
    field_simp [hα.1.ne', (by positivity : (0 : ℝ) < (N : ℝ)).ne', Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]
  exact hnorm_le.trans (hmono.trans_eq hval)

/-- Global `x > 0` CDF remainder bound for `0 < α < 1`, `|θ| < 1`, and `1 ≤ N`. -/
theorem abs_one_sub_stableFormCCDF_sub_seriesSum_le_of_lt_one_pos {α θ x : ℝ}
    (hα : α ∈ Ioo 0 1) (hθ : |θ| < 1) (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    |1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ N| ≤
      Real.cos (Real.pi * |θ| / 2) ^ (-(α * (N : ℝ) + 1)) * Real.Gamma (α * (N : ℝ)) /
        (Real.pi * (N.factorial : ℝ)) * x ^ (-(α * (N : ℝ))) := by
  have hθ1 := theta_lt_one_adm hα hθ
  refine abs_tail_CDF_sub_seriesSum_le_of_pdf_bound ⟨hα.1, hα.2.le.trans one_le_two⟩ hθ1
    (Or.inl hα.2.ne) hx hN fun ξ hξ ↦ ?_
  exact abs_stableFormCPDF_sub_seriesSum_le_of_lt_one_pos hα hθ (hx.trans_le hξ) N

/-- Two-sided global `x ≠ 0` PDF remainder bound for `0 < α < 1` and `|θ| < 1`. -/
theorem abs_stableFormCPDF_sub_seriesSum_le_of_lt_one {α θ x : ℝ}
    (hα : α ∈ Ioo 0 1) (hθ : |θ| < 1) (hx : x ≠ 0) (N : ℕ) :
    |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum |x| α (θ * Real.sign x) N| ≤
      Real.cos (Real.pi * |θ| / 2) ^ (-(α * (N : ℝ) + 1)) * Real.Gamma (α * (N : ℝ) + 1) /
        (Real.pi * (N.factorial : ℝ)) * |x| ^ (-(α * (N : ℝ) + 1)) := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hθneg : |-θ| < 1 := by simpa [abs_neg] using hθ
    have h := abs_stableFormCPDF_sub_seriesSum_le_of_lt_one_pos hα hθneg (neg_pos.mpr hneg) N
    rw [abs_neg] at h
    rw [← neg_neg x, stableFormCPDF_neg]
    simpa [Real.sign_of_neg hneg, abs_of_neg hneg, mul_neg_one] using h
  · simpa [Real.sign_of_pos hpos, abs_of_pos hpos] using
      abs_stableFormCPDF_sub_seriesSum_le_of_lt_one_pos hα hθ hpos N

/-- Two-sided global `x ≠ 0` CDF remainder bound for `0 < α < 1`, `|θ| < 1`, and `1 ≤ N`. -/
theorem abs_stableFormCCDF_sub_seriesSum_le_of_lt_one {α θ x : ℝ}
    (hα : α ∈ Ioo 0 1) (hθ : |θ| < 1) (hx : x ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    |stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N| ≤
      Real.cos (Real.pi * |θ| / 2) ^ (-(α * (N : ℝ) + 1)) * Real.Gamma (α * (N : ℝ)) /
        (Real.pi * (N.factorial : ℝ)) * |x| ^ (-(α * (N : ℝ))) := by
  have hθ1 := theta_lt_one_adm hα hθ
  rw [stableFormCCDFApprox_def]
  rcases hx.lt_or_gt with hneg | hpos
  · have hθneg : |-θ| < 1 := by simpa [abs_neg] using hθ
    have hinv := stableFormCCDF_neg_eq ⟨hα.1, hα.2.le.trans one_le_two⟩ hθ1 one_pos
      (Or.inl hα.2.ne) (-x)
    rw [neg_neg] at hinv
    have h := abs_one_sub_stableFormCCDF_sub_seriesSum_le_of_lt_one_pos hα hθneg
      (neg_pos.mpr hneg) hN
    rw [abs_neg] at h
    have heq :
        stableFormCCDF α θ 1 x -
            (1 / 2 * (1 + Real.sign x) -
              Real.sign x * stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N) =
          1 - stableFormCCDF α (-θ) 1 (-x) - stableFormCCDFSeriesSum (-x) α (-θ) N := by
      rw [Real.sign_of_neg hneg, abs_of_neg hneg, hinv, mul_neg_one]; ring
    rw [heq, abs_of_neg hneg]
    exact h
  · have heq :
        stableFormCCDF α θ 1 x -
            (1 / 2 * (1 + Real.sign x) -
              Real.sign x * stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N) =
          -(1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ N) := by
      rw [Real.sign_of_pos hpos, abs_of_pos hpos, mul_one]; ring
    rw [heq, abs_neg, abs_of_pos hpos]
    exact abs_one_sub_stableFormCCDF_sub_seriesSum_le_of_lt_one_pos hα hθ hpos hN

/-! ### Theorems 1 and 2 at `|x| → ∞`
-/

private lemma eventually_absorb_next_term {α : ℝ} (hα : 0 < α) (N : ℕ)
    (A : ℝ) {B₂ B₁' : ℝ} (hB2_lt : B₂ < B₁') :
    ∀ᶠ x : ℝ in atTop,
      B₂ * x ^ (-(α * ((N + 1 : ℕ) : ℝ))) + A * x ^ (-(α * ((N + 2 : ℕ) : ℝ))) ≤
        B₁' * x ^ (-(α * ((N : ℝ) + 1))) := by
  have hC : 0 < B₁' - B₂ := sub_pos.mpr hB2_lt
  have hlim : Tendsto (fun x : ℝ ↦ A * x ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul A
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (eventually_le_nhds hC)] with x hx hAx
  have hpow_eq : x ^ (-(α * ((N + 2 : ℕ) : ℝ))) = x ^ (-α) * x ^ (-(α * ((N : ℝ) + 1))) := by
    rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  have hpow1_eq : x ^ (-(α * ((N + 1 : ℕ) : ℝ))) = x ^ (-(α * ((N : ℝ) + 1))) := by
    congr 1; push_cast; ring
  have hxp : 0 ≤ x ^ (-(α * ((N : ℝ) + 1))) := (Real.rpow_pos_of_pos hx _).le
  rw [hpow_eq, hpow1_eq]
  nlinarith

/-- Positive-coordinate **Theorem 1**: for any admissible `(α, θ)`
with `θ ≠ ±1` and any `N : ℕ`, `|g(x, α, θ) - g_N^\infty(x, α, θ)| ≤
stableFormCPDFRemainderBound x α N` holds eventually as `x → ∞`. -/
theorem abs_stableFormCPDF_sub_seriesSum_le_eventually_atTop {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) (N : ℕ) :
    ∀ᶠ x in atTop,
      |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ N| ≤
        stableFormCPDFRemainderBound x α N := by
  have hreg := reg_of_theta_ne hθ hθ_ne
  let δ := canonicalTiltAngle α θ
  have hδ0 : 0 < δ := canonicalTiltAngle_pos hα hθ hreg
  obtain ⟨hδ1, hδ2⟩ := canonicalTiltAngle_bounds hα hθ hreg
  let A : ℝ := Real.cos (δ - Real.pi / 2) ^ (-(α * ((N + 2 : ℕ) : ℝ) + 1)) *
    Real.Gamma (α * ((N + 2 : ℕ) : ℝ) + 1) / (Real.pi * ((N + 2 : ℕ).factorial : ℝ))
  let B₁ : ℝ := Real.Gamma (α * (N : ℝ) + 1) / (Real.pi * (N.factorial : ℝ))
  let B₂ : ℝ := Real.Gamma (α * ((N + 1 : ℕ) : ℝ) + 1) / (Real.pi * ((N + 1 : ℕ).factorial : ℝ))
  let B₁' : ℝ := Real.Gamma (α * ((N : ℝ) + 1) + 1) / (Real.pi * (N.factorial : ℝ))
  have hrem2 : ∀ x : ℝ, 0 < x →
      |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ (N + 2)| ≤
        A * x ^ (-(α * ((N + 2 : ℕ) : ℝ) + 1)) := fun x hx ↦
    abs_stableFormCPDF_sub_seriesSum_le_ray hα hθ hreg hx hδ0 hδ1 hδ2 (N + 2)
  have hsplit : ∀ x : ℝ,
      stableFormCPDFSeriesSum x α θ (N + 2) - stableFormCPDFSeriesSum x α θ N =
        Real.pi⁻¹ * ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ) *
            Real.Gamma (α * (N : ℝ) + 1) * Real.sin (Real.pi / 2 * α * (N : ℝ) * (1 + θ)) *
            x ^ (-(α * (N : ℝ) + 1))) +
          Real.pi⁻¹ * ((-1 : ℝ) ^ (N + 2) / ((N + 1 : ℕ).factorial : ℝ) *
            Real.Gamma (α * ((N + 1 : ℕ) : ℝ) + 1) *
            Real.sin (Real.pi / 2 * α * ((N + 1 : ℕ) : ℝ) * (1 + θ)) *
            x ^ (-(α * ((N + 1 : ℕ) : ℝ) + 1))) := by
    intro x; simp only [stableFormCPDFSeriesSum_def, Finset.sum_range_succ]; ring
  have hdiff_bound : ∀ x : ℝ, 0 < x →
      |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ N| ≤
        B₁ * x ^ (-(α * (N : ℝ) + 1)) +
          (B₂ * x ^ (-(α * ((N + 1 : ℕ) : ℝ) + 1)) +
            A * x ^ (-(α * ((N + 2 : ℕ) : ℝ) + 1))) := by
    intro x hx
    have hid : stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ N =
        (stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ (N + 2)) +
          (stableFormCPDFSeriesSum x α θ (N + 2) - stableFormCPDFSeriesSum x α θ N) := by
      ring
    rw [hid]
    have hsum_bd : |stableFormCPDFSeriesSum x α θ (N + 2) - stableFormCPDFSeriesSum x α θ N| ≤
        B₁ * x ^ (-(α * (N : ℝ) + 1)) + B₂ * x ^ (-(α * ((N + 1 : ℕ) : ℝ) + 1)) := by
      rw [hsplit x]
      exact (abs_add_le _ _).trans (add_le_add
        (abs_pdfSeriesTerm_le hα.1 hx N) (abs_pdfSeriesTerm_le hα.1 hx (N + 1)))
    exact (abs_add_le _ _).trans (by linarith [hrem2 x hx, hsum_bd])
  have hbound_rw : ∀ x : ℝ, 0 < x →
      stableFormCPDFRemainderBound x α N =
        B₁ * x ^ (-(α * (N : ℝ) + 1)) + B₁' * x ^ (-(α * ((N : ℝ) + 1) + 1)) := by
    intro x hx
    rw [stableFormCPDFRemainderBound_def, mul_add]
    have hxpow : x ^ (-(α * (N : ℝ) + 1)) * (x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1) + 1)) =
        Real.Gamma (α * ((N : ℝ) + 1) + 1) * x ^ (-(α * ((N : ℝ) + 1) + 1)) := by
      have h1 : x ^ (-(α * (N : ℝ) + 1)) * x ^ (-α) = x ^ (-(α * ((N : ℝ) + 1) + 1)) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      calc x ^ (-(α * (N : ℝ) + 1)) * (x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1) + 1))
          = Real.Gamma (α * ((N : ℝ) + 1) + 1) * (x ^ (-(α * (N : ℝ) + 1)) * x ^ (-α)) := by ring
        _ = Real.Gamma (α * ((N : ℝ) + 1) + 1) * x ^ (-(α * ((N : ℝ) + 1) + 1)) := by rw [h1]
    dsimp [B₁, B₁']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hxpow]; ring
  rcases eq_or_ne N 0 with rfl | hN0
  · have hB₁_pos : 0 < B₁ := by
      dsimp [B₁]
      have hG0 : 0 < Real.Gamma (α * ((0 : ℕ) : ℝ) + 1) :=
        Real.Gamma_pos_of_pos (by norm_num)
      have hden0 : 0 < Real.pi * ((0 : ℕ).factorial : ℝ) := by positivity
      exact div_pos hG0 hden0
    have hlim : Tendsto (fun x : ℝ ↦ B₂ * x ^ (-α) + A * x ^ (-(2 * α))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ B₂ * x ^ (-α)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hα.1).const_mul B₂
      have h2 : Tendsto (fun x : ℝ ↦ A * x ^ (-(2 * α))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (mul_pos zero_lt_two hα.1)).const_mul A
      simpa using h1.add h2
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (eventually_le_nhds hB₁_pos)] with x hx hAx
    rw [hbound_rw x hx]
    have hxp1 : x ^ (-(α * ((0 + 1 : ℕ) : ℝ) + 1)) =
        x ^ (-α) * x ^ (-(α * ((0 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add hx]; congr 1; push_cast; ring
    have hxp2 : x ^ (-(α * ((0 + 2 : ℕ) : ℝ) + 1)) =
        x ^ (-(2 * α)) * x ^ (-(α * ((0 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add hx]; congr 1; push_cast; ring
    have hsum_02 : stableFormCPDFSeriesSum x α θ 2 =
        Real.pi⁻¹ * ((-1 : ℝ) ^ 2 / ((0 + 1 : ℕ).factorial : ℝ) *
          Real.Gamma (α * ((0 + 1 : ℕ) : ℝ) + 1) *
          Real.sin (Real.pi / 2 * α * ((0 + 1 : ℕ) : ℝ) * (1 + θ)) *
          x ^ (-(α * ((0 + 1 : ℕ) : ℝ) + 1))) := by
      rw [stableFormCPDFSeriesSum_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.factorial_zero]
    have h0eq : stableFormCPDFSeriesSum x α θ 0 = 0 := by
      rw [stableFormCPDFSeriesSum_def]; simp
    have hbd0 : |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ 0| ≤
        B₂ * x ^ (-(α * ((0 + 1 : ℕ) : ℝ) + 1)) + A * x ^ (-(α * ((0 + 2 : ℕ) : ℝ) + 1)) := by
      have hid : stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ 0 =
          (stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ 2) +
            stableFormCPDFSeriesSum x α θ 2 := by rw [h0eq]; ring
      rw [hid]
      have hss : |stableFormCPDFSeriesSum x α θ 2| ≤ B₂ * x ^ (-(α * ((0 + 1 : ℕ) : ℝ) + 1)) := by
        rw [hsum_02]; exact abs_pdfSeriesTerm_le hα.1 hx 1
      exact (abs_add_le _ _).trans (by linarith [hrem2 x hx, hss])
    have hxp : 0 ≤ x ^ (-(α * ((0 : ℕ) : ℝ) + 1)) := (Real.rpow_pos_of_pos hx _).le
    have hleB1 : B₂ * x ^ (-(α * ((0 + 1 : ℕ) : ℝ) + 1)) +
        A * x ^ (-(α * ((0 + 2 : ℕ) : ℝ) + 1)) ≤ B₁ * x ^ (-(α * ((0 : ℕ) : ℝ) + 1)) := by
      rw [hxp1, hxp2]; nlinarith
    have hB1'_nn : 0 ≤ B₁' * x ^ (-(α * (((0 : ℕ) : ℝ) + 1) + 1)) := by
      have hG1 : 0 < Real.Gamma (α * (((0 : ℕ) : ℝ) + 1) + 1) :=
        Real.Gamma_pos_of_pos (by push_cast; linarith [hα.1])
      have hden0 : 0 < Real.pi * ((0 : ℕ).factorial : ℝ) := by positivity
      exact mul_nonneg (div_pos hG1 hden0).le (Real.rpow_pos_of_pos hx _).le
    exact hbd0.trans (by linarith [hleB1, hB1'_nn])
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hfac : ((N + 1 : ℕ).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ N
    have hB2_lt : B₂ < B₁' := by
      dsimp [B₂, B₁']
      rw [Nat.cast_add, Nat.cast_one, hfac]
      have hnum : 0 < Real.Gamma (α * ((N : ℝ) + 1) + 1) :=
        Real.Gamma_pos_of_pos (by linarith [hα.1, mul_nonneg hα.1.le (Nat.cast_nonneg N)])
      have hden1 : 0 < Real.pi * (N.factorial : ℝ) := by positivity
      have hN_gt : (1 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ hN1
      have hden2 : Real.pi * (N.factorial : ℝ) <
          Real.pi * (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) := by
        nlinarith [Real.pi_pos, show (0 : ℝ) < (N.factorial : ℝ) by positivity]
      exact div_lt_div_of_pos_left hnum hden1 hden2
    have hC_pos : 0 < B₁' - B₂ := sub_pos.mpr hB2_lt
    have hlim : Tendsto (fun x : ℝ ↦ A * x ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα.1).const_mul A
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (eventually_le_nhds hC_pos)] with x hx hAx
    rw [hbound_rw x hx]
    have hpow_eq : x ^ (-(α * ((N + 2 : ℕ) : ℝ) + 1)) =
        x ^ (-α) * x ^ (-(α * ((N : ℝ) + 1) + 1)) := by
      rw [← Real.rpow_add hx]; congr 1; push_cast; ring
    have hpow1_eq : x ^ (-(α * ((N + 1 : ℕ) : ℝ) + 1)) = x ^ (-(α * ((N : ℝ) + 1) + 1)) := by
      congr 1; push_cast; ring
    have hxp : 0 ≤ x ^ (-(α * ((N : ℝ) + 1) + 1)) := (Real.rpow_pos_of_pos hx _).le
    have hdom : B₂ * x ^ (-(α * ((N + 1 : ℕ) : ℝ) + 1)) +
        A * x ^ (-(α * ((N + 2 : ℕ) : ℝ) + 1)) ≤ B₁' * x ^ (-(α * ((N : ℝ) + 1) + 1)) := by
      rw [hpow_eq, hpow1_eq]; nlinarith
    exact (hdiff_bound x hx).trans (by linarith)

/-- Two-sided **Theorem 1**: for any admissible `(α, θ)` with
`θ ≠ ±1` and any `N : ℕ`, `|g(x, α, θ) - g_N^\infty(|x|, α, θ * sign x)| ≤
stableFormCPDFRemainderBound |x| α N` as `|x| → ∞` (`cocompact ℝ`). -/
theorem abs_stableFormCPDF_sub_seriesSum_le_eventually {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) (N : ℕ) :
    ∀ᶠ x in Filter.cocompact ℝ,
      |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum |x| α (θ * Real.sign x) N| ≤
        stableFormCPDFRemainderBound |x| α N := by
  have hθneg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using hθ
  have hθneg_ne : |-θ| ≠ 1 := by simpa [abs_neg] using hθ_ne
  have hpos := abs_stableFormCPDF_sub_seriesSum_le_eventually_atTop hα hθ hθ_ne N
  have hneg := abs_stableFormCPDF_sub_seriesSum_le_eventually_atTop hα hθneg hθneg_ne N
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  refine ⟨?_, ?_⟩
  · refine ((eventually_lt_atBot (0 : ℝ)).and
      (tendsto_neg_atBot_atTop.eventually hneg)).mono fun x ⟨hx, hxbd⟩ ↦ ?_
    rw [Real.sign_of_neg hx, abs_of_neg hx, mul_neg_one, ← neg_neg x, stableFormCPDF_neg]
    simpa only [neg_neg] using hxbd
  · refine ((eventually_gt_atTop (0 : ℝ)).and hpos).mono fun x ⟨hx, hxbd⟩ ↦ ?_
    simpa [Real.sign_of_pos hx, abs_of_pos hx] using hxbd

/-- Positive-coordinate **Theorem 2**: for any
admissible `(α, θ)` with `θ ≠ ±1` and any `1 ≤ N`,
`|1 - G(x, α, θ) - G_N^\infty(x, α, θ)| ≤ stableFormCCDFRemainderBound x α N`
eventually as `x → ∞`. -/
theorem abs_one_sub_stableFormCCDF_sub_seriesSum_le_eventually_atTop {α θ : ℝ}
    (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᶠ x in atTop,
      |1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ N| ≤
        stableFormCCDFRemainderBound x α N := by
  have hreg := reg_of_theta_ne hθ hθ_ne
  let δ := canonicalTiltAngle α θ
  have hδ0 : 0 < δ := canonicalTiltAngle_pos hα hθ hreg
  obtain ⟨hδ1, hδ2⟩ := canonicalTiltAngle_bounds hα hθ hreg
  let A : ℝ := Real.cos (δ - Real.pi / 2) ^ (-(α * ((N + 2 : ℕ) : ℝ) + 1)) *
    Real.Gamma (α * ((N + 2 : ℕ) : ℝ)) / (Real.pi * ((N + 2 : ℕ).factorial : ℝ))
  let B₁ : ℝ := Real.Gamma (α * (N : ℝ)) / (Real.pi * (N.factorial : ℝ))
  let B₂ : ℝ := Real.Gamma (α * ((N + 1 : ℕ) : ℝ)) / (Real.pi * ((N + 1 : ℕ).factorial : ℝ))
  let B₁' : ℝ := Real.Gamma (α * ((N : ℝ) + 1)) / (Real.pi * (N.factorial : ℝ))
  have hB2_lt : B₂ < B₁' := by
    have hfac : ((N + 1 : ℕ).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ N
    have hN_gt : (1 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ hN
    dsimp [B₂, B₁']
    rw [Nat.cast_add, Nat.cast_one, hfac]
    have hnum : 0 < Real.Gamma (α * ((N : ℝ) + 1)) :=
      Real.Gamma_pos_of_pos (mul_pos hα.1 (by positivity))
    have hden1 : 0 < Real.pi * (N.factorial : ℝ) := by positivity
    have hden2 : Real.pi * (N.factorial : ℝ) <
        Real.pi * (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) := by
      nlinarith [Real.pi_pos, show (0 : ℝ) < (N.factorial : ℝ) by positivity]
    exact div_lt_div_of_pos_left hnum hden1 hden2
  have hcdf_N2 : ∀ x : ℝ, 0 < x →
      |1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ (N + 2)| ≤
        A * x ^ (-(α * ((N + 2 : ℕ) : ℝ))) := fun x hx ↦
    abs_tail_CDF_sub_seriesSum_le_of_pdf_bound hα hθ hreg hx (by omega : 1 ≤ N + 2) fun ξ hξ ↦
      abs_stableFormCPDF_sub_seriesSum_le_ray hα hθ hreg (hx.trans_le hξ) hδ0 hδ1 hδ2 (N + 2)
  have hsplit : ∀ x : ℝ,
      stableFormCCDFSeriesSum x α θ (N + 2) - stableFormCCDFSeriesSum x α θ N =
        Real.pi⁻¹ * ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ) *
            Real.Gamma (α * (N : ℝ)) * Real.sin (Real.pi / 2 * α * (N : ℝ) * (1 + θ)) *
            x ^ (-(α * (N : ℝ)))) +
          Real.pi⁻¹ * ((-1 : ℝ) ^ (N + 2) / ((N + 1 : ℕ).factorial : ℝ) *
            Real.Gamma (α * ((N + 1 : ℕ) : ℝ)) *
            Real.sin (Real.pi / 2 * α * ((N + 1 : ℕ) : ℝ) * (1 + θ)) *
            x ^ (-(α * ((N + 1 : ℕ) : ℝ)))) := by
    intro x; rw [stableFormCCDFSeriesSum_succ (by omega : 1 ≤ N + 1),
      stableFormCCDFSeriesSum_succ hN]; ring
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_absorb_next_term hα.1 N A hB2_lt] with x hx hdom
  have hid : 1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ N =
      (1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ (N + 2)) +
        (stableFormCCDFSeriesSum x α θ (N + 2) - stableFormCCDFSeriesSum x α θ N) := by
    ring
  have hsum_bd : |stableFormCCDFSeriesSum x α θ (N + 2) - stableFormCCDFSeriesSum x α θ N| ≤
      B₁ * x ^ (-(α * (N : ℝ))) + B₂ * x ^ (-(α * ((N + 1 : ℕ) : ℝ))) := by
    rw [hsplit x]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_cdfSeriesTerm_le hα.1 hx hN) (abs_cdfSeriesTerm_le hα.1 hx (by omega)))
  have hbound_rw :
      stableFormCCDFRemainderBound x α N =
        B₁ * x ^ (-(α * (N : ℝ))) + B₁' * x ^ (-(α * ((N : ℝ) + 1))) := by
    rw [stableFormCCDFRemainderBound_def, mul_add]
    have hxpow : x ^ (-(α * (N : ℝ))) * (x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1))) =
        Real.Gamma (α * ((N : ℝ) + 1)) * x ^ (-(α * ((N : ℝ) + 1))) := by
      have h1 : x ^ (-(α * (N : ℝ))) * x ^ (-α) = x ^ (-(α * ((N : ℝ) + 1))) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      calc x ^ (-(α * (N : ℝ))) * (x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)))
          = Real.Gamma (α * ((N : ℝ) + 1)) * (x ^ (-(α * (N : ℝ))) * x ^ (-α)) := by ring
        _ = Real.Gamma (α * ((N : ℝ) + 1)) * x ^ (-(α * ((N : ℝ) + 1))) := by rw [h1]
    dsimp [B₁, B₁']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hxpow]; ring
  rw [hbound_rw, hid]
  exact (abs_add_le _ _).trans (by linarith [hcdf_N2 x hx, hsum_bd, hdom])

/-- Two-sided **Theorem 2**: for any admissible `(α, θ)` with `θ ≠ ±1` and any `1 ≤ N`, the
two-sided
approximation error `|G(x, α, θ) - G_N(x, α, θ)|` is bounded by
`stableFormCCDFRemainderBound |x| α N` as `|x| → ∞` (`cocompact ℝ`). -/
theorem abs_stableFormCCDF_sub_seriesSum_le_eventually {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᶠ x in Filter.cocompact ℝ,
      |stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N| ≤
        stableFormCCDFRemainderBound |x| α N := by
  have hreg := reg_of_theta_ne hθ hθ_ne
  have hθneg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using hθ
  have hθneg_ne : |-θ| ≠ 1 := by simpa [abs_neg] using hθ_ne
  have hpos := abs_one_sub_stableFormCCDF_sub_seriesSum_le_eventually_atTop hα hθ hθ_ne hN
  have hneg := abs_one_sub_stableFormCCDF_sub_seriesSum_le_eventually_atTop hα hθneg hθneg_ne hN
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  refine ⟨?_, ?_⟩
  · refine ((eventually_lt_atBot (0 : ℝ)).and
      (tendsto_neg_atBot_atTop.eventually hneg)).mono fun x ⟨hx, hxbd⟩ ↦ ?_
    have hinv := stableFormCCDF_neg_eq hα hθ one_pos hreg (-x)
    rw [neg_neg] at hinv
    rw [stableFormCCDFApprox_def, Real.sign_of_neg hx, abs_of_neg hx, hinv, mul_neg_one]
    have heq :
        1 - stableFormCCDF α (-θ) 1 (-x) -
            (1 / 2 * (1 + (-1 : ℝ)) - (-1 : ℝ) * stableFormCCDFSeriesSum (-x) α (-θ) N) =
          1 - stableFormCCDF α (-θ) 1 (-x) - stableFormCCDFSeriesSum (-x) α (-θ) N := by
      ring
    rwa [heq]
  · refine ((eventually_gt_atTop (0 : ℝ)).and hpos).mono fun x ⟨hx, hxbd⟩ ↦ ?_
    rw [stableFormCCDFApprox_def, Real.sign_of_pos hx, abs_of_pos hx, mul_one]
    have heq :
        stableFormCCDF α θ 1 x -
            (1 / 2 * (1 + (1 : ℝ)) - (1 : ℝ) * stableFormCCDFSeriesSum x α θ N) =
          -(1 - stableFormCCDF α θ 1 x - stableFormCCDFSeriesSum x α θ N) := by
      ring
    rwa [heq, abs_neg]

end Papers.arxiv_2303_12488
