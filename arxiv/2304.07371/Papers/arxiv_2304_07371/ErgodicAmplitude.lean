module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.Prelims

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Steady-State Amplitude for Ergodic Configurations

This module formalizes the steady-state amplitude analysis in Section 5 (*"Response of general
ergodic configurations"*) of Alex V. Plyukhin, *"Nonergodic Brownian oscillator: High-frequency
response"*, `arXiv:2304.07371v1` (Phys. Rev. E 107, 044107, 2023),
`paper.tex` (lines 467–563).

## Main declarations

- `Papers.arxiv_2304_07371.steadyAmplitude_integrable_of_le_critical`,
  `Papers.arxiv_2304_07371.steadyAmplitude_not_integrable_critical`:
  convergence of the steady-state amplitude integral on the subcritical domain
  $(\lambda \le \lambda_c, \Lambda \ge 1) \setminus \{(\lambda_c, 1)\}$ and divergence at
  $(\lambda_c, 1)$.
- `Papers.arxiv_2304_07371.steadyAmplitude_eq_of_le_critical`,
  `Papers.arxiv_2304_07371.steadyAmplitude_pos_of_le_critical`:
  closed-form evaluation $A(\lambda, \Lambda) = 2 / (\Lambda^2 + \Lambda\sqrt{\Lambda^2 - 1} -
  2\lambda^2) > 0$.
- `Papers.arxiv_2304_07371.steadyAmplitude_half_one`:
  special ergodic evaluation $A(1/2, 1) = 4$.

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, Section V):
- `paper.tex:515-521`: `steadyAmplitude_integrable_of_le_critical`,
  `steadyAmplitude_not_integrable_critical`.
- Eq. (27), `paper.tex:549-552`: `steadyAmplitude_eq_of_le_critical`,
  `steadyAmplitude_pos_of_le_critical`.
- `paper.tex:540-544`: `steadyAmplitude_half_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_07371

/-! ### Shared parameter bounds, integrability, and integrand algebra -/

lemma l_sq_le_half_of_le_critical {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ criticalDimlessFreq) : l ^ 2 ≤ 1 / 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hle : l * Real.sqrt 2 ≤ 1 := by rwa [criticalDimlessFreq_def, le_div_iff₀ hs2] at hl
  have hsq : (l * Real.sqrt 2) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hl0 hs2.le]
  have hsq2 : (l * Real.sqrt 2) ^ 2 = 2 * l ^ 2 := by
    calc (l * Real.sqrt 2) ^ 2 = l ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 2 * l ^ 2 := by rw [Real.sq_sqrt two_pos.le]; ring
  linarith

lemma l_sq_lt_half_of_lt_critical {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l < criticalDimlessFreq) : l ^ 2 < 1 / 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlt : l * Real.sqrt 2 < 1 := by rwa [criticalDimlessFreq_def, lt_div_iff₀ hs2] at hl
  have hsq : (l * Real.sqrt 2) ^ 2 < 1 := by nlinarith [mul_nonneg hl0 hs2.le]
  have hsq2 : (l * Real.sqrt 2) ^ 2 = 2 * l ^ 2 := by
    calc (l * Real.sqrt 2) ^ 2 = l ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 2 * l ^ 2 := by rw [Real.sq_sqrt two_pos.le]; ring
  linarith

lemma criticalDimlessFreq_sq : criticalDimlessFreq ^ 2 = 1 / 2 := by
  rw [criticalDimlessFreq_def, div_pow, one_pow, Real.sq_sqrt two_pos.le]

lemma sqrt_div_one_sub_sq {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    Real.sqrt (1 - x ^ 2) / (1 - x ^ 2) = (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  nth_rw 2 [← Real.rpow_one (1 - x ^ 2)]
  rw [← Real.rpow_sub hx]
  norm_num

lemma integrableOn_Ioo_one_sub_sq_inv_sqrt :
    IntegrableOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (-1 / 2 : ℝ)) (Ioo 0 1) := by
  rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num]
  exact (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 1 / 2) (by norm_num)).mono_set
    (Ioo_subset_Ioo (by norm_num) le_rfl)

lemma ergodicDenom_pos_of_pos_lt_critical {l : ℝ} (hl0 : 0 < l)
    (hl : l < criticalDimlessFreq) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) 1, c ≤ (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := by
  have hl2 : l ^ 2 < 1 / 2 := l_sq_lt_half_of_lt_critical hl0.le hl
  refine ⟨min ((2 * l ^ 2 - 1) ^ 2) (4 * l ^ 4),
    lt_min (sq_pos_of_ne_zero (by linarith)) (by positivity), fun x hx ↦ ?_⟩
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hm1 : min ((2 * l ^ 2 - 1) ^ 2) (4 * l ^ 4) ≤ (2 * l ^ 2 - 1) ^ 2 := min_le_left _ _
  have hm2 : min ((2 * l ^ 2 - 1) ^ 2) (4 * l ^ 4) ≤ 4 * l ^ 4 := min_le_right _ _
  have hid : (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 =
      (2 * l ^ 2 - 1) ^ 2 * x ^ 2 + 4 * l ^ 4 * (1 - x ^ 2) := by ring
  rw [hid]
  calc min ((2 * l ^ 2 - 1) ^ 2) (4 * l ^ 4)
      = min ((2 * l ^ 2 - 1) ^ 2) (4 * l ^ 4) * x ^ 2 +
          min ((2 * l ^ 2 - 1) ^ 2) (4 * l ^ 4) * (1 - x ^ 2) := by ring
    _ ≤ (2 * l ^ 2 - 1) ^ 2 * x ^ 2 + 4 * l ^ 4 * (1 - x ^ 2) := by nlinarith [sq_nonneg x]

lemma ergodicDenom_ne_zero_Ioo {l L x : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ criticalDimlessFreq) (hL : 1 ≤ L) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) ≠ 0 := by
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hLx : 0 < L ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  refine mul_ne_zero ?_ hLx.ne'
  rcases hl0.eq_or_lt with rfl | hl_pos
  · have hx0 : x ≠ 0 := hx.1.ne'
    norm_num [hx0]
  · have hd1_ge : 4 * l ^ 4 * (1 - x ^ 2) ≤ (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := by
      have hid : (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 =
          (2 * l ^ 2 - 1) ^ 2 * x ^ 2 + 4 * l ^ 4 * (1 - x ^ 2) := by ring
      rw [hid]; nlinarith [sq_nonneg ((2 * l ^ 2 - 1) * x)]
    exact (lt_of_lt_of_le (mul_pos (by positivity) hx1) hd1_ge).ne'

lemma intervalIntegrable_ergodic_weighted {l L M : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ criticalDimlessFreq) (hL : 1 ≤ L)
    (hne : ¬ (l = criticalDimlessFreq ∧ L = 1)) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∀ x ∈ Ioo (0 : ℝ) 1, |φ x| ≤ M * x ^ 2) :
    IntervalIntegrable
      (fun x : ℝ ↦ φ x * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ φ x * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)))
      (volume.restrict (Ioo 0 1)) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      ergodicDenom_ne_zero_Ioo hl0 hl hL hx).aestronglyMeasurable measurableSet_Ioo
  have hM0 : 0 ≤ M := by
    have := (abs_nonneg (φ (1 / 2))).trans (hφ_bd (1 / 2) ⟨by norm_num, by norm_num⟩)
    nlinarith
  rcases hl0.eq_or_lt with rfl | hl_pos
  · refine (integrableOn_Ioo_one_sub_sq_inv_sqrt.const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hLx : 0 < L ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden : ((1 - 4 * (0 : ℝ) ^ 2) * x ^ 2 + 4 * (0 : ℝ) ^ 4) * (L ^ 2 - x ^ 2) =
        x ^ 2 * (L ^ 2 - x ^ 2) := by ring
    rw [hden, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_ne_zero hx0),
      abs_of_pos hLx, abs_of_nonneg (Real.sqrt_nonneg _), ← sqrt_div_one_sub_sq hx1]
    calc |φ x| * Real.sqrt (1 - x ^ 2) / (x ^ 2 * (L ^ 2 - x ^ 2))
        ≤ (M * x ^ 2) * Real.sqrt (1 - x ^ 2) / (x ^ 2 * (1 - x ^ 2)) := by
            gcongr
            · exact hφ_bd x hx
            · nlinarith
      _ = M * (Real.sqrt (1 - x ^ 2) / (1 - x ^ 2)) := by field_simp [hx0]
  · rcases hL.eq_or_lt with rfl | hL_gt
    · obtain ⟨c, hc, hden⟩ :=
        ergodicDenom_pos_of_pos_lt_critical hl_pos (lt_of_le_of_ne hl fun h ↦ hne ⟨h, rfl⟩)
      refine (integrableOn_Ioo_one_sub_sq_inv_sqrt.const_mul (M * c⁻¹)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
        lt_of_lt_of_le hc (hden x ⟨hx.1.le, hx.2.le⟩)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hd1,
        abs_of_pos (by linarith : 0 < (1 : ℝ) ^ 2 - x ^ 2),
        abs_of_nonneg (Real.sqrt_nonneg _), ← sqrt_div_one_sub_sq hx1]
      calc |φ x| * Real.sqrt (1 - x ^ 2) /
            (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * ((1 : ℝ) ^ 2 - x ^ 2))
          ≤ (M * 1) * Real.sqrt (1 - x ^ 2) / (c * (1 - x ^ 2)) := by
              have hφx : |φ x| ≤ M * 1 := by have := hφ_bd x hx; nlinarith [hx.1, hx.2]
              have hdenx : c * (1 - x ^ 2) ≤
                  ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * ((1 : ℝ) ^ 2 - x ^ 2) := by
                have := hden x ⟨hx.1.le, hx.2.le⟩
                nlinarith
              exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hdenx
        _ = M * c⁻¹ * (Real.sqrt (1 - x ^ 2) / (1 - x ^ 2)) := by
              field_simp [hc.ne', hx1.ne']
    · have hl4 : 0 < 4 * l ^ 4 := by positivity
      have hL2 : 0 < L ^ 2 - 1 := by nlinarith
      refine (integrableOn_Ioo_one_sub_sq_inv_sqrt.const_mul
        (M * ((4 * l ^ 4) * (L ^ 2 - 1))⁻¹)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hLx : 0 < L ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1_ge : 4 * l ^ 4 * (1 - x ^ 2) ≤ (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := by
        have hid : (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 =
            (2 * l ^ 2 - 1) ^ 2 * x ^ 2 + 4 * l ^ 4 * (1 - x ^ 2) := by ring
        rw [hid]; nlinarith [sq_nonneg ((2 * l ^ 2 - 1) * x)]
      have hd1_pos : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
        lt_of_lt_of_le (mul_pos hl4 hx1) hd1_ge
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hd1_pos, abs_of_pos hLx,
        abs_of_nonneg (Real.sqrt_nonneg _), ← sqrt_div_one_sub_sq hx1]
      calc |φ x| * Real.sqrt (1 - x ^ 2) /
            (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
          ≤ (M * 1) * Real.sqrt (1 - x ^ 2) / ((4 * l ^ 4 * (1 - x ^ 2)) * (L ^ 2 - 1)) := by
              have hφx : |φ x| ≤ M * 1 := by have := hφ_bd x hx; nlinarith [hx.1, hx.2]
              have hdenx : (4 * l ^ 4 * (1 - x ^ 2)) * (L ^ 2 - 1) ≤
                  ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) := by
                have hLx' : L ^ 2 - 1 ≤ L ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
                exact mul_le_mul hd1_ge hLx' hL2.le hd1_pos.le
              exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hdenx
        _ = M * ((4 * l ^ 4) * (L ^ 2 - 1))⁻¹ * (Real.sqrt (1 - x ^ 2) / (1 - x ^ 2)) := by
              field_simp [hl4.ne', hL2.ne', hx1.ne']

/-! ### Convergence and critical divergence of the steady-state amplitude integral -/

/-- For $(\lambda \le \lambda_c, \Lambda \ge 1) \setminus \{(\lambda_c, 1)\}$, the integrand of
$A(\lambda, \Lambda)$ is interval integrable on $[0, 1]$ (`paper.tex:515-518`). -/
theorem steadyAmplitude_integrable_of_le_critical {l L : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ criticalDimlessFreq) (hL : 1 ≤ L)
    (hne : ¬ (l = criticalDimlessFreq ∧ L = 1)) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)))
      volume 0 1 :=
  intervalIntegrable_ergodic_weighted (M := 1) hl0 hl hL hne (by fun_prop) fun x _ ↦ by
    rw [abs_of_nonneg (sq_nonneg x), one_mul]

/-- At the critical point $(\lambda_c, 1)$, the integrand of $A(\lambda_c, 1)$ behaves as
$(1 - x^2)^{-3/2}$ near $x = 1$ and is not integrable on $[0, 1]$ (`paper.tex:519-521`). -/
theorem steadyAmplitude_not_integrable_critical :
    ¬ IntervalIntegrable
      (fun x : ℝ ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * criticalDimlessFreq ^ 2) * x ^ 2 + 4 * criticalDimlessFreq ^ 4) *
          ((1 : ℝ) ^ 2 - x ^ 2)))
      volume 0 1 := by
  intro hint
  have hIoo : IntegrableOn
      (fun x : ℝ ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * criticalDimlessFreq ^ 2) * x ^ 2 + 4 * criticalDimlessFreq ^ 4) *
          ((1 : ℝ) ^ 2 - x ^ 2)))
      (Ioo (1 / 2) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hint).mono_set
      (Ioo_subset_Ioo (by norm_num) le_rfl)
  have hc4 : criticalDimlessFreq ^ 4 = 1 / 4 := by
    calc criticalDimlessFreq ^ 4 = (criticalDimlessFreq ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [criticalDimlessFreq_sq]; norm_num
  have hdom : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-3 / 2 : ℝ)) (Ioo (1 / 2 : ℝ) 1) := by
    have hconst : (0 : ℝ) < (1 / 4) * (2 : ℝ) ^ (-3 / 2 : ℝ) := by positivity
    have hcont_dom : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (-3 / 2 : ℝ)) (Ioo (1 / 2 : ℝ) 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
        Or.inl (sub_ne_zero.mpr hx.2.ne')
    have hmeas_dom : AEStronglyMeasurable (fun x : ℝ ↦ (1 - x) ^ (-3 / 2 : ℝ))
        (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
      hcont_dom.aestronglyMeasurable measurableSet_Ioo
    refine ((hIoo.const_mul ((1 / 4) * (2 : ℝ) ^ (-3 / 2 : ℝ))⁻¹).mono' hmeas_dom ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx0 : 0 < 1 - x := sub_pos.mpr hx.2
    have hden : ((1 - 4 * criticalDimlessFreq ^ 2) * x ^ 2 + 4 * criticalDimlessFreq ^ 4) *
        ((1 : ℝ) ^ 2 - x ^ 2) = (1 - x ^ 2) ^ 2 := by
      rw [criticalDimlessFreq_sq, hc4]; ring
    have hrpow : Real.sqrt (1 - x ^ 2) / (1 - x ^ 2) ^ 2 = (1 - x ^ 2) ^ (-3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - x ^ 2) 2, ← Real.rpow_sub hx1]; norm_num
    have hrpow_le : (2 : ℝ) ^ (-3 / 2 : ℝ) * (1 - x) ^ (-3 / 2 : ℝ) ≤
        (1 - x ^ 2) ^ (-3 / 2 : ℝ) := by
      rw [← Real.mul_rpow two_pos.le hx0.le]
      exact Real.rpow_le_rpow_of_nonpos hx1 (by nlinarith [hx.1, hx.2]) (by norm_num)
    have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), hden, mul_div_assoc, hrpow]
    calc (1 - x) ^ (-3 / 2 : ℝ)
        = ((1 / 4) * (2 : ℝ) ^ (-3 / 2 : ℝ))⁻¹ *
            ((1 / 4) * ((2 : ℝ) ^ (-3 / 2 : ℝ) * (1 - x) ^ (-3 / 2 : ℝ))) := by
              field_simp [hconst.ne']
      _ ≤ ((1 / 4) * (2 : ℝ) ^ (-3 / 2 : ℝ))⁻¹ * (x ^ 2 * (1 - x ^ 2) ^ (-3 / 2 : ℝ)) := by
            gcongr
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ)) volume 0 (1 / 2) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hdom
    have hsym := (h1.comp_sub_left 1).symm
    have heq0 : (1 : ℝ) - 1 = 0 := sub_self 1
    have heq1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [heq0, heq1] at hsym
    exact hsym.congr fun u _ ↦ by rw [sub_sub_cancel]
  have hIoo_u : IntegrableOn (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ)) (Ioo 0 (1 / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hint_u
  set M : ℝ := ∫ u in Ioo (0 : ℝ) (1 / 2), u ^ (-3 / 2 : ℝ)
  set C : ℝ := 2 * (1 / 2 : ℝ) ^ (-1 / 2 : ℝ)
  set B : ℝ := |M| + |C| + 1
  have hB : 0 < B := by positivity
  set ε : ℝ := min (1 / 4) (B⁻¹ ^ 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (sq_pos_of_pos (inv_pos.mpr hB))
  have hε_half : ε ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hle_M : ∫ u in ε..(1 / 2), u ^ (-3 / 2 : ℝ) ≤ M := by
    rw [intervalIntegral.integral_of_le hε_half, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hIoo_u
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ Real.rpow_nonneg hu.1.le _)
      (Eventually.of_forall fun u hu ↦ ⟨lt_trans hε0 hu.1, hu.2⟩)
  have heval : ∫ u in ε..(1 / 2), u ^ (-3 / 2 : ℝ) = 2 * ε ^ (-1 / 2 : ℝ) - C := by
    rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
      rw [uIcc_of_le hε_half] at h; linarith [h.1]⟩)]
    rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]; dsimp [C]; ring
  rw [heval] at hle_M
  have hε_rpow : B ≤ ε ^ (-1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hε0 (min_le_right (1 / 4) (B⁻¹ ^ 2))
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have h2 : (B⁻¹ ^ 2) ^ (-1 / 2 : ℝ) = B := by
      rw [← Real.rpow_natCast (B⁻¹) 2, ← Real.rpow_mul (inv_nonneg.mpr hB.le)]
      norm_num [Real.rpow_neg_one, inv_inv]
    linarith
  have hM_le : M ≤ |M| := le_abs_self M
  have hC_le : C ≤ |C| := le_abs_self C
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hB_def : B = |M| + |C| + 1 := rfl
  linarith

/-! ### Closed-form evaluation and positivity of the steady-state amplitude -/

private lemma integrableOn_Ioi_inv_mul_sq_add_sq {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ 1 / (p ^ 2 * t ^ 2 + q ^ 2)) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ ↦ q⁻¹ ^ 2 * (1 + (p / q * t) ^ 2)⁻¹) (Ioi 0) :=
    ((integrable_inv_one_add_mul_sq (div_ne_zero hp hq)).integrableOn
      (s := Ioi 0)).const_mul (q⁻¹ ^ 2)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  field_simp [hq]; ring

private lemma integral_Ioi_inv_mul_sq_add_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), 1 / (p ^ 2 * t ^ 2 + q ^ 2) = Real.pi / (2 * p * q) := by
  let ψ : ℝ → ℝ := fun u ↦ (q / p) * u
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, ψ]
    refine ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos (div_pos hq hp) hu, fun ht ↦
      ⟨(p / q) * t, mul_pos (div_pos hp hq) ht, ?_⟩⟩
    field_simp [hp.ne', hq.ne']
  have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) :=
    (mul_right_injective₀ (div_pos hq hp).ne').injOn
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul (q / p)).hasDerivWithinAt) hψ_inj
    (fun t : ℝ ↦ 1 / (p ^ 2 * t ^ 2 + q ^ 2))
  rw [hψ_img] at hsub
  rw [hsub]
  have hcongr : (∫ u in Ioi (0 : ℝ), |q / p * 1| • (1 / (p ^ 2 * (ψ u) ^ 2 + q ^ 2))) =
      (1 / (p * q)) * ∫ u in Ioi (0 : ℝ), (1 + u ^ 2)⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [smul_eq_mul, mul_one, abs_of_pos (div_pos hq hp), ψ]
    field_simp [hp.ne', hq.ne']
    ring
  rw [hcongr, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  ring

private lemma integrableOn_Ioi_sq_div_one_add_sq_sq :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 2) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 2)
      (volume.restrict (Ioi 0)) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
  refine integrable_inv_one_add_sq.integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have h1 : 0 < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc t ^ 2 / (1 + t ^ 2) ^ 2 ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 := by gcongr; linarith
    _ = (1 + t ^ 2)⁻¹ := by field_simp [h1.ne']

private lemma integral_Ioi_sq_div_one_add_sq_sq :
    ∫ t in Ioi (0 : ℝ), t ^ 2 / (1 + t ^ 2) ^ 2 = Real.pi / 4 := by
  let F : ℝ → ℝ := fun t ↦ (Real.arctan t - t / (1 + t ^ 2)) / 2
  have hF_deriv (t : ℝ) : HasDerivAt F (t ^ 2 / (1 + t ^ 2) ^ 2) t := by
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hd := (((Real.hasDerivAt_arctan t).sub
      ((hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).const_add 1) hden)).div_const 2)
    refine hd.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hden]
    ring
  have htail_lim : Tendsto (fun t : ℝ ↦ t / (1 + t ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg ht.le (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 : 0 < 1 + t ^ 2 := by positivity
      rw [inv_eq_one_div, div_le_div_iff₀ h1 ht]
      nlinarith
  have hF_lim : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    have hsub := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub htail_lim
    have hdiv : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    simpa [F, hdiv] using hsub.div_const 2
  have hev := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hF_deriv t) integrableOn_Ioi_sq_div_one_add_sq_sq hF_lim
  simpa [F] using hev

private lemma integrableOn_Ioi_inv_mul_sq_add_sq_sq {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ 1 / (p ^ 2 * t ^ 2 + q ^ 2) ^ 2) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ 1 / (p ^ 2 * t ^ 2 + q ^ 2) ^ 2)
      (volume.restrict (Ioi 0)) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
  refine ((integrableOn_Ioi_inv_mul_sq_add_sq hp hq).const_mul (q⁻¹ ^ 2)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have h1 : 0 < p ^ 2 * t ^ 2 + q ^ 2 := by positivity
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc 1 / (p ^ 2 * t ^ 2 + q ^ 2) ^ 2
      ≤ 1 / (q ^ 2 * (p ^ 2 * t ^ 2 + q ^ 2)) := by
          gcongr
          nlinarith [sq_nonneg (p * t)]
    _ = q⁻¹ ^ 2 * (1 / (p ^ 2 * t ^ 2 + q ^ 2)) := by field_simp [hq, h1.ne']

private lemma integral_Ioi_inv_mul_sq_add_sq_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), 1 / (p ^ 2 * t ^ 2 + q ^ 2) ^ 2 = Real.pi / (4 * p * q ^ 3) := by
  let ψ : ℝ → ℝ := fun u ↦ (q / p) * u
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, ψ]
    refine ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos (div_pos hq hp) hu, fun ht ↦
      ⟨(p / q) * t, mul_pos (div_pos hp hq) ht, ?_⟩⟩
    field_simp [hp.ne', hq.ne']
  have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) :=
    (mul_right_injective₀ (div_pos hq hp).ne').injOn
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul (q / p)).hasDerivWithinAt) hψ_inj
    (fun t : ℝ ↦ 1 / (p ^ 2 * t ^ 2 + q ^ 2) ^ 2)
  rw [hψ_img] at hsub
  rw [hsub]
  have hcongr : (∫ u in Ioi (0 : ℝ), |q / p * 1| • (1 / (p ^ 2 * (ψ u) ^ 2 + q ^ 2) ^ 2)) =
      (1 / (p * q ^ 3)) * ∫ u in Ioi (0 : ℝ), ((1 + u ^ 2)⁻¹ - u ^ 2 / (1 + u ^ 2) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [smul_eq_mul, mul_one, abs_of_pos (div_pos hq hp), ψ]
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hp.ne', hq.ne', h1]
    ring
  rw [hcongr, integral_sub integrable_inv_one_add_sq.integrableOn
      integrableOn_Ioi_sq_div_one_add_sq_sq,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, integral_Ioi_sq_div_one_add_sq_sq]
  ring

private lemma steadyAmplitude_eq_Ioi_integral (l L : ℝ) :
    steadyAmplitude l L =
      4 / Real.pi *
        ∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) *
            ((L ^ 2 - 1) * t ^ 2 + L ^ 2)) := by
  rw [steadyAmplitude_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  let φ : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
  have hφ_pos (t : ℝ) (ht : 0 < t) : 0 < φ t :=
    div_pos ht (Real.sqrt_pos.mpr (by positivity))
  have hφ_lt_one (t : ℝ) (ht : 0 < t) : φ t < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨hφ_pos t ht, hφ_lt_one t ht⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    have hx1' : 0 < 1 - x ^ 2 := by nlinarith
    have hs1 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx1'
    refine ⟨x / Real.sqrt (1 - x ^ 2), div_pos hx0 hs1, ?_⟩
    have h1t : 1 + (x / Real.sqrt (1 - x ^ 2)) ^ 2 = (1 - x ^ 2)⁻¹ := by
      rw [div_pow, Real.sq_sqrt hx1'.le]
      field_simp [hx1'.ne']
      ring
    rw [h1t, Real.sqrt_inv]
    field_simp [hs1.ne']
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro s hs t ht hst
    dsimp [φ] at hst
    have hs_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have ht_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (s / Real.sqrt (1 + s ^ 2)) ^ 2 = (t / Real.sqrt (1 + t ^ 2)) ^ 2 :=
      congrArg (fun u : ℝ ↦ u ^ 2) hst
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hmul : s ^ 2 * (1 + t ^ 2) = (1 + s ^ 2) * t ^ 2 := by
      field_simp [hs_pos.ne', ht_pos.ne'] at hsq
      exact hsq
    nlinarith [mem_Ioi.mp hs, mem_Ioi.mp ht]
  have hφ_deriv (t : ℝ) : HasDerivAt φ (((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹) t := by
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1t
    have hu : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    have hd := (hasDerivAt_id' t).div (hu.sqrt h1t.ne') hs.ne'
    refine hd.congr_deriv ?_
    field_simp [h1t.ne', hs.ne']
    rw [Real.sq_sqrt h1t.le]
    ring
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) hφ_inj
    (fun x : ℝ ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)))
  rw [hφ_img] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1t
  have h1x : 1 - (φ t) ^ 2 = (1 + t ^ 2)⁻¹ := by
    dsimp [φ]
    rw [div_pow, Real.sq_sqrt h1t.le]
    field_simp [h1t.ne']
    ring
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr (mul_pos h1t hs))]
  rw [h1x, Real.sqrt_inv]
  dsimp [φ]
  rw [div_pow, Real.sq_sqrt h1t.le]
  field_simp [h1t.ne', hs.ne']
  rw [Real.sq_sqrt h1t.le]
  ring

private lemma steadyAmplitude_eq_zero_left {L : ℝ} (hL : 1 ≤ L) :
    4 / Real.pi *
        ∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((1 : ℝ) ^ 2 * t ^ 2 + (0 : ℝ) ^ 2) *
            (Real.sqrt (L ^ 2 - 1) ^ 2 * t ^ 2 + L ^ 2)) =
      2 / (L ^ 2 + L * Real.sqrt (L ^ 2 - 1) - 2 * (0 : ℝ) ^ 2) := by
  set c : ℝ := Real.sqrt (L ^ 2 - 1)
  have hc2 : c ^ 2 = L ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rcases hL.eq_or_lt with rfl | hL_gt
  · have hc_zero : c = 0 := by dsimp [c]; norm_num
    have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((1 : ℝ) ^ 2 * t ^ 2 + (0 : ℝ) ^ 2) * (c ^ 2 * t ^ 2 + (1 : ℝ) ^ 2))) =
        ∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ht.ne'
      rw [hc_zero]
      field_simp [ht0]; ring
    rw [hcongr, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, hc_zero]
    field_simp [Real.pi_ne_zero]
    ring
  · have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    have hint2 : IntegrableOn (fun t : ℝ ↦ c ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) (Ioi 0) :=
      (integrableOn_Ioi_inv_mul_sq_add_sq hc_pos.ne' hL_pos.ne').const_mul (c ^ 2)
    have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((1 : ℝ) ^ 2 * t ^ 2 + (0 : ℝ) ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2))) =
        ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2)⁻¹ - c ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ht.ne'
      have h1 : 1 + t ^ 2 ≠ 0 := by positivity
      have h2 : c ^ 2 * t ^ 2 + L ^ 2 ≠ 0 := by positivity
      field_simp [ht0, h1, h2]
      rw [hc2]; ring
    rw [hcongr, integral_sub hint1 hint2, integral_const_mul, integral_Ioi_inv_one_add_sq,
      Real.arctan_zero, sub_zero, integral_Ioi_inv_mul_sq_add_sq hc_pos hL_pos]
    have hlhs : 4 / Real.pi * (Real.pi / 2 - c ^ 2 * (Real.pi / (2 * c * L))) =
        2 * (L - c) / L := by
      field_simp [Real.pi_ne_zero, hc_pos.ne', hL_pos.ne']
      ring
    rw [hlhs]
    have hden0 : L ^ 2 + L * c - 2 * (0 : ℝ) ^ 2 ≠ 0 := by nlinarith
    rw [div_eq_div_iff hL_pos.ne' hden0]
    calc 2 * (L - c) * (L ^ 2 + L * c - 2 * (0 : ℝ) ^ 2)
        = 2 * L * (L ^ 2 - c ^ 2) := by ring
      _ = 2 * L * (L ^ 2 - (L ^ 2 - 1)) := by rw [hc2]
      _ = 2 * L := by ring

private lemma steadyAmplitude_eq_critical_left {L : ℝ} (hL : 1 < L) :
    4 / Real.pi *
        ∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((0 : ℝ) ^ 2 * t ^ 2 + (1 : ℝ) ^ 2) *
            (Real.sqrt (L ^ 2 - 1) ^ 2 * t ^ 2 + L ^ 2)) =
      2 / (L ^ 2 + L * Real.sqrt (L ^ 2 - 1) - 2 * (1 / 2 : ℝ)) := by
  set c : ℝ := Real.sqrt (L ^ 2 - 1)
  have hc2 : c ^ 2 = L ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hL_pos : 0 < L := lt_trans zero_lt_one hL
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hint1 : IntegrableOn (fun t : ℝ ↦ L ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) (Ioi 0) :=
    (integrableOn_Ioi_inv_mul_sq_add_sq hc_pos.ne' hL_pos.ne').const_mul (L ^ 2)
  have hint2 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn
  have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
        ((1 + t ^ 2) * ((0 : ℝ) ^ 2 * t ^ 2 + (1 : ℝ) ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2))) =
      ∫ t in Ioi (0 : ℝ), (L ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2)) - (1 + t ^ 2)⁻¹) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h1 : 1 + t ^ 2 ≠ 0 := by positivity
    have h2 : c ^ 2 * t ^ 2 + L ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    rw [hc2]; ring
  rw [hcongr, integral_sub hint1 hint2, integral_const_mul,
    integral_Ioi_inv_mul_sq_add_sq hc_pos hL_pos, integral_Ioi_inv_one_add_sq,
    Real.arctan_zero, sub_zero]
  have hlhs : 4 / Real.pi * (L ^ 2 * (Real.pi / (2 * c * L)) - Real.pi / 2) =
      2 * (L - c) / c := by
    field_simp [Real.pi_ne_zero, hc_pos.ne', hL_pos.ne']
    ring
  rw [hlhs]
  have hLc : L ^ 2 + L * c - 2 * (1 / 2 : ℝ) ≠ 0 := by nlinarith
  rw [div_eq_div_iff hc_pos.ne' hLc]
  calc 2 * (L - c) * (L ^ 2 + L * c - 2 * (1 / 2 : ℝ))
      = 2 * (L - c) * (L ^ 2 + L * c - 1) := by ring
    _ = 2 * (L - c) * (c ^ 2 + L * c) := by rw [hc2]; ring
    _ = 2 * c * (L ^ 2 - c ^ 2) := by ring
    _ = 2 * c * (L ^ 2 - (L ^ 2 - 1)) := by rw [hc2]
    _ = 2 * c := by ring

private lemma steadyAmplitude_eq_half_left {L : ℝ} (hL : 1 ≤ L) :
    4 / Real.pi *
        ∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((1 / 2 : ℝ) ^ 2 * t ^ 2 + (1 / 2 : ℝ) ^ 2) *
            (Real.sqrt (L ^ 2 - 1) ^ 2 * t ^ 2 + L ^ 2)) =
      2 / (L ^ 2 + L * Real.sqrt (L ^ 2 - 1) - 2 * (1 / 2 : ℝ) ^ 2) := by
  set c : ℝ := Real.sqrt (L ^ 2 - 1)
  have hc2 : c ^ 2 = L ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rcases hL.eq_or_lt with rfl | hL_gt
  · have hc_zero : c = 0 := by dsimp [c]; norm_num
    have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((1 / 2 : ℝ) ^ 2 * t ^ 2 + (1 / 2 : ℝ) ^ 2) *
            (c ^ 2 * t ^ 2 + (1 : ℝ) ^ 2))) =
        ∫ t in Ioi (0 : ℝ), 4 * (t ^ 2 / (1 + t ^ 2) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have h1 : 1 + t ^ 2 ≠ 0 := by positivity
      rw [hc_zero]
      field_simp [h1]
      ring
    rw [hcongr, integral_const_mul, integral_Ioi_sq_div_one_add_sq_sq, hc_zero]
    field_simp [Real.pi_ne_zero]
    norm_num
  · have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    have hint1 : IntegrableOn (fun t : ℝ ↦ (L ^ 2 - 1) * (1 + t ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn.const_mul (L ^ 2 - 1)
    have hint2 : IntegrableOn (fun t : ℝ ↦
        L ^ 2 * c ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) (Ioi 0) :=
      (integrableOn_Ioi_inv_mul_sq_add_sq hc_pos.ne' hL_pos.ne').const_mul (L ^ 2 * c ^ 2)
    have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * ((1 / 2 : ℝ) ^ 2 * t ^ 2 + (1 / 2 : ℝ) ^ 2) *
            (c ^ 2 * t ^ 2 + L ^ 2))) =
        ∫ t in Ioi (0 : ℝ),
          4 * (((L ^ 2 - 1) * (1 + t ^ 2)⁻¹ -
            L ^ 2 * c ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) +
            t ^ 2 / (1 + t ^ 2) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have h1 : 1 + t ^ 2 ≠ 0 := by positivity
      have h2 : c ^ 2 * t ^ 2 + L ^ 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      rw [hc2]; ring
    have hsub123 : (∫ t in Ioi (0 : ℝ),
          (((L ^ 2 - 1) * (1 + t ^ 2)⁻¹ -
            L ^ 2 * c ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) +
            t ^ 2 / (1 + t ^ 2) ^ 2)) =
        ((∫ t in Ioi (0 : ℝ), (L ^ 2 - 1) * (1 + t ^ 2)⁻¹) -
          ∫ t in Ioi (0 : ℝ), L ^ 2 * c ^ 2 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) +
          ∫ t in Ioi (0 : ℝ), t ^ 2 / (1 + t ^ 2) ^ 2 :=
      (integral_add (hint1.sub hint2) integrableOn_Ioi_sq_div_one_add_sq_sq).trans
        (by congr 1; exact integral_sub hint1 hint2)
    rw [hcongr, integral_const_mul, hsub123, integral_const_mul, integral_const_mul,
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero,
      integral_Ioi_inv_mul_sq_add_sq hc_pos hL_pos, integral_Ioi_sq_div_one_add_sq_sq]
    have hlhs : 4 / Real.pi *
        (4 * (((L ^ 2 - 1) * (Real.pi / 2) -
          L ^ 2 * c ^ 2 * (Real.pi / (2 * c * L))) + Real.pi / 4)) =
        4 * (2 * L ^ 2 - 2 * L * c - 1) := by
      field_simp [Real.pi_ne_zero, hc_pos.ne', hL_pos.ne']
      ring
    rw [hlhs]
    have hLc : L ^ 2 + L * c - 2 * (1 / 2 : ℝ) ^ 2 ≠ 0 := by nlinarith
    rw [eq_div_iff hLc]
    calc 4 * (2 * L ^ 2 - 2 * L * c - 1) * (L ^ 2 + L * c - 2 * (1 / 2 : ℝ) ^ 2)
        = 8 * L ^ 4 - 8 * L ^ 2 * c ^ 2 - 8 * L ^ 2 + 2 := by ring
      _ = 8 * L ^ 4 - 8 * L ^ 2 * (L ^ 2 - 1) - 8 * L ^ 2 + 2 := by rw [hc2]
      _ = 2 := by ring

private lemma steadyAmplitude_eq_generic_left {a b L : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hab_eq : a + b = 1) (hab_ne : a - b ≠ 0) (hL : 1 ≤ L) :
    4 / Real.pi *
        ∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) *
            (Real.sqrt (L ^ 2 - 1) ^ 2 * t ^ 2 + L ^ 2)) =
      2 / (L ^ 2 + L * Real.sqrt (L ^ 2 - 1) - b) := by
  set c : ℝ := Real.sqrt (L ^ 2 - 1)
  have hc2 : c ^ 2 = L ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hb_eq : b = 1 - a := by linarith
  rcases hL.eq_or_lt with rfl | hL_gt
  · have hc_zero : c = 0 := by dsimp [c]; norm_num
    have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    have hint2 : IntegrableOn (fun t : ℝ ↦ b ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) (Ioi 0) :=
      (integrableOn_Ioi_inv_mul_sq_add_sq ha_pos.ne' hb_pos.ne').const_mul (b ^ 2)
    have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
          ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + (1 : ℝ) ^ 2))) =
        ∫ t in Ioi (0 : ℝ), (1 / (a - b)) *
          ((1 + t ^ 2)⁻¹ - b ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have h1 : 1 + t ^ 2 ≠ 0 := by positivity
      have h2 : a ^ 2 * t ^ 2 + b ^ 2 ≠ 0 := by positivity
      rw [hc_zero]
      field_simp [hab_ne, h1, h2]
      rw [hb_eq]; ring
    rw [hcongr, integral_const_mul, integral_sub hint1 hint2, integral_const_mul,
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero,
      integral_Ioi_inv_mul_sq_add_sq ha_pos hb_pos, hc_zero]
    have hden1 : (1 : ℝ) ^ 2 + 1 * 0 - b = a := by linarith
    rw [hden1]
    field_simp [Real.pi_ne_zero, hab_ne, ha_pos.ne', hb_pos.ne']
    ring
  · have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    have hden_pos' : 0 < L ^ 2 + L * c - b := by nlinarith
    by_cases hΔ0 : a ^ 2 + c ^ 2 * (a - b) = 0
    · have hLacb : L * a = c * b := by
        have hsq : (L * a) ^ 2 = (c * b) ^ 2 := by
          have h0 : a ^ 2 + c ^ 2 * (a - b) = L ^ 2 * a ^ 2 - c ^ 2 * b ^ 2 := by
            rw [hc2, hb_eq]; ring
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · exact h1
        · exfalso; nlinarith [mul_pos hL_pos ha_pos, mul_pos hc_pos hb_pos]
      have hsq : c ^ 2 * b ^ 2 = L ^ 2 * a ^ 2 := by
        calc c ^ 2 * b ^ 2 = (c * b) ^ 2 := by ring
          _ = (L * a) ^ 2 := by rw [hLacb]
          _ = L ^ 2 * a ^ 2 := by ring
      have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
        integrable_inv_one_add_sq.integrableOn
      have hint2 : IntegrableOn (fun t : ℝ ↦ a ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) (Ioi 0) :=
        (integrableOn_Ioi_inv_mul_sq_add_sq ha_pos.ne' hb_pos.ne').const_mul (a ^ 2)
      have hint3 : IntegrableOn (fun t : ℝ ↦
          b ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2)) (Ioi 0) :=
        (integrableOn_Ioi_inv_mul_sq_add_sq_sq ha_pos.ne' hb_pos.ne').const_mul (b ^ 2)
      have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
            ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2))) =
          ∫ t in Ioi (0 : ℝ),
            (b ^ 2 / (L ^ 2 * (a - b))) *
              ((1 / (b - a)) * ((1 + t ^ 2)⁻¹ - a ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) -
                b ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have h1 : 1 + t ^ 2 ≠ 0 := by positivity
        have h2 : a ^ 2 * t ^ 2 + b ^ 2 ≠ 0 := by positivity
        have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hab_ne))
        have hcL : c ^ 2 * t ^ 2 + L ^ 2 = L ^ 2 * (a ^ 2 * t ^ 2 + b ^ 2) / b ^ 2 := by
          field_simp [hb_pos.ne']
          linear_combination t ^ 2 * hsq
        rw [hcL]
        field_simp [hab_ne, hba_ne, hL_pos.ne', hb_pos.ne', h1, h2]
        rw [hb_eq]; ring
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hab_ne))
      have hsub123 : (∫ t in Ioi (0 : ℝ),
            ((1 / (b - a)) * ((1 + t ^ 2)⁻¹ - a ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) -
              b ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2))) =
          (1 / (b - a)) * ((∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹) -
            ∫ t in Ioi (0 : ℝ), a ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) -
            ∫ t in Ioi (0 : ℝ), b ^ 2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2) :=
        (integral_sub ((hint1.sub hint2).const_mul _) hint3).trans
          (by rw [integral_const_mul]; congr 1; congr 1; exact integral_sub hint1 hint2)
      rw [hcongr, integral_const_mul, hsub123, integral_const_mul, integral_const_mul,
        integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero,
        integral_Ioi_inv_mul_sq_add_sq ha_pos hb_pos,
        integral_Ioi_inv_mul_sq_add_sq_sq ha_pos hb_pos]
      have hlhs : 4 / Real.pi *
          (b ^ 2 / (L ^ 2 * (a - b)) *
            (1 / (b - a) * (Real.pi / 2 - a ^ 2 * (Real.pi / (2 * a * b))) -
              b ^ 2 * (Real.pi / (4 * a * b ^ 3)))) =
          b / (L ^ 2 * a) := by
        field_simp [Real.pi_ne_zero, hab_ne, hba_ne, ha_pos.ne', hb_pos.ne', hL_pos.ne']
        rw [hb_eq]; ring
      have hc_eq : c = L * a / b := by
        rw [eq_div_iff hb_pos.ne', hLacb]
      have hL2_rel : L ^ 2 - b ^ 2 = 2 * L ^ 2 * a := by
        have h1 : L ^ 2 * a ^ 2 = (L ^ 2 - 1) * b ^ 2 := by rw [← hc2, hsq]
        have h2 : L ^ 2 * (b - a) = b ^ 2 := by
          calc L ^ 2 * (b - a) = L ^ 2 * (b ^ 2 - a ^ 2) := by rw [hb_eq]; ring
            _ = b ^ 2 := by linarith
        calc L ^ 2 - b ^ 2 = L ^ 2 - L ^ 2 * (b - a) := by rw [h2]
          _ = 2 * L ^ 2 * a := by rw [hb_eq]; ring
      rw [hlhs, hc_eq]
      have hden_b : L ^ 2 + L * (L * a / b) - b ≠ 0 := by
        have hpos : 0 < L ^ 2 + L * (L * a / b) - b := by
          rw [← hc_eq]; exact hden_pos'
        exact hpos.ne'
      have hba1 : b + a = 1 := by rw [hb_eq]; ring
      rw [div_eq_div_iff (mul_ne_zero (sq_pos_of_pos hL_pos).ne' ha_pos.ne') hden_b]
      calc b * (L ^ 2 + L * (L * a / b) - b)
          = L ^ 2 * (b + a) - b ^ 2 := by field_simp [hb_pos.ne']
        _ = L ^ 2 - b ^ 2 := by rw [hba1, mul_one]
        _ = 2 * L ^ 2 * a := hL2_rel
        _ = 2 * (L ^ 2 * a) := by ring
    · generalize hΔ_def : a ^ 2 + c ^ 2 * (a - b) = Δ at hΔ0 ⊢
      let A₁ : ℝ := 1 / (a - b)
      let B₁ : ℝ := -a ^ 2 * b ^ 2 / ((a - b) * Δ)
      let C₁ : ℝ := -L ^ 2 * c ^ 2 / Δ
      have hint1 : IntegrableOn (fun t : ℝ ↦ A₁ * (1 + t ^ 2)⁻¹) (Ioi 0) :=
        integrable_inv_one_add_sq.integrableOn.const_mul A₁
      have hint2 : IntegrableOn (fun t : ℝ ↦ B₁ * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) (Ioi 0) :=
        (integrableOn_Ioi_inv_mul_sq_add_sq ha_pos.ne' hb_pos.ne').const_mul B₁
      have hint3 : IntegrableOn (fun t : ℝ ↦ C₁ * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) (Ioi 0) :=
        (integrableOn_Ioi_inv_mul_sq_add_sq hc_pos.ne' hL_pos.ne').const_mul C₁
      have hcongr : (∫ t in Ioi (0 : ℝ), t ^ 2 /
            ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2))) =
          ∫ t in Ioi (0 : ℝ),
            (A₁ * (1 + t ^ 2)⁻¹ + B₁ * (1 / (a ^ 2 * t ^ 2 + b ^ 2)) +
              C₁ * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have h1 : 1 + t ^ 2 ≠ 0 := by positivity
        have h2 : a ^ 2 * t ^ 2 + b ^ 2 ≠ 0 := by positivity
        have h3 : c ^ 2 * t ^ 2 + L ^ 2 ≠ 0 := by positivity
        dsimp [A₁, B₁, C₁]
        field_simp [hab_ne, hΔ0, h1, h2, h3]
        simp only [← hΔ_def, hc2, hb_eq]
        ring
      have hadd123 : (∫ t in Ioi (0 : ℝ),
            (A₁ * (1 + t ^ 2)⁻¹ + B₁ * (1 / (a ^ 2 * t ^ 2 + b ^ 2)) +
              C₁ * (1 / (c ^ 2 * t ^ 2 + L ^ 2)))) =
          ((∫ t in Ioi (0 : ℝ), A₁ * (1 + t ^ 2)⁻¹) +
            ∫ t in Ioi (0 : ℝ), B₁ * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) +
            ∫ t in Ioi (0 : ℝ), C₁ * (1 / (c ^ 2 * t ^ 2 + L ^ 2)) :=
        (integral_add (hint1.add hint2) hint3).trans
          (by congr 1; exact integral_add hint1 hint2)
      rw [hcongr, hadd123, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero,
        integral_Ioi_inv_mul_sq_add_sq ha_pos hb_pos,
        integral_Ioi_inv_mul_sq_add_sq hc_pos hL_pos]
      rw [eq_div_iff hden_pos'.ne']
      dsimp [A₁, B₁, C₁]
      field_simp [Real.pi_ne_zero, hab_ne, hΔ0, ha_pos.ne', hb_pos.ne',
        hc_pos.ne', hL_pos.ne']
      rw [← hΔ_def, hc2, hb_eq]
      ring_nf
      rw [hc2]
      ring

/-- Closed-form evaluation of the steady-state amplitude (Eq. (27)):
$A(\lambda, \Lambda) = \frac{2}{\Lambda^2 + \Lambda\sqrt{\Lambda^2 - 1} - 2\lambda^2}$
for $(\lambda \le \lambda_c, \Lambda \ge 1) \setminus \{(\lambda_c, 1)\}$. -/
theorem steadyAmplitude_eq_of_le_critical {l L : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ criticalDimlessFreq) (hL : 1 ≤ L)
    (hne : ¬ (l = criticalDimlessFreq ∧ L = 1)) :
    steadyAmplitude l L = 2 / (L ^ 2 + L * Real.sqrt (L ^ 2 - 1) - 2 * l ^ 2) := by
  rw [steadyAmplitude_eq_Ioi_integral]
  set a : ℝ := 1 - 2 * l ^ 2
  set b : ℝ := 2 * l ^ 2
  have hl2_le : l ^ 2 ≤ 1 / 2 := l_sq_le_half_of_le_critical hl0 hl
  have ha2 : a ^ 2 = (2 * l ^ 2 - 1) ^ 2 := by dsimp [a]; ring
  have hb2 : b ^ 2 = 4 * l ^ 4 := by dsimp [b]; ring
  have hrew : (∫ t in Ioi (0 : ℝ), t ^ 2 /
        ((1 + t ^ 2) * ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) *
          ((L ^ 2 - 1) * t ^ 2 + L ^ 2))) =
      ∫ t in Ioi (0 : ℝ), t ^ 2 /
        ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) *
          (Real.sqrt (L ^ 2 - 1) ^ 2 * t ^ 2 + L ^ 2)) := by
    rw [← ha2, ← hb2, Real.sq_sqrt (by nlinarith)]
  rw [hrew]
  rcases hl0.eq_or_lt with rfl | hl_pos
  · have ha1 : a = 1 := by dsimp [a]; ring
    have hb0 : b = 0 := by dsimp [b]; ring
    rw [ha1, hb0]
    convert steadyAmplitude_eq_zero_left hL using 2
    ring
  · have hb_pos : 0 < b := by dsimp [b]; positivity
    rcases eq_or_ne l criticalDimlessFreq with rfl | hl_ne_crit
    · have hL_gt : 1 < L := lt_of_le_of_ne hL fun h ↦ hne ⟨rfl, h.symm⟩
      have ha0 : a = 0 := by dsimp [a]; rw [criticalDimlessFreq_sq]; ring
      have hb1 : b = 1 := by dsimp [b]; rw [criticalDimlessFreq_sq]; ring
      rw [ha0, hb1]
      convert steadyAmplitude_eq_critical_left hL_gt using 2
      norm_num
    · have hl_lt : l < criticalDimlessFreq := lt_of_le_of_ne hl hl_ne_crit
      have hl2_lt : l ^ 2 < 1 / 2 := l_sq_lt_half_of_lt_critical hl_pos.le hl_lt
      have ha_pos : 0 < a := by dsimp [a]; linarith
      by_cases hl_half : l = 1 / 2
      · subst hl_half
        have ha_eq : a = 1 / 2 := by dsimp [a]; norm_num
        have hb_eq : b = 1 / 2 := by dsimp [b]; norm_num
        rw [ha_eq, hb_eq]
        convert steadyAmplitude_eq_half_left hL using 2
        norm_num
      · have hab_ne : a - b ≠ 0 := by
          dsimp [a, b]
          intro h
          have : l ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h1 | h2
          · exact hl_half h1
          · linarith
        exact steadyAmplitude_eq_generic_left ha_pos hb_pos (by dsimp [a, b]; ring) hab_ne hL

/-- Positivity of the steady-state amplitude $A(\lambda, \Lambda) > 0$ on
$(\lambda \le \lambda_c, \Lambda \ge 1) \setminus \{(\lambda_c, 1)\}$ (`paper.tex:549-552`). -/
theorem steadyAmplitude_pos_of_le_critical {l L : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ criticalDimlessFreq) (hL : 1 ≤ L)
    (hne : ¬ (l = criticalDimlessFreq ∧ L = 1)) :
    0 < steadyAmplitude l L := by
  rw [steadyAmplitude_eq_of_le_critical hl0 hl hL hne]
  refine div_pos two_pos ?_
  have hc0 : 0 ≤ Real.sqrt (L ^ 2 - 1) := Real.sqrt_nonneg _
  rcases hL.eq_or_lt with rfl | hL_gt
  · have hl_lt : l < criticalDimlessFreq := lt_of_le_of_ne hl fun h ↦ hne ⟨h, rfl⟩
    have hl2 : l ^ 2 < 1 / 2 := l_sq_lt_half_of_lt_critical hl0 hl_lt
    nlinarith
  · have hl2 : l ^ 2 ≤ 1 / 2 := l_sq_le_half_of_le_critical hl0 hl
    nlinarith

/-- At $(\lambda = 1/2, \Lambda = 1)$, the steady-state amplitude equals $A(1/2, 1) = 4$
(`paper.tex:540-544`). -/
theorem steadyAmplitude_half_one : steadyAmplitude (1 / 2) 1 = 4 := by
  have hl_le : (1 / 2 : ℝ) ≤ criticalDimlessFreq := by
    rw [criticalDimlessFreq_def, div_le_div_iff₀ two_pos (Real.sqrt_pos.mpr two_pos), one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hne : ¬ ((1 / 2 : ℝ) = criticalDimlessFreq ∧ (1 : ℝ) = 1) := by
    rintro ⟨h, _⟩
    have hsq := congrArg (fun u : ℝ ↦ u ^ 2) h
    rw [criticalDimlessFreq_sq] at hsq
    norm_num at hsq
  rw [steadyAmplitude_eq_of_le_critical (by norm_num) hl_le le_rfl hne]
  norm_num

end Papers.arxiv_2304_07371

end
end
