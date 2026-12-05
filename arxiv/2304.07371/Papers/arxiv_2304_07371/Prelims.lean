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

public import Papers.arxiv_2304_07371.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Preliminary Algebraic and Structural Lemmas for the Nonergodic Brownian Oscillator

Elementary parameter inequalities, spectral-density piecewise characterizations, Laplace-transform
algebra (Eq. (9)), and Green's function / displacement decompositions from Alex V. Plyukhin,
*"Nonergodic Brownian oscillator: High-frequency response"*, `arXiv:2304.07371v1`
(Phys. Rev. E 107, 044107, 2023).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2304_07371

/-! ### Characteristic frequency inequalities -/

/-- Positivity of $\omega_c = \omega_0 / \sqrt{2}$ when $\omega_0 > 0$. -/
theorem criticalFreq_pos {ω₀ : ℝ} (hω₀ : 0 < ω₀) : 0 < criticalFreq ω₀ := by
  rw [criticalFreq_def]
  exact div_pos hω₀ (Real.sqrt_pos.mpr two_pos)

/-- Nonvanishing of $\omega_c$ when $\omega_0 > 0$. -/
theorem criticalFreq_ne_zero {ω₀ : ℝ} (hω₀ : 0 < ω₀) : criticalFreq ω₀ ≠ 0 :=
  (criticalFreq_pos hω₀).ne'

/-- Positivity of $\lambda_c = 1 / \sqrt{2}$. -/
theorem criticalDimlessFreq_pos : 0 < criticalDimlessFreq := by
  rw [criticalDimlessFreq_def]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr two_pos)

/-- Equivalence $\lambda \le \lambda_c \iff \omega \le \omega_c$ for $\omega_0 > 0$. -/
theorem dimlessOscFreq_le_critical_iff {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) :
    dimlessOscFreq ω₀ ω ≤ criticalDimlessFreq ↔ ω ≤ criticalFreq ω₀ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [dimlessOscFreq_def, criticalDimlessFreq_def, criticalFreq_def,
    div_le_div_iff₀ hω₀ hs2, le_div_iff₀ hs2]
  ring_nf

/-- Equivalence $\lambda_c < \lambda \iff \omega_c < \omega$ for $\omega_0 > 0$. -/
theorem dimlessOscFreq_gt_critical_iff {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) :
    criticalDimlessFreq < dimlessOscFreq ω₀ ω ↔ criticalFreq ω₀ < ω := by
  rw [← not_le, ← not_le, dimlessOscFreq_le_critical_iff hω₀]

/-- Equivalence $\lambda < \lambda_c \iff \omega < \omega_c$ for $\omega_0 > 0$. -/
theorem dimlessOscFreq_lt_critical_iff {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) :
    dimlessOscFreq ω₀ ω < criticalDimlessFreq ↔ ω < criticalFreq ω₀ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [dimlessOscFreq_def, criticalDimlessFreq_def, criticalFreq_def,
    div_lt_div_iff₀ hω₀ hs2, lt_div_iff₀ hs2]
  ring_nf

/-- Equivalence $\lambda = \lambda_c \iff \omega = \omega_c$ for $\omega_0 > 0$. -/
theorem dimlessOscFreq_eq_critical_iff {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) :
    dimlessOscFreq ω₀ ω = criticalDimlessFreq ↔ ω = criticalFreq ω₀ := by
  rw [le_antisymm_iff, le_antisymm_iff, dimlessOscFreq_le_critical_iff hω₀,
    ← not_lt, ← not_lt, dimlessOscFreq_lt_critical_iff hω₀]
  grind

/-- Bound $1 / 2 < \lambda^2$ in nonergodic configurations $\omega_c < \omega$ for
$\omega_0 > 0$. -/
theorem half_lt_dimlessOscFreq_sq {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) :
    1 / 2 < (ω / ω₀) ^ 2 := by
  rw [criticalFreq_def, div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)] at hω
  have hsq : ω₀ ^ 2 < (ω * Real.sqrt 2) ^ 2 := by nlinarith
  have hsq2 : (ω * Real.sqrt 2) ^ 2 = 2 * ω ^ 2 := by
    calc (ω * Real.sqrt 2) ^ 2 = ω ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 2 * ω ^ 2 := by rw [Real.sq_sqrt two_pos.le]; ring
  rw [hsq2] at hsq
  rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hω₀)]
  linarith

/-- Bound $\lambda^2 \le 1 / 2$ in ergodic configurations $0 \le \omega \le \omega_c$ for
$\omega_0 > 0$. -/
theorem dimlessOscFreq_sq_le_half {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω_nonneg : 0 ≤ ω)
    (hω : ω ≤ criticalFreq ω₀) : (ω / ω₀) ^ 2 ≤ 1 / 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hle : ω * Real.sqrt 2 ≤ ω₀ := by
    rwa [criticalFreq_def, le_div_iff₀ hs2] at hω
  have hsq : (ω * Real.sqrt 2) ^ 2 ≤ ω₀ ^ 2 := by nlinarith [mul_nonneg hω_nonneg hs2.le]
  have hsq2 : (ω * Real.sqrt 2) ^ 2 = 2 * ω ^ 2 := by
    calc (ω * Real.sqrt 2) ^ 2 = ω ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 2 * ω ^ 2 := by rw [Real.sq_sqrt two_pos.le]; ring
  rw [hsq2] at hsq
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hω₀)]
  linarith

/-! ### Spectral density and Laplace-domain identities -/

/-- Spectral density inside the bath band $\nu \le \omega_0$. -/
theorem spectralDensity_eq_of_le {ω₀ ν : ℝ} (hν : ν ≤ ω₀) :
    spectralDensity ω₀ ν = 1 / 2 * Real.sqrt (ω₀ ^ 2 - ν ^ 2) := by
  rw [spectralDensity_def, ite_eq_left hν]

/-- Vanishing of the spectral density above the cutoff frequency $\nu > \omega_0$. -/
theorem spectralDensity_eq_zero_of_gt {ω₀ ν : ℝ} (hν : ω₀ < ν) :
    spectralDensity ω₀ ν = 0 := by
  rw [spectralDensity_def, ite_eq_right (not_le.mpr hν)]

/-- Simplified Laplace transform of the Green's function (Eq. (9)):
$\tilde G(s) = \frac{2}{s^2 + s\sqrt{s^2 + \omega_0^2} + 2\omega^2}$. -/
theorem greenLaplace_eq (ω₀ ω s : ℝ) :
    greenLaplace ω₀ ω s = 2 / (s ^ 2 + s * Real.sqrt (s ^ 2 + ω₀ ^ 2) + 2 * ω ^ 2) := by
  rw [greenLaplace_def, kernelLaplace_def]
  have hden :
      (s ^ 2 + s * (1 / 2 * (Real.sqrt (s ^ 2 + ω₀ ^ 2) - s)) + ω ^ 2) * 2 =
        s ^ 2 + s * Real.sqrt (s ^ 2 + ω₀ ^ 2) + 2 * ω ^ 2 := by
    ring
  rw [← hden, div_mul_eq_div_div_swap]
  norm_num

/-! ### Green's function regime identities and localized mode bounds -/

/-- In ergodic configurations $\omega \le \omega_c$, $G(t) = G_e(t)$. -/
theorem greenFn_eq_ergodicGreen {ω₀ ω : ℝ} (hω : ω ≤ criticalFreq ω₀) (t : ℝ) :
    greenFn ω₀ ω t = ergodicGreen ω₀ ω t := by
  rw [greenFn_def, ite_eq_left hω]

/-- In nonergodic configurations $\omega > \omega_c$, $G(t) = G_e(t) + G_0 \sin(\omega_* t)$. -/
theorem greenFn_eq_ergodicGreen_add {ω₀ ω : ℝ} (hω : criticalFreq ω₀ < ω) (t : ℝ) :
    greenFn ω₀ ω t = ergodicGreen ω₀ ω t + locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * t) := by
  rw [greenFn_def, ite_eq_right (not_le.mpr hω)]

/-- Positivity of the localized mode amplitude $G_0 > 0$ when $\omega > \omega_c$ and
$\omega_0 > 0$. -/
theorem locModeAmp_pos {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) :
    0 < locModeAmp ω₀ ω := by
  have hl2 := half_lt_dimlessOscFreq_sq hω₀ hω
  rw [locModeAmp_def]
  have hnum : 0 < 8 * (ω / ω₀) ^ 2 - 4 := by linarith
  have hbase : 0 < 4 * (ω / ω₀) ^ 2 - 1 := by linarith
  exact div_pos hnum (mul_pos hω₀ (Real.rpow_pos_of_pos hbase _))

/-- Localized normal mode frequency lies strictly above the bath cutoff frequency:
$\omega_* > \omega_0$ whenever $\omega > \omega_c$ and $\omega_0 > 0$. -/
theorem locModeFreq_gt_cutoff {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) :
    ω₀ < locModeFreq ω₀ ω := by
  have hl2 := half_lt_dimlessOscFreq_sq hω₀ hω
  rw [locModeFreq_def]
  have hbase : 0 < 4 * (ω / ω₀) ^ 2 - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (4 * (ω / ω₀) ^ 2 - 1) := Real.sqrt_pos.mpr hbase
  have hgt1 : 1 < 2 * (ω / ω₀) ^ 2 / Real.sqrt (4 * (ω / ω₀) ^ 2 - 1) := by
    rw [one_lt_div hsqrt_pos]
    have hsq_lt : (Real.sqrt (4 * (ω / ω₀) ^ 2 - 1)) ^ 2 < (2 * (ω / ω₀) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hbase.le]
      nlinarith
    nlinarith [sq_nonneg (2 * (ω / ω₀) ^ 2 - Real.sqrt (4 * (ω / ω₀) ^ 2 - 1))]
  nlinarith

/-- Positivity of $\omega_* > 0$ when $\omega > \omega_c$ and $\omega_0 > 0$. -/
theorem locModeFreq_pos {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) :
    0 < locModeFreq ω₀ ω :=
  lt_trans hω₀ (locModeFreq_gt_cutoff hω₀ hω)

/-! ### Response decompositions and critical driving ratio -/

/-- In ergodic configurations $\omega \le \omega_c$, $q(t) = q_e(t)$. -/
theorem avgDisplacement_eq_ergodicResponse {m ω₀ ω F₀ Ω : ℝ}
    (hω : ω ≤ criticalFreq ω₀) (t : ℝ) :
    avgDisplacement m ω₀ ω F₀ Ω t = ergodicResponse m ω₀ ω F₀ Ω t := by
  rw [avgDisplacement_def, ergodicResponse_def]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [greenFn_eq_ergodicGreen hω]

/-- In nonergodic configurations $\omega > \omega_c$ with $\omega_0 > 0$,
$q(t) = q_e(t) + q_{ne}(t)$. -/
theorem avgDisplacement_eq_ergodicResponse_add_nonergodicResponse {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (t : ℝ) :
    avgDisplacement m ω₀ ω F₀ Ω t =
      ergodicResponse m ω₀ ω F₀ Ω t + nonergodicResponse m ω₀ ω F₀ Ω t := by
  rw [avgDisplacement_def, ergodicResponse_def, nonergodicResponse_def, ← mul_add]
  congr 1
  have hl2 := half_lt_dimlessOscFreq_sq hω₀ hω
  have hden_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 := by
    intro x hx
    have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hid : (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 =
        4 * (ω / ω₀) ^ 4 * (1 - x ^ 2) + (2 * (ω / ω₀) ^ 2 - 1) ^ 2 * x ^ 2 := by ring
    rw [hid]
    have h4 : 0 < 4 * (ω / ω₀) ^ 4 := by
      have : 0 < (ω / ω₀) ^ 2 := by linarith
      nlinarith
    have h2 : 0 < (2 * (ω / ω₀) ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith [sq_nonneg x, sq_nonneg ((2 * (ω / ω₀) ^ 2 - 1) * x)]
  have herg_cont : Continuous (ergodicGreen ω₀ ω) := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let m₀ := min (4 * (ω / ω₀) ^ 4) ((2 * (ω / ω₀) ^ 2 - 1) ^ 2)
    have hm₀ : 0 < m₀ := by
      refine lt_min ?_ (sq_pos_of_pos (by linarith))
      have : 0 < (ω / ω₀) ^ 2 := by linarith
      nlinarith
    let C := 4 / (Real.pi * ω₀) * (ω₀ / m₀) + 1
    have hC : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC, fun v huv ↦ ?_⟩
    rw [Real.dist_eq, ergodicGreen_def, ergodicGreen_def, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 4 / (Real.pi * ω₀))]
    have hint_diff :
        (∫ x in (0 : ℝ)..1, Real.sin (x * ω₀ * v) * x * Real.sqrt (1 - x ^ 2) /
          ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)) -
        (∫ x in (0 : ℝ)..1, Real.sin (x * ω₀ * u) * x * Real.sqrt (1 - x ^ 2) /
          ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)) =
        ∫ x in (0 : ℝ)..1,
          (Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)) * x * Real.sqrt (1 - x ^ 2) /
            ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun x _ ↦ by ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ (hden_pos x hx).ne'
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ (hden_pos x hx).ne'
    rw [hint_diff]
    have hbd : |∫ x in (0 : ℝ)..1,
          (Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)) * x * Real.sqrt (1 - x ^ 2) /
            ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)| ≤
        ω₀ / m₀ * |v - u| * (1 - 0) := by
      rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr zero_le_one)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const
        (E := ℝ) (C := ω₀ / m₀ * |v - u|) fun x hx ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos x hxIcc), abs_mul, abs_mul,
        abs_of_nonneg hx.1.le, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsin : |Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)| ≤ |x * ω₀ * v - x * ω₀ * u| :=
        Real.abs_sin_sub_sin_le _ _
      have harg : |x * ω₀ * v - x * ω₀ * u| = x * ω₀ * |v - u| := by
        have : x * ω₀ * v - x * ω₀ * u = x * ω₀ * (v - u) := by ring
        rw [this, abs_mul, abs_mul, abs_of_nonneg hx.1.le, abs_of_pos hω₀]
      have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one]
        nlinarith [hx.1, hx.2]
      have hden_ge : m₀ ≤ (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 := by
        have hid : (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 =
            4 * (ω / ω₀) ^ 4 * (1 - x ^ 2) + (2 * (ω / ω₀) ^ 2 - 1) ^ 2 * x ^ 2 := by ring
        rw [hid]
        have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hm1 : m₀ ≤ 4 * (ω / ω₀) ^ 4 := min_le_left _ _
        have hm2 : m₀ ≤ (2 * (ω / ω₀) ^ 2 - 1) ^ 2 := min_le_right _ _
        calc m₀ = m₀ * (1 - x ^ 2) + m₀ * x ^ 2 := by ring
          _ ≤ 4 * (ω / ω₀) ^ 4 * (1 - x ^ 2) + (2 * (ω / ω₀) ^ 2 - 1) ^ 2 * x ^ 2 := by
              nlinarith [sq_nonneg x]
      have hnum_le :
          |Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)| * x * Real.sqrt (1 - x ^ 2) ≤
            ω₀ * |v - u| := by
        have h1 : |Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)| ≤ x * ω₀ * |v - u| :=
          hsin.trans_eq harg
        have h0 : 0 ≤ x * ω₀ * |v - u| :=
          mul_nonneg (mul_nonneg hx.1.le hω₀.le) (abs_nonneg (v - u))
        have h2 : |Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)| * x ≤
            (x * ω₀ * |v - u|) * 1 :=
          mul_le_mul h1 hx.2 hx.1.le h0
        have h3 : |Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)| * x * Real.sqrt (1 - x ^ 2) ≤
            ((x * ω₀ * |v - u|) * 1) * 1 :=
          mul_le_mul h2 hsq (Real.sqrt_nonneg _) (mul_nonneg h0 zero_le_one)
        have hωv : 0 ≤ ω₀ * |v - u| := mul_nonneg hω₀.le (abs_nonneg (v - u))
        nlinarith [hx.2]
      exact (div_le_div₀ (mul_nonneg hω₀.le (abs_nonneg (v - u))) hnum_le hm₀ hden_ge).trans_eq
        (mul_div_right_comm ω₀ |v - u| m₀)
    rw [Real.dist_eq] at huv
    calc 4 / (Real.pi * ω₀) * |∫ x in (0 : ℝ)..1,
          (Real.sin (x * ω₀ * v) - Real.sin (x * ω₀ * u)) * x * Real.sqrt (1 - x ^ 2) /
            ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)|
        ≤ 4 / (Real.pi * ω₀) * (ω₀ / m₀ * |v - u| * (1 - 0)) := by gcongr
      _ ≤ C * |v - u| := by
          dsimp [C]
          nlinarith [abs_nonneg (v - u)]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left huv hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have h1 : IntervalIntegrable (fun τ ↦ ergodicGreen ω₀ ω (t - τ) * Real.sin (Ω * τ))
      volume 0 t :=
    ((herg_cont.comp (continuous_const.sub continuous_id)).mul (by fun_prop)).intervalIntegrable 0 t
  have h2 : IntervalIntegrable
      (fun τ ↦ (locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * (t - τ))) * Real.sin (Ω * τ))
      volume 0 t := by
    have hcont2 : Continuous fun τ : ℝ ↦
        (locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * (t - τ))) * Real.sin (Ω * τ) := by
      fun_prop
    exact hcont2.intervalIntegrable 0 t
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [greenFn_eq_ergodicGreen_add hω, add_mul]

/-- Relation $\omega_* = \Lambda_0(\omega / \omega_0)\,\omega_0$. -/
theorem locModeFreq_eq_critDriveRatio_mul (ω₀ ω : ℝ) :
    locModeFreq ω₀ ω = critDriveRatio (ω / ω₀) * ω₀ := by
  rw [locModeFreq_def, critDriveRatio_def]

/-- Strict inequality $1 < \Lambda_0(\lambda)$ for $\lambda > 1/\sqrt{2}$ ($1/2 < \lambda^2$). -/
theorem one_lt_critDriveRatio {l : ℝ} (hl : 1 / 2 < l ^ 2) :
    1 < critDriveRatio l := by
  rw [critDriveRatio_def]
  have hbase : 0 < 4 * l ^ 2 - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (4 * l ^ 2 - 1) := Real.sqrt_pos.mpr hbase
  rw [one_lt_div hsqrt_pos]
  have hsq_lt : (Real.sqrt (4 * l ^ 2 - 1)) ^ 2 < (2 * l ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hbase.le]
    nlinarith
  nlinarith [sq_nonneg (2 * l ^ 2 - Real.sqrt (4 * l ^ 2 - 1))]

end Papers.arxiv_2304_07371

end
end
