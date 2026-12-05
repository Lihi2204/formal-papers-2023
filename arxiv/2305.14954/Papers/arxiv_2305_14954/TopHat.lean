module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
"Weakly nonlinear analysis of a two-species non-local advection-diffusion system",
arXiv:2305.14954 (2023-05-24), https://arxiv.org/abs/2305.14954.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_14954.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Top-Hat Kernel Bifurcation and Stability Analysis

Formalizes Section 4 (`\label{sec:th}`) of `arXiv:2305.14954` for the top-hat sensing kernel
`topHatKernel` (`\eqref{eq:top-hat}`) and its nondimensionalization `ndTopHatKernel`
(`\eqref{eq:ndtop-hat}`):

1. **Kernel rescaling and Fourier transform**: rescaling `α * topHatKernel α (α * x) =
   ndTopHatKernel x` and the exact Fourier cosine formula
   `kernelFourierCos ndTopHatKernel q = if q = 0 then 1 else Real.sin q / q`
   (`\eqref{eq:hat-kernel}`).
2. **Linear stability analysis (Subsection 4.1)**: strict optimality of the fundamental wavenumber
   `q₁ = 2π / L` over all higher harmonics `m ≥ 2` (`\eqref{eq:qc}`), exact instability thresholds
   `γc⁺` and `γc⁻` (`\eqref{eq:gammac}`, `\eqref{eq:inst_cond_th}`), and phase alignment of the
   critical eigenvector `modeVectorRho₂`.
3. **Exact algebraic formulas for `Λ` and `Γ` (Subsection 4.2)**: harmonic nonresonance
   `1 - γc² ū₁ ū₂ K̂₁(2 q₁)² = sin² q₁ > 0`, exact formula for `stuartLandauLambda`, equal-density
   sign regimes (`L = 3` for `γ > 0`, `L = 6` for `γ < 0`), and equal-density stability indicator
   `stabilityGamma` (`\eqref{eq:Gamma_th}` for `γ > 0` with unique root `L_* ∈ (3.48, 3.49)`,
   and `Γ⁻ < 0` for all `L > 2` when `γ < 0`).
4. **Unequal-density bifurcation regimes**: full sign-regime classification of `Λ` when
   `ū₁ ≠ ū₂` for both `γ > 0` (`L₁ ∈ (8/3, 3)`, `L₂ > 8`) and `γ < 0` (`L₁⁻ ∈ (2, 8/3)`,
   `L₂⁻ ∈ (6, 8)`).
5. **Benchmark regimes (Subsection 4.3–4.4)**: exact sign verifications at the parameter points of
   Figures 4–8.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2305_14954

/-! ### 1. Top-Hat Kernel Scaling and Exact Fourier Transform -/

/-- Nondimensional rescaling of the top-hat kernel: `α * topHatKernel α (α * x) = ndTopHatKernel x`
for every sensing radius `α > 0` and real `x` (`\eqref{eq:top-hat}`, `\eqref{eq:ndtop-hat}`). -/
theorem topHatKernel_rescale {α : ℝ} (hα : 0 < α) (x : ℝ) :
    α * topHatKernel α (α * x) = ndTopHatKernel x := by
  by_cases hx : |x| ≤ 1
  · have hαx : |α * x| ≤ α := by
      rw [abs_mul, abs_of_pos hα]
      exact mul_le_of_le_one_right hα.le hx
    rw [topHatKernel_of_abs_le hαx, ndTopHatKernel_of_abs_le hx]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp
  · have hx_gt : 1 < |x| := lt_of_not_ge hx
    have hαx_gt : α < |α * x| := by
      rw [abs_mul, abs_of_pos hα]
      exact lt_mul_of_one_lt_right hα hx_gt
    rw [topHatKernel_of_lt_abs hαx_gt, ndTopHatKernel_of_lt_abs hx_gt, mul_zero]

/-- Exact Fourier cosine transform of `ndTopHatKernel` at nonzero wavenumbers `q ≠ 0`:
`K̂₁(q) = sin(q) / q` (`\eqref{eq:hat-kernel}`). -/
theorem kernelFourierCos_ndTopHatKernel_of_ne_zero {q : ℝ} (hq : q ≠ 0) :
    kernelFourierCos ndTopHatKernel q = Real.sin q / q := by
  rw [kernelFourierCos_def]
  have hcongr : Set.EqOn (fun x ↦ ndTopHatKernel x * Real.cos (q * x))
      (fun x ↦ (2 : ℝ)⁻¹ * Real.cos (q * x)) (Set.uIcc (-1 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hx
    dsimp only
    rw [ndTopHatKernel_of_abs_le (abs_le.mpr hx)]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (q * t) / (2 * q)) ((2 : ℝ)⁻¹ * Real.cos (q * x)) x := by
    intro x _
    have hqx : HasDerivAt (fun t ↦ q * t) q x := by simpa using (hasDerivAt_id x).const_mul q
    have hsin : HasDerivAt (fun t ↦ Real.sin (q * t)) (Real.cos (q * x) * q) x :=
      (Real.hasDerivAt_sin (q * x)).comp x hqx
    convert hsin.div_const (2 * q) using 1
    field_simp
  have hint : IntervalIntegrable (fun x ↦ (2 : ℝ)⁻¹ * Real.cos (q * x)) volume (-1) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_neg, Real.sin_neg]
  field_simp
  ring

/-- Exact Fourier cosine transform of the unit-radius top-hat kernel `ndTopHatKernel`:
`K̂₁(q) = 1` if `q = 0`, and `sin(q) / q` otherwise (`\eqref{eq:hat-kernel}`). -/
theorem kernelFourierCos_ndTopHatKernel (q : ℝ) :
    kernelFourierCos ndTopHatKernel q = if q = 0 then 1 else Real.sin q / q := by
  split_ifs with hq
  · subst hq
    exact kernelFourierCos_zero ndTopHatKernel_isSymmetricCompactKernel
  · exact kernelFourierCos_ndTopHatKernel_of_ne_zero hq

/-- Complex Fourier transform of `ndTopHatKernel` matching Equation `\eqref{eq:hat-kernel}`. -/
theorem integral_ndTopHatKernel_exp_neg_eq (q : ℝ) :
    ∫ x in (-1 : ℝ)..1,
        (ndTopHatKernel x : ℂ) * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)) =
      ((if q = 0 then 1 else Real.sin q / q : ℝ) : ℂ) := by
  rw [integral_kernel_exp_neg_eq ndTopHatKernel_isSymmetricCompactKernel q,
    kernelFourierCos_ndTopHatKernel q]

/-- Doubling identity for `kernelFourierCos ndTopHatKernel`:
`K̂₁(2 q) = K̂₁(q) * cos(q)` for all `q : ℝ`. -/
theorem kernelFourierCos_ndTopHatKernel_two_mul (q : ℝ) :
    kernelFourierCos ndTopHatKernel (2 * q) = kernelFourierCos ndTopHatKernel q * Real.cos q := by
  by_cases hq : q = 0
  · subst hq; simp [kernelFourierCos_ndTopHatKernel]
  · have h2q : 2 * q ≠ 0 := mul_ne_zero two_ne_zero hq
    rw [kernelFourierCos_ndTopHatKernel_of_ne_zero h2q,
      kernelFourierCos_ndTopHatKernel_of_ne_zero hq, Real.sin_two_mul]
    field_simp

/-! ### 2. Wavenumber Optimality and Linear Stability Thresholds -/

/-- For `L > 2`, the fundamental admissible wavenumber `q₁ = 2π / L` lies in `(0, π)`. -/
theorem admissibleWavenumber_one_mem_Ioo {L : ℝ} (hL : 2 < L) :
    admissibleWavenumber L 1 ∈ Set.Ioo 0 Real.pi := by
  rw [admissibleWavenumber_def, Nat.cast_one, mul_one]
  refine ⟨div_pos (mul_pos two_pos Real.pi_pos) (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- For `L > 2`, `q₁ = 2π / L ∈ (0, π)` and `0 < K̂₁(q₁) < 1`. -/
theorem kernelFourierCos_ndTopHatKernel_pos_lt_one {L : ℝ} (hL : 2 < L) :
    0 < admissibleWavenumber L 1 ∧
      admissibleWavenumber L 1 < Real.pi ∧
      0 < kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) ∧
      kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) < 1 := by
  obtain ⟨hq_pos, hq_lt⟩ := admissibleWavenumber_one_mem_Ioo hL
  refine ⟨hq_pos, hq_lt, ?_, ?_⟩
  · rw [kernelFourierCos_ndTopHatKernel_of_ne_zero hq_pos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hq_pos hq_lt) hq_pos
  · rw [kernelFourierCos_ndTopHatKernel_of_ne_zero hq_pos.ne', div_lt_one hq_pos]
    exact Real.sin_lt hq_pos

private theorem abs_cos_lt_one_of_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    |Real.cos q| < 1 := by
  have hsin : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hsq : Real.cos q ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq q]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private theorem abs_sin_mul_lt_mul_sin {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) {m : ℕ}
    (hm : 2 ≤ m) : |Real.sin ((m : ℝ) * q)| < (m : ℝ) * Real.sin q := by
  have hsin : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hcos : |Real.cos q| < 1 := abs_cos_lt_one_of_mem_Ioo hq
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat, Real.sin_two_mul, abs_mul, abs_mul, abs_two, abs_of_pos hsin]
    nlinarith
  | succ k _ ih =>
    have hadd : ((k + 1 : ℕ) : ℝ) * q = (k : ℝ) * q + q := by push_cast; ring
    rw [hadd, Real.sin_add]
    have htri : |Real.sin ((k : ℝ) * q) * Real.cos q + Real.cos ((k : ℝ) * q) * Real.sin q| ≤
        |Real.sin ((k : ℝ) * q)| * |Real.cos q| +
          |Real.cos ((k : ℝ) * q)| * |Real.sin q| := by
      simpa [abs_mul] using
        abs_add_le (Real.sin ((k : ℝ) * q) * Real.cos q) (Real.cos ((k : ℝ) * q) * Real.sin q)
    have h1 : |Real.sin ((k : ℝ) * q)| * |Real.cos q| ≤ |Real.sin ((k : ℝ) * q)| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one q)
    have h2 : |Real.cos ((k : ℝ) * q)| * |Real.sin q| ≤ Real.sin q := by
      rw [abs_of_pos hsin]
      exact mul_le_of_le_one_left hsin.le (Real.abs_cos_le_one _)
    have hcast : ((k + 1 : ℕ) : ℝ) * Real.sin q = (k : ℝ) * Real.sin q + Real.sin q := by
      push_cast; ring
    linarith

/-- Strict wavenumber optimality (`\eqref{eq:qc}`): for `L > 2` and every higher mode `m ≥ 2`,
`|K̂₁(q_m)| < K̂₁(q₁)`. Hence `q_c = q₁ = 2π / L` is uniquely maximized in magnitude among all
nonzero admissible wavenumbers. -/
theorem abs_kernelFourierCos_ndTopHatKernel_lt {L : ℝ} (hL : 2 < L) {m : ℕ} (hm : 2 ≤ m) :
    |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| <
      kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) := by
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL
  have hm_pos : (0 : ℝ) < m := by positivity
  have hqm_eq : admissibleWavenumber L m = (m : ℝ) * admissibleWavenumber L 1 := by
    simp only [admissibleWavenumber_def, Nat.cast_one, mul_one]; ring
  have hqm_pos : 0 < admissibleWavenumber L m := by rw [hqm_eq]; exact mul_pos hm_pos hq₁.1
  rw [kernelFourierCos_ndTopHatKernel_of_ne_zero hqm_pos.ne',
    kernelFourierCos_ndTopHatKernel_of_ne_zero hq₁.1.ne', hqm_eq, abs_div,
    abs_of_pos (mul_pos hm_pos hq₁.1)]
  calc |Real.sin ((m : ℝ) * admissibleWavenumber L 1)| / ((m : ℝ) * admissibleWavenumber L 1)
      < ((m : ℝ) * Real.sin (admissibleWavenumber L 1)) /
          ((m : ℝ) * admissibleWavenumber L 1) :=
        div_lt_div_of_pos_right (abs_sin_mul_lt_mul_sin hq₁ hm) (mul_pos hm_pos hq₁.1)
    _ = Real.sin (admissibleWavenumber L 1) / admissibleWavenumber L 1 := by field_simp

/-- Non-strict wavenumber optimality for all `m ≥ 1`: `|K̂₁(q_m)| ≤ K̂₁(q₁)`. -/
theorem abs_kernelFourierCos_ndTopHatKernel_le {L : ℝ} (hL : 2 < L) {m : ℕ} (hm : 1 ≤ m) :
    |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| ≤
      kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [abs_of_pos (kernelFourierCos_ndTopHatKernel_pos_lt_one hL).2.2.1]
  · exact (abs_kernelFourierCos_ndTopHatKernel_lt hL hm2).le

/-- Exact instability thresholds `\eqref{eq:gammac}`, instability condition
`\eqref{eq:inst_cond_th}`, and critical eigenvector phase alignment (`modeVectorRho₂ < 0` for
`γ > 0`, `modeVectorRho₂ > 0` for `γ < 0`, Section 4.2 line 996) for `ndTopHatKernel`. -/
theorem instabilityThreshold_ndTopHatKernel {L u₁bar u₂bar : ℝ} (hL : 2 < L)
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) :
    let q₁ := admissibleWavenumber L 1
    let K₁ := kernelFourierCos ndTopHatKernel q₁
    let γp := instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel q₁
    let γm := instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel q₁
    γp = 1 / (K₁ * Real.sqrt (u₁bar * u₂bar)) ∧
      γm = -(1 / (K₁ * Real.sqrt (u₁bar * u₂bar))) ∧
      0 < γp ∧ γm < 0 ∧
      modeVectorRho₂ γp u₁bar ndTopHatKernel q₁ < 0 ∧
      0 < modeVectorRho₂ γm u₁bar ndTopHatKernel q₁ ∧
      (∀ γ : ℝ, 0 < growthRateMinus γ u₁bar u₂bar ndTopHatKernel q₁ ↔ γp < γ) ∧
      (∀ γ : ℝ, 0 < growthRatePlus γ u₁bar u₂bar ndTopHatKernel q₁ ↔ γ < γm) := by
  intro q₁ K₁ γp γm
  obtain ⟨hq₁_pos, _, hK₁_pos, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hsqrt : 0 < Real.sqrt (u₁bar * u₂bar) := Real.sqrt_pos.mpr (mul_pos hu₁ hu₂)
  have hden : 0 < K₁ * Real.sqrt (u₁bar * u₂bar) := mul_pos hK₁_pos hsqrt
  have hγp_eq : γp = 1 / (K₁ * Real.sqrt (u₁bar * u₂bar)) := by
    dsimp only [γp, K₁]; rw [instabilityThresholdPlus_def, abs_of_pos hK₁_pos]
  have hγm_eq : γm = -(1 / (K₁ * Real.sqrt (u₁bar * u₂bar))) := by
    dsimp only [γm, K₁]; rw [instabilityThresholdMinus_def, abs_of_pos hK₁_pos]
  have hγp_pos : 0 < γp := by rw [hγp_eq]; positivity
  have hγm_neg : γm < 0 := by rw [hγm_eq]; exact neg_lt_zero.mpr (one_div_pos.mpr hden)
  have hρp_neg : modeVectorRho₂ γp u₁bar ndTopHatKernel q₁ < 0 := by
    rw [modeVectorRho₂_def]
    exact neg_lt_zero.mpr (one_div_pos.mpr (mul_pos (mul_pos hγp_pos hu₁) hK₁_pos))
  have hρm_pos : 0 < modeVectorRho₂ γm u₁bar ndTopHatKernel q₁ := by
    rw [modeVectorRho₂_def]
    have hneg : γm * u₁bar * K₁ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hγm_neg hu₁) hK₁_pos
    exact neg_pos.mpr (one_div_neg.mpr hneg)
  refine ⟨hγp_eq, hγm_eq, hγp_pos, hγm_neg, hρp_neg, hρm_pos, fun γ ↦ ?_, fun γ ↦ ?_⟩
  · rw [growthRateMinus_def, abs_of_pos hK₁_pos, hγp_eq, div_lt_iff₀ hden]
    have hq₁_sq : 0 < q₁ ^ 2 := sq_pos_of_pos hq₁_pos
    exact ⟨fun hlt ↦ by nlinarith, fun hgt ↦ by nlinarith⟩
  · have hdiv : -(1 / (K₁ * Real.sqrt (u₁bar * u₂bar))) =
        (-1 : ℝ) / (K₁ * Real.sqrt (u₁bar * u₂bar)) := by ring
    rw [growthRatePlus_def, abs_of_pos hK₁_pos, hγm_eq, hdiv, lt_div_iff₀ hden]
    have hq₁_sq : 0 < q₁ ^ 2 := sq_pos_of_pos hq₁_pos
    exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩

/-- Higher admissible modes `m ≥ 2` remain strictly linearly stable (`< 0`) throughout the
threshold interval `[γc⁻, γc⁺]`, confirming `q₁` as the first mode destabilized
(`\eqref{eq:qc}`). -/
theorem growthRate_ndTopHat_higher_modes_neg {L u₁bar u₂bar γ : ℝ} (hL : 2 < L)
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) {m : ℕ} (hm : 2 ≤ m)
    (hγ_lo : instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1) ≤ γ)
    (hγ_hi : γ ≤ instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1)) :
    growthRatePlus γ u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L m) < 0 ∧
      growthRateMinus γ u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L m) < 0 := by
  have hthresh := instabilityThreshold_ndTopHatKernel hL hu₁ hu₂
  set q₁ := admissibleWavenumber L 1
  set K₁ := kernelFourierCos ndTopHatKernel q₁
  have hK₁_pos : 0 < K₁ := (kernelFourierCos_ndTopHatKernel_pos_lt_one hL).2.2.1
  have hsqrt_pos : 0 < Real.sqrt (u₁bar * u₂bar) := Real.sqrt_pos.mpr (mul_pos hu₁ hu₂)
  have hden : 0 < K₁ * Real.sqrt (u₁bar * u₂bar) := mul_pos hK₁_pos hsqrt_pos
  have hqm_pos : 0 < admissibleWavenumber L m := by rw [admissibleWavenumber_def]; positivity
  have hKm_lt : |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| < K₁ :=
    abs_kernelFourierCos_ndTopHatKernel_lt hL hm
  have hγ_abs : |γ| * (K₁ * Real.sqrt (u₁bar * u₂bar)) ≤ 1 := by
    have h1 : -(1 / (K₁ * Real.sqrt (u₁bar * u₂bar))) ≤ γ := hthresh.2.1 ▸ hγ_lo
    have h2 : γ ≤ 1 / (K₁ * Real.sqrt (u₁bar * u₂bar)) := hthresh.1 ▸ hγ_hi
    exact (le_div_iff₀ hden).mp (abs_le.mpr ⟨h1, h2⟩)
  have hbound : |γ| * |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| *
      Real.sqrt (u₁bar * u₂bar) < 1 := by
    rcases eq_or_lt_of_le (abs_nonneg γ) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]; exact zero_lt_one
    · calc |γ| * |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| *
            Real.sqrt (u₁bar * u₂bar)
          < |γ| * K₁ * Real.sqrt (u₁bar * u₂bar) := by gcongr
        _ = |γ| * (K₁ * Real.sqrt (u₁bar * u₂bar)) := by ring
        _ ≤ 1 := hγ_abs
  have hpm : |γ * |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| *
      Real.sqrt (u₁bar * u₂bar)| < 1 := by
    rw [abs_mul, abs_mul, abs_abs, abs_of_pos hsqrt_pos]; exact hbound
  have h1p : 0 < 1 + γ * |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| *
      Real.sqrt (u₁bar * u₂bar) := by linarith [(abs_lt.mp hpm).1]
  have h1m : 0 < 1 - γ * |kernelFourierCos ndTopHatKernel (admissibleWavenumber L m)| *
      Real.sqrt (u₁bar * u₂bar) := by linarith [(abs_lt.mp hpm).2]
  rw [growthRatePlus_def, growthRateMinus_def]
  exact ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hqm_pos)) h1p,
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hqm_pos)) h1m⟩

/-! ### 3. Exact Algebraic Formulas for `Λ` and `Γ` -/

/-- Second-harmonic denominator identity and positivity at the bifurcation threshold:
`1 - γc² ū₁ ū₂ K̂₁(2 q₁)² = sin²(q₁) > 0` for all `L > 2`. -/
theorem harmonic_denom_pos {L γc u₁bar u₂bar : ℝ} (hL : 2 < L)
    (hcrit : γc ^ 2 * u₁bar * u₂bar *
      kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) ^ 2 = 1) :
    1 - γc ^ 2 * u₁bar * u₂bar *
        kernelFourierCos ndTopHatKernel (2 * admissibleWavenumber L 1) ^ 2 =
        Real.sin (admissibleWavenumber L 1) ^ 2 ∧
      0 < Real.sin (admissibleWavenumber L 1) ^ 2 := by
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL
  have hsin_pos : 0 < Real.sin (admissibleWavenumber L 1) :=
    Real.sin_pos_of_pos_of_lt_pi hq₁.1 hq₁.2
  rw [kernelFourierCos_ndTopHatKernel_two_mul]
  have heq : 1 - γc ^ 2 * u₁bar * u₂bar *
      (kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) *
        Real.cos (admissibleWavenumber L 1)) ^ 2 =
      Real.sin (admissibleWavenumber L 1) ^ 2 := by
    calc 1 - γc ^ 2 * u₁bar * u₂bar *
          (kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) *
            Real.cos (admissibleWavenumber L 1)) ^ 2
        = 1 - (γc ^ 2 * u₁bar * u₂bar *
            kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) ^ 2) *
            Real.cos (admissibleWavenumber L 1) ^ 2 := by ring
      _ = 1 - Real.cos (admissibleWavenumber L 1) ^ 2 := by rw [hcrit, one_mul]
      _ = Real.sin (admissibleWavenumber L 1) ^ 2 := (Real.sin_sq _).symm
  exact ⟨heq, sq_pos_of_pos hsin_pos⟩

/-- Exact algebraic formula for the cubic Stuart–Landau coefficient `Λ` on `ndTopHatKernel`
at `γc = s / (K̂₁(q₁) √(ū₁ ū₂))` with `s ∈ {1, -1}` (`r := √(ū₂ / ū₁)`). -/
theorem stuartLandauLambda_ndTopHat_eq {L u₁bar u₂bar s γc : ℝ}
    (hL : 2 < L) (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) (hs : s = 1 ∨ s = -1)
    (hγc : γc = s / (kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) *
      Real.sqrt (u₁bar * u₂bar))) :
    let q₁ := admissibleWavenumber L 1
    let r := Real.sqrt (u₂bar / u₁bar)
    stuartLandauLambda γc u₁bar u₂bar ndTopHatKernel q₁ =
      q₁ ^ 2 * (2 * s * Real.cos q₁ + (r + r⁻¹) * (1 - 2 * Real.cos q₁ ^ 2)) /
        (4 * u₁bar ^ 2 * r * Real.sin q₁ ^ 2) := by
  intro q₁ r
  obtain ⟨hq₁_pos, hq₁_lt, hK₁_pos, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hu₂ hu₁)
  have hsin_pos : 0 < Real.sin q₁ := Real.sin_pos_of_pos_of_lt_pi hq₁_pos hq₁_lt
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsqrt_prod : Real.sqrt (u₁bar * u₂bar) = u₁bar * r := by
    calc Real.sqrt (u₁bar * u₂bar)
        = Real.sqrt (u₁bar ^ 2 * (u₂bar / u₁bar)) := by congr 1; field_simp
      _ = Real.sqrt (u₁bar ^ 2) * r := Real.sqrt_mul (sq_nonneg u₁bar) _
      _ = u₁bar * r := by rw [Real.sqrt_sq hu₁.le]
  have hu₂_eq : u₂bar = u₁bar * r ^ 2 := by
    have hr2 : r ^ 2 = u₂bar / u₁bar := Real.sq_sqrt (div_pos hu₂ hu₁).le
    rw [hr2]; field_simp
  have hγc' : γc = s / (kernelFourierCos ndTopHatKernel q₁ * (u₁bar * r)) := by
    rw [hγc, hsqrt_prod]
  have hcrit : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos ndTopHatKernel q₁ ^ 2 = 1 := by
    rw [hγc', hu₂_eq]
    have hK₁_ne : kernelFourierCos ndTopHatKernel q₁ ≠ 0 := hK₁_pos.ne'
    have hu₁_ne : u₁bar ≠ 0 := hu₁.ne'
    have hr_ne : r ≠ 0 := hr_pos.ne'
    calc (s / (kernelFourierCos ndTopHatKernel q₁ * (u₁bar * r))) ^ 2 *
          u₁bar * (u₁bar * r ^ 2) * kernelFourierCos ndTopHatKernel q₁ ^ 2
        = s ^ 2 := by field_simp
      _ = 1 := hs_sq
  have hden := (harmonic_denom_pos hL hcrit).1
  dsimp only [q₁] at hγc' hden ⊢
  rw [stuartLandauLambda_def, harmonicCoeffPsi₁_def, harmonicCoeffPsi₂_def,
    modeVectorRho₂_def, adjointVectorA₂_def, hden, kernelFourierCos_ndTopHatKernel_two_mul,
    hγc', hu₂_eq]
  have hK₁_ne : kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) ≠ 0 := hK₁_pos.ne'
  have hu₁_ne : u₁bar ≠ 0 := hu₁.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsin_ne : Real.sin (admissibleWavenumber L 1) ≠ 0 := hsin_pos.ne'
  rcases hs with rfl | rfl <;> (field_simp; ring)

private theorem stuartLandauLambda_ndTopHat_plus_eq {L u₁bar u₂bar : ℝ} (hL : 2 < L)
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) :
    stuartLandauLambda
        (instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
        u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1) =
      (admissibleWavenumber L 1) ^ 2 *
        (2 * Real.cos (admissibleWavenumber L 1) +
          (Real.sqrt (u₂bar / u₁bar) + (Real.sqrt (u₂bar / u₁bar))⁻¹) *
            (1 - 2 * Real.cos (admissibleWavenumber L 1) ^ 2)) /
        (4 * u₁bar ^ 2 * Real.sqrt (u₂bar / u₁bar) *
          Real.sin (admissibleWavenumber L 1) ^ 2) := by
  have hthresh := (instabilityThreshold_ndTopHatKernel hL hu₁ hu₂).1
  simpa only [one_mul, mul_one] using stuartLandauLambda_ndTopHat_eq hL hu₁ hu₂ (Or.inl rfl) hthresh

private theorem stuartLandauLambda_ndTopHat_minus_eq {L u₁bar u₂bar : ℝ} (hL : 2 < L)
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) :
    stuartLandauLambda
        (instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
        u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1) =
      (admissibleWavenumber L 1) ^ 2 *
        (-2 * Real.cos (admissibleWavenumber L 1) +
          (Real.sqrt (u₂bar / u₁bar) + (Real.sqrt (u₂bar / u₁bar))⁻¹) *
            (1 - 2 * Real.cos (admissibleWavenumber L 1) ^ 2)) /
        (4 * u₁bar ^ 2 * Real.sqrt (u₂bar / u₁bar) *
          Real.sin (admissibleWavenumber L 1) ^ 2) := by
  have hthresh : instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1) =
      (-1 : ℝ) / (kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) *
        Real.sqrt (u₁bar * u₂bar)) := by
    rw [(instabilityThreshold_ndTopHatKernel hL hu₁ hu₂).2.1]; ring
  simpa only [mul_neg, mul_one, neg_mul] using
    stuartLandauLambda_ndTopHat_eq hL hu₁ hu₂ (Or.inr rfl) hthresh

private theorem cos_q1_mem_Ioo {L : ℝ} (hL : 2 < L) :
    Real.cos (admissibleWavenumber L 1) ∈ Set.Ioo (-1) 1 := by
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL
  refine ⟨?_, ?_⟩
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hq₁.1.le le_rfl hq₁.2
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hq₁.2.le hq₁.1

private theorem cos_q1_lt_of_lt {L₁ L₂ : ℝ} (h1 : 2 < L₁) (h12 : L₁ < L₂) :
    Real.cos (admissibleWavenumber L₁ 1) < Real.cos (admissibleWavenumber L₂ 1) := by
  have hq₁ := admissibleWavenumber_one_mem_Ioo h1
  have hq₂ := admissibleWavenumber_one_mem_Ioo (h1.trans h12)
  have hlt : admissibleWavenumber L₂ 1 < admissibleWavenumber L₁ 1 := by
    simp only [admissibleWavenumber_def, Nat.cast_one, mul_one]
    exact div_lt_div_of_pos_left (mul_pos two_pos Real.pi_pos) (by linarith) h12
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hq₂.1.le hq₁.2.le hlt

private theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]

/-- Equal-density specialization of `Λ` for `γ > 0` (`ū₁ = ū₂ > 0`):
`Λ⁺ = q₁² (2 cos q₁ + 1) / (2 ū₁² (1 + cos q₁))`. -/
theorem stuartLandauLambda_ndTopHat_equal_pos_eq {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
    stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁ =
      q₁ ^ 2 * (2 * Real.cos q₁ + 1) / (2 * u₁bar ^ 2 * (1 + Real.cos q₁)) := by
  intro q₁ γc
  dsimp only [q₁, γc]
  have hlam := stuartLandauLambda_ndTopHat_plus_eq hL hu₁ hu₁
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL
  have hcos := cos_q1_mem_Ioo hL
  have hr1 : Real.sqrt (u₁bar / u₁bar) = 1 := by rw [div_self hu₁.ne', Real.sqrt_one]
  have hsin_ne : Real.sin (admissibleWavenumber L 1) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hq₁.1 hq₁.2).ne'
  have h1pc_ne : 1 + Real.cos (admissibleWavenumber L 1) ≠ 0 := by linarith [hcos.1]
  have h1mc_ne : 1 - Real.cos (admissibleWavenumber L 1) ≠ 0 := by linarith [hcos.2]
  have hsin_sq : Real.sin (admissibleWavenumber L 1) ^ 2 =
      (1 - Real.cos (admissibleWavenumber L 1)) * (1 + Real.cos (admissibleWavenumber L 1)) := by
    rw [Real.sin_sq]; ring
  rw [hlam, hr1, inv_one, hsin_sq]
  field_simp
  ring

/-- Equal-density specialization of `Λ` for `γ < 0` (`ū₁ = ū₂ > 0`):
`Λ⁻ = q₁² (1 - 2 cos q₁) / (2 ū₁² (1 - cos q₁))`. -/
theorem stuartLandauLambda_ndTopHat_equal_neg_eq {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁bar u₁bar ndTopHatKernel q₁
    stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁ =
      q₁ ^ 2 * (1 - 2 * Real.cos q₁) / (2 * u₁bar ^ 2 * (1 - Real.cos q₁)) := by
  intro q₁ γc
  dsimp only [q₁, γc]
  have hlam := stuartLandauLambda_ndTopHat_minus_eq hL hu₁ hu₁
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL
  have hcos := cos_q1_mem_Ioo hL
  have hr1 : Real.sqrt (u₁bar / u₁bar) = 1 := by rw [div_self hu₁.ne', Real.sqrt_one]
  have hsin_ne : Real.sin (admissibleWavenumber L 1) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hq₁.1 hq₁.2).ne'
  have h1mc_ne : 1 - Real.cos (admissibleWavenumber L 1) ≠ 0 := by linarith [hcos.2]
  have h1pc_ne : 1 + Real.cos (admissibleWavenumber L 1) ≠ 0 := by linarith [hcos.1]
  have hsin_sq : Real.sin (admissibleWavenumber L 1) ^ 2 =
      (1 - Real.cos (admissibleWavenumber L 1)) * (1 + Real.cos (admissibleWavenumber L 1)) := by
    rw [Real.sin_sq]; ring
  rw [hlam, hr1, inv_one, hsin_sq]
  field_simp
  ring

/-- Equal-density sign classification of `Λ` for `γ > 0`:
subcritical (`Λ < 0`) on `(2, 3)`, `Λ = 0` at `L = 3`, and supercritical (`Λ > 0`) on `(3, ∞)`. -/
theorem stuartLandauLambda_ndTopHat_equal_pos_signs {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
    let lam := stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁
    (L < 3 → lam < 0) ∧ (L = 3 → lam = 0) ∧ (3 < L → 0 < lam) := by
  intro q₁ γc lam
  dsimp only [lam, q₁, γc]
  have hlam := stuartLandauLambda_ndTopHat_equal_pos_eq hL hu₁
  dsimp only at hlam
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL
  have hcos := cos_q1_mem_Ioo hL
  have hden_pos : 0 < 2 * u₁bar ^ 2 * (1 + Real.cos (admissibleWavenumber L 1)) := by
    have h1 : 0 < 1 + Real.cos (admissibleWavenumber L 1) := by linarith [hcos.1]
    positivity
  have hcos3 : Real.cos (admissibleWavenumber 3 1) = -(1 / 2) := by
    simp only [admissibleWavenumber_def, Nat.cast_one, mul_one, cos_two_pi_div_three]
  refine ⟨fun hL3 ↦ ?_, fun hL3 ↦ ?_, fun h3L ↦ ?_⟩
  · have hcos_lt : Real.cos (admissibleWavenumber L 1) < -(1 / 2) :=
      hcos3 ▸ cos_q1_lt_of_lt hL hL3
    rw [hlam]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hq₁.1) (by linarith)) hden_pos
  · have hcos_eq : Real.cos (admissibleWavenumber L 1) = -(1 / 2) := by rw [hL3, hcos3]
    rw [hlam, hcos_eq]; ring
  · have hcos_gt : -(1 / 2) < Real.cos (admissibleWavenumber L 1) :=
      hcos3 ▸ cos_q1_lt_of_lt (by norm_num) h3L
    rw [hlam]
    exact div_pos (mul_pos (sq_pos_of_pos hq₁.1) (by linarith)) hden_pos

/-- Equal-density sign classification of `Λ` for `γ < 0`:
supercritical (`Λ > 0`) on `(2, 6)`, `Λ = 0` at `L = 6`, and subcritical (`Λ < 0`) on `(6, ∞)`. -/
theorem stuartLandauLambda_ndTopHat_equal_neg_signs {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁bar u₁bar ndTopHatKernel q₁
    let lam := stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁
    (L < 6 → 0 < lam) ∧ (L = 6 → lam = 0) ∧ (6 < L → lam < 0) := by
  intro q₁ γc lam
  dsimp only [lam, q₁, γc]
  have hlam := stuartLandauLambda_ndTopHat_equal_neg_eq hL hu₁
  dsimp only at hlam
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL
  have hcos := cos_q1_mem_Ioo hL
  have hden_pos : 0 < 2 * u₁bar ^ 2 * (1 - Real.cos (admissibleWavenumber L 1)) := by
    have h1 : 0 < 1 - Real.cos (admissibleWavenumber L 1) := by linarith [hcos.2]
    positivity
  have hcos6 : Real.cos (admissibleWavenumber 6 1) = 1 / 2 := by
    have h : admissibleWavenumber 6 1 = Real.pi / 3 := by
      simp only [admissibleWavenumber_def, Nat.cast_one, mul_one]; ring
    rw [h, Real.cos_pi_div_three]
  refine ⟨fun hL6 ↦ ?_, fun hL6 ↦ ?_, fun h6L ↦ ?_⟩
  · have hcos_lt : Real.cos (admissibleWavenumber L 1) < 1 / 2 := hcos6 ▸ cos_q1_lt_of_lt hL hL6
    rw [hlam]
    exact div_pos (mul_pos (sq_pos_of_pos hq₁.1) (by linarith)) hden_pos
  · have hcos_eq : Real.cos (admissibleWavenumber L 1) = 1 / 2 := by rw [hL6, hcos6]
    rw [hlam, hcos_eq]; ring
  · have hcos_gt : 1 / 2 < Real.cos (admissibleWavenumber L 1) :=
      hcos6 ▸ cos_q1_lt_of_lt (by norm_num) h6L
    rw [hlam]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hq₁.1) (by linarith)) hden_pos

/-- Exact formula for `Γ` in the equal-density mutual-avoidance regime (`γ > 0`,
`\eqref{eq:Gamma_th}`):
`Γ⁺ = (1 + K̂₁(q₁))(2 K̂₁(2 q₁) + K̂₁(q₁)) / (2 K̂₁(q₁)(K̂₁(2 q₁) + K̂₁(q₁))) - 1`
`= (2 cos q₁ + 1 - K̂₁(q₁)) / (2 K̂₁(q₁) (1 + cos q₁))`. -/
theorem stabilityGamma_ndTopHat_pos_eq {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
    let K₁ := kernelFourierCos ndTopHatKernel q₁
    let K₂ := kernelFourierCos ndTopHatKernel (2 * q₁)
    let G := stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
      (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁)
    G = (1 + K₁) * (2 * K₂ + K₁) / (2 * K₁ * (K₂ + K₁)) - 1 ∧
      G = (2 * Real.cos q₁ + 1 - K₁) / (2 * K₁ * (1 + Real.cos q₁)) := by
  intro q₁ γc K₁ K₂ G
  obtain ⟨hq₁_pos, _, hK₁_pos, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hthresh : γc = 1 / (K₁ * Real.sqrt (u₁bar * u₁bar)) :=
    (instabilityThreshold_ndTopHatKernel hL hu₁ hu₁).1
  have hlam : stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁ =
      q₁ ^ 2 * (2 * Real.cos q₁ + 1) / (2 * u₁bar ^ 2 * (1 + Real.cos q₁)) :=
    stuartLandauLambda_ndTopHat_equal_pos_eq hL hu₁
  have hcos := cos_q1_mem_Ioo hL
  have h1c_ne : 1 + Real.cos q₁ ≠ 0 := by linarith [hcos.1]
  have hK₁_ne : K₁ ≠ 0 := hK₁_pos.ne'
  have hu₁_ne : u₁bar ≠ 0 := hu₁.ne'
  have hq₁_ne : q₁ ≠ 0 := hq₁_pos.ne'
  have hsqrt : Real.sqrt (u₁bar * u₁bar) = u₁bar := by rw [← sq]; exact Real.sqrt_sq hu₁.le
  have hmu : zeroModeMu γc u₁bar ndTopHatKernel = 1 + 1 / K₁ := by
    rw [zeroModeMu_def, kernelFourierCos_zero ndTopHatKernel_isSymmetricCompactKernel, mul_one,
      hthresh, hsqrt]
    field_simp
  have hG2 : G = (2 * Real.cos q₁ + 1 - K₁) / (2 * K₁ * (1 + Real.cos q₁)) := by
    dsimp only [G]
    rw [stabilityGamma_def, hlam, hmu, amplitudeEta_def, amplitudeNu_def]
    field_simp
    ring
  have hG1 : G = (1 + K₁) * (2 * K₂ + K₁) / (2 * K₁ * (K₂ + K₁)) - 1 := by
    have hK₂ : K₂ = K₁ * Real.cos q₁ := kernelFourierCos_ndTopHatKernel_two_mul q₁
    rw [hG2, hK₂]
    rw [show 2 * (K₁ * Real.cos q₁) + K₁ = K₁ * (2 * Real.cos q₁ + 1) by ring,
      show K₁ * Real.cos q₁ + K₁ = K₁ * (1 + Real.cos q₁) by ring]
    field_simp
    ring
  exact ⟨hG1, hG2⟩

private theorem cos_lt_taylor4 {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f t := by
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hd : HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := by
      have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hp4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (hp2.div_const 2)).add
          (hp4.div_const 24) using 1
        ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring
    rw [hd.deriv]; linarith [Real.sin_gt_sub_cube ht]
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) hderiv
  have h0 := hmono Set.self_mem_Ici hx.le hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero] at h0
  linarith

private theorem sin_lt_taylor5 {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f t := by
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hd : HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
      have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have hp5 : HasDerivAt (fun s : ℝ ↦ s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
      have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert ((hasDerivAt_id' t).sub (hp3.div_const 6)).add (hp5.div_const 120) using 1
        ring
      convert h1.sub (Real.hasDerivAt_sin t) using 1
    rw [hd.deriv]; linarith [cos_lt_taylor4 ht]
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) hderiv
  have h0 := hmono Set.self_mem_Ici hx.le hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.sin_zero] at h0
  linarith

private theorem gamma_num_strictAntiOn :
    StrictAntiOn (fun q : ℝ ↦ 2 * Real.cos q + 1 - Real.sin q / q)
      (Set.Ioc 0 (2 * Real.pi / 3)) := by
  let f : ℝ → ℝ := fun q ↦ 2 * Real.cos q + 1 - Real.sin q / q
  have hcont : ContinuousOn f (Set.Ioc 0 (2 * Real.pi / 3)) := fun q hq ↦
    (((Real.continuous_cos.continuousAt.const_mul 2).add continuousAt_const).sub
      (Real.continuous_sin.continuousAt.div continuousAt_id hq.1.ne')).continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (2 * Real.pi / 3)) hcont fun q hq ↦ ?_
  rw [interior_Ioc, Set.mem_Ioo] at hq
  have hd : HasDerivAt f (((1 - 2 * q ^ 2) * Real.sin q - q * Real.cos q) / q ^ 2) q := by
    have h1 : HasDerivAt (fun t ↦ 2 * Real.cos t + 1) (-2 * Real.sin q) q := by
      convert ((Real.hasDerivAt_cos q).const_mul 2).add_const 1 using 1; ring
    have h2 : HasDerivAt (fun t ↦ Real.sin t / t)
        ((Real.cos q * q - Real.sin q * 1) / q ^ 2) q :=
      (Real.hasDerivAt_sin q).div (hasDerivAt_id q) hq.1.ne'
    convert h1.sub h2 using 1; field_simp [hq.1.ne']; ring
  rw [hd.deriv]
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (sq_pos_of_pos hq.1)
  rcases le_or_gt q (Real.pi / 2) with hle | hgt
  · rcases lt_or_ge (2 * q ^ 2) 1 with hq2 | hq2
    · have h1m : 0 < 1 - 2 * q ^ 2 := by linarith
      have hsin_lt := Real.sin_lt hq.1
      have hcos_gt := Real.one_sub_sq_div_two_lt_cos hq.1.ne'
      calc (1 - 2 * q ^ 2) * Real.sin q
          < (1 - 2 * q ^ 2) * q := mul_lt_mul_of_pos_left hsin_lt h1m
        _ < (1 - q ^ 2 / 2) * q := by nlinarith [sq_pos_of_pos hq.1]
        _ < Real.cos q * q := mul_lt_mul_of_pos_right hcos_gt hq.1
        _ = q * Real.cos q := mul_comm _ _
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · have hsin_pos : 0 < Real.sin q :=
          Real.sin_pos_of_pos_of_lt_pi hq.1 (hlt.trans (by linarith [Real.pi_pos]))
        have hcos_pos : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - 2 * q ^ 2 ≤ 0) hsin_pos.le,
          mul_pos hq.1 hcos_pos]
      · rw [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero]
        nlinarith [Real.pi_gt_three]
  · have hcos_gt : -(1 / 2) < Real.cos q := by
      rw [← cos_two_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hq.1.le (by nlinarith [Real.pi_pos]) hq.2
    have hsin_gt : 3 / 4 < Real.sin q := by
      have hpi_sub : Real.sin (Real.pi / 3) < Real.sin (Real.pi - q) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [hgt]) (by linarith [hq.2])
      rw [Real.sin_pi_sub, Real.sin_pi_div_three] at hpi_sub
      have hsqrt3 : (3 : ℝ) / 4 < Real.sqrt 3 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith
    have h2q2 : 7 / 2 < 2 * q ^ 2 - 1 := by
      have : (3 : ℝ) / 2 < q := by linarith [Real.pi_gt_three]
      nlinarith
    have hq_cos : -(4 / 3 : ℝ) < q * Real.cos q := by
      have hq_ub : q < 8 / 3 := by linarith [Real.pi_lt_four, hq.2]
      nlinarith
    nlinarith

private theorem gamma_num_at_348_neg :
    2 * Real.cos (2 * Real.pi / (348 / 100 : ℝ)) + 1 -
      Real.sin (2 * Real.pi / (348 / 100 : ℝ)) / (2 * Real.pi / (348 / 100 : ℝ)) < 0 := by
  set q : ℝ := 2 * Real.pi / (348 / 100 : ℝ)
  let t : ℝ := 13 * Real.pi / 174
  have ht_pos : 0 < t := by positivity
  have hq_eq : q = Real.pi / 2 + t := by simp only [q, t]; ring
  have hcos_q : Real.cos q = -Real.sin t := by
    rw [hq_eq, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin_q : Real.sin q = Real.cos t := by
    rw [hq_eq, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have ht_lo : (234716 : ℝ) / 1000000 < t := by dsimp only [t]; linarith [Real.pi_gt_d6]
  have ht_hi : t < (234717 : ℝ) / 1000000 := by dsimp only [t]; linarith [Real.pi_lt_d6]
  have hq_pos : 0 < q := by simp only [q]; positivity
  have hq_hi : q < (1805514 : ℝ) / 1000000 := by simp only [q]; linarith [Real.pi_lt_d6]
  have hsin_lo : (23256 : ℝ) / 100000 < Real.sin t := by
    have hs := Real.sin_gt_sub_cube ht_pos
    have hpow := pow_lt_pow_left₀ ht_hi ht_pos.le (by norm_num : 3 ≠ 0)
    linarith
  have hcos_lo : (97245 : ℝ) / 100000 < Real.cos t := by
    have hc := Real.one_sub_sq_div_two_lt_cos ht_pos.ne'
    have hpow := pow_lt_pow_left₀ ht_hi ht_pos.le (by norm_num : 2 ≠ 0)
    linarith
  rw [hcos_q, hsin_q, sub_neg, lt_div_iff₀ hq_pos]
  nlinarith

private theorem gamma_num_at_349_pos :
    0 < 2 * Real.cos (2 * Real.pi / (349 / 100 : ℝ)) + 1 -
      Real.sin (2 * Real.pi / (349 / 100 : ℝ)) / (2 * Real.pi / (349 / 100 : ℝ)) := by
  set q : ℝ := 2 * Real.pi / (349 / 100 : ℝ)
  let t : ℝ := 51 * Real.pi / 698
  have ht_pos : 0 < t := by positivity
  have hq_eq : q = Real.pi / 2 + t := by simp only [q, t]; ring
  have hcos_q : Real.cos q = -Real.sin t := by
    rw [hq_eq, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin_q : Real.sin q = Real.cos t := by
    rw [hq_eq, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have ht_lo : (229543 : ℝ) / 1000000 < t := by dsimp only [t]; linarith [Real.pi_gt_d6]
  have ht_hi : t < (229544 : ℝ) / 1000000 := by dsimp only [t]; linarith [Real.pi_lt_d6]
  have hq_pos : 0 < q := by simp only [q]; positivity
  have hq_lo : (1800339 : ℝ) / 1000000 < q := by simp only [q]; linarith [Real.pi_gt_d6]
  have hsin_hi : Real.sin t < (22754 : ℝ) / 100000 := by
    have hs := sin_lt_taylor5 ht_pos
    have hpow3 := pow_lt_pow_left₀ ht_lo (by positivity) (by norm_num : 3 ≠ 0)
    have hpow5 := pow_lt_pow_left₀ ht_hi ht_pos.le (by norm_num : 5 ≠ 0)
    linarith
  have hcos_hi : Real.cos t < (97378 : ℝ) / 100000 := by
    have hc := cos_lt_taylor4 ht_pos
    have hpow2 := pow_lt_pow_left₀ ht_lo (by positivity) (by norm_num : 2 ≠ 0)
    have hpow4 := pow_lt_pow_left₀ ht_hi ht_pos.le (by norm_num : 4 ≠ 0)
    linarith
  rw [hcos_q, hsin_q, sub_pos, div_lt_iff₀ hq_pos]
  nlinarith

private theorem gamma_pos_sign_iff {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
    let G := stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
      (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁)
    (0 < G ↔ 0 < 2 * Real.cos q₁ + 1 - Real.sin q₁ / q₁) ∧
      (G < 0 ↔ 2 * Real.cos q₁ + 1 - Real.sin q₁ / q₁ < 0) ∧
      (G = 0 ↔ 2 * Real.cos q₁ + 1 - Real.sin q₁ / q₁ = 0) := by
  intro q₁ γc G
  dsimp only [G, γc, q₁]
  have hG := (stabilityGamma_ndTopHat_pos_eq hL hu₁).2
  obtain ⟨hq₁_pos, _, hK₁_pos, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hK₁_eq : kernelFourierCos ndTopHatKernel (admissibleWavenumber L 1) =
      Real.sin (admissibleWavenumber L 1) / admissibleWavenumber L 1 :=
    kernelFourierCos_ndTopHatKernel_of_ne_zero hq₁_pos.ne'
  have hcos := cos_q1_mem_Ioo hL
  have hden : 0 < 2 * (Real.sin (admissibleWavenumber L 1) / admissibleWavenumber L 1) *
      (1 + Real.cos (admissibleWavenumber L 1)) := by
    have h1c : 0 < 1 + Real.cos (admissibleWavenumber L 1) := by linarith [hcos.1]
    have hK : 0 < Real.sin (admissibleWavenumber L 1) / admissibleWavenumber L 1 :=
      hK₁_eq ▸ hK₁_pos
    positivity
  rw [hG, hK₁_eq]
  exact ⟨div_pos_iff_of_pos_right hden, div_neg_iff.trans
    ⟨fun h ↦ h.elim (fun h1 ↦ absurd hden h1.2.not_gt) (fun h2 ↦ h2.1),
      fun h ↦ Or.inr ⟨h, hden⟩⟩,
    div_eq_zero_iff.trans ⟨fun h ↦ h.elim id fun hd ↦ absurd hd hden.ne', fun h ↦ Or.inl h⟩⟩

/-- Existence and uniqueness of the critical domain length `L_* ∈ (3.48, 3.49)` for
`γ > 0`, `ū₁ = ū₂ > 0`: `Γ⁺(L_*) = 0`, `Γ⁺ < 0` on `(3, L_*)`, and `Γ⁺ > 0` on `(L_*, ∞)`. -/
theorem exists_root_stabilityGamma_ndTopHat_pos {u₁bar : ℝ} (hu₁ : 0 < u₁bar) :
    ∃ Lstar ∈ Set.Ioo (348 / 100 : ℝ) (349 / 100),
      let q₁ := admissibleWavenumber Lstar 1
      let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
      stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
        (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁) = 0 ∧
      (∀ L ∈ Set.Ioo 3 Lstar,
        stabilityGamma (stuartLandauLambda
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
          (zeroModeMu
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar ndTopHatKernel)
          (amplitudeEta u₁bar) (amplitudeNu u₁bar (admissibleWavenumber L 1)) < 0) ∧
      (∀ L : ℝ, Lstar < L →
        0 < stabilityGamma (stuartLandauLambda
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
          (zeroModeMu
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar ndTopHatKernel)
          (amplitudeEta u₁bar) (amplitudeNu u₁bar (admissibleWavenumber L 1))) := by
  let g : ℝ → ℝ := fun q ↦ 2 * Real.cos q + 1 - Real.sin q / q
  let h : ℝ → ℝ := fun L ↦ g (2 * Real.pi / L)
  have hcont : ContinuousOn h (Set.Icc (348 / 100 : ℝ) (349 / 100)) := fun L hL ↦ by
    have hL0 : L ≠ 0 := by linarith [hL.1]
    have hq0 : 2 * Real.pi / L ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL0
    exact ((((Real.continuous_cos.continuousAt.const_mul 2).add continuousAt_const).sub
      (Real.continuous_sin.continuousAt.div continuousAt_id hq0)).comp
      (continuousAt_const.div continuousAt_id hL0)).continuousWithinAt
  obtain ⟨Lstar, hLstar_mem, hLstar_eq⟩ := intermediate_value_Icc
    (by norm_num : (348 / 100 : ℝ) ≤ 349 / 100) hcont
    ⟨gamma_num_at_348_neg.le, gamma_num_at_349_pos.le⟩
  have hLstar_Ioo : Lstar ∈ Set.Ioo (348 / 100 : ℝ) (349 / 100) := by
    refine ⟨lt_of_le_of_ne hLstar_mem.1 fun heq ↦ ?_, lt_of_le_of_ne hLstar_mem.2 fun heq ↦ ?_⟩
    · have hz : h (348 / 100) = 0 := heq ▸ hLstar_eq
      dsimp only [h, g] at hz; linarith [gamma_num_at_348_neg]
    · have hz : h (349 / 100) = 0 := heq ▸ hLstar_eq
      dsimp only [h, g] at hz; linarith [gamma_num_at_349_pos]
  have hLstar_gt2 : 2 < Lstar := by linarith [hLstar_Ioo.1]
  have hq_simp : ∀ L : ℝ, admissibleWavenumber L 1 = 2 * Real.pi / L := fun L ↦ by
    simp [admissibleWavenumber_def]
  have hq_mem : ∀ {L : ℝ}, 3 ≤ L → 2 * Real.pi / L ∈ Set.Ioc 0 (2 * Real.pi / 3) := fun hL3 ↦
    ⟨div_pos (mul_pos two_pos Real.pi_pos) (by linarith),
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hL3⟩
  have hqstar_mem := hq_mem (by linarith [hLstar_Ioo.1])
  refine ⟨Lstar, hLstar_Ioo, ?_, ?_, ?_⟩
  · exact ((gamma_pos_sign_iff hLstar_gt2 hu₁).2.2).mpr (by rw [hq_simp]; exact hLstar_eq)
  · intro L hL
    have hL2 : 2 < L := by linarith [hL.1]
    have hq_lt : 2 * Real.pi / Lstar < 2 * Real.pi / L :=
      div_lt_div_of_pos_left (mul_pos two_pos Real.pi_pos) (by linarith) hL.2
    have hg_neg : g (2 * Real.pi / L) < 0 :=
      (gamma_num_strictAntiOn hqstar_mem (hq_mem hL.1.le) hq_lt).trans_eq hLstar_eq
    exact ((gamma_pos_sign_iff hL2 hu₁).2.1).mpr (by rw [hq_simp]; exact hg_neg)
  · intro L hL
    have hL2 : 2 < L := by linarith [hLstar_gt2]
    have hq_lt : 2 * Real.pi / L < 2 * Real.pi / Lstar :=
      div_lt_div_of_pos_left (mul_pos two_pos Real.pi_pos) (by linarith) hL
    have hg_pos : 0 < g (2 * Real.pi / L) :=
      hLstar_eq.symm.trans_lt (gamma_num_strictAntiOn (hq_mem (by linarith [hLstar_Ioo.1]))
        hqstar_mem hq_lt)
    exact ((gamma_pos_sign_iff hL2 hu₁).1).mpr (by rw [hq_simp]; exact hg_pos)

/-- For `γ > 0`, `ū₁ = ū₂ > 0`, and `L ∈ (3, 3.48]`, `Γ⁺ < 0` (unstable small-amplitude
patterns). -/
theorem stabilityGamma_ndTopHat_pos_neg_of_mem_Ioc {L u₁bar : ℝ}
    (hL : L ∈ Set.Ioc 3 (348 / 100 : ℝ)) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
    stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
      (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁) < 0 := by
  obtain ⟨Lstar, hLstar_mem, _, hneg, _⟩ := exists_root_stabilityGamma_ndTopHat_pos hu₁
  exact hneg L ⟨hL.1, lt_of_le_of_lt hL.2 hLstar_mem.1⟩

/-- For `γ > 0`, `ū₁ = ū₂ > 0`, and `L ≥ 3.49` (in particular for all `L > 3.5`), `Γ⁺ > 0`
(stable small-amplitude patterns). -/
theorem stabilityGamma_ndTopHat_pos_pos_of_le {L u₁bar : ℝ}
    (hL : (349 / 100 : ℝ) ≤ L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
    0 < stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
      (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁) := by
  obtain ⟨Lstar, hLstar_mem, _, _, hpos⟩ := exists_root_stabilityGamma_ndTopHat_pos hu₁
  exact hpos L (lt_of_lt_of_le hLstar_mem.2 hL)

/-- Exact formula for `Γ` in the equal-density mutual-attraction regime (`γ < 0`, `ū₁ = ū₂ > 0`):
`Γ⁻ = -(1 - K̂₁(q₁))(K̂₁(q₁) - 2 K̂₁(2 q₁)) / (2 K̂₁(q₁)(K̂₁(q₁) - K̂₁(2 q₁))) - 1`
`= -(1 - K̂₁(q₁))(1 - 2 cos q₁) / (2 K̂₁(q₁)(1 - cos q₁)) - 1`. -/
theorem stabilityGamma_ndTopHat_neg_eq {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁bar u₁bar ndTopHatKernel q₁
    let K₁ := kernelFourierCos ndTopHatKernel q₁
    let K₂ := kernelFourierCos ndTopHatKernel (2 * q₁)
    let G := stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
      (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁)
    G = -((1 - K₁) * (K₁ - 2 * K₂)) / (2 * K₁ * (K₁ - K₂)) - 1 ∧
      G = -((1 - K₁) * (1 - 2 * Real.cos q₁)) / (2 * K₁ * (1 - Real.cos q₁)) - 1 := by
  intro q₁ γc K₁ K₂ G
  obtain ⟨hq₁_pos, _, hK₁_pos, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hthresh : γc = -(1 / (K₁ * Real.sqrt (u₁bar * u₁bar))) :=
    (instabilityThreshold_ndTopHatKernel hL hu₁ hu₁).2.1
  have hlam : stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁ =
      q₁ ^ 2 * (1 - 2 * Real.cos q₁) / (2 * u₁bar ^ 2 * (1 - Real.cos q₁)) :=
    stuartLandauLambda_ndTopHat_equal_neg_eq hL hu₁
  have hcos := cos_q1_mem_Ioo hL
  have h1c_ne : 1 - Real.cos q₁ ≠ 0 := by linarith [hcos.2]
  have hK₁_ne : K₁ ≠ 0 := hK₁_pos.ne'
  have hu₁_ne : u₁bar ≠ 0 := hu₁.ne'
  have hq₁_ne : q₁ ≠ 0 := hq₁_pos.ne'
  have hsqrt : Real.sqrt (u₁bar * u₁bar) = u₁bar := by rw [← sq]; exact Real.sqrt_sq hu₁.le
  have hmu : zeroModeMu γc u₁bar ndTopHatKernel = -((1 - K₁) / K₁) := by
    rw [zeroModeMu_def, kernelFourierCos_zero ndTopHatKernel_isSymmetricCompactKernel, mul_one,
      hthresh, hsqrt]
    field_simp
    ring
  have hG2 : G = -((1 - K₁) * (1 - 2 * Real.cos q₁)) / (2 * K₁ * (1 - Real.cos q₁)) - 1 := by
    dsimp only [G]
    rw [stabilityGamma_def, hlam, hmu, amplitudeEta_def, amplitudeNu_def]
    field_simp
  have hG1 : G = -((1 - K₁) * (K₁ - 2 * K₂)) / (2 * K₁ * (K₁ - K₂)) - 1 := by
    have hK₂ : K₂ = K₁ * Real.cos q₁ := kernelFourierCos_ndTopHatKernel_two_mul q₁
    rw [hG2, hK₂]
    rw [show K₁ - 2 * (K₁ * Real.cos q₁) = K₁ * (1 - 2 * Real.cos q₁) by ring,
      show K₁ - K₁ * Real.cos q₁ = K₁ * (1 - Real.cos q₁) by ring]
    field_simp
  exact ⟨hG1, hG2⟩

/-- In the equal-density mutual-attraction regime (`γ < 0`, `ū₁ = ū₂ > 0`), `Γ⁻ < 0` for
every domain length `L > 2`. -/
theorem stabilityGamma_ndTopHat_neg_lt_zero {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁bar u₁bar ndTopHatKernel q₁
    stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
      (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁) < 0 := by
  intro q₁ γc
  dsimp only [q₁, γc]
  have hG := (stabilityGamma_ndTopHat_neg_eq hL hu₁).2
  obtain ⟨hq₁_pos, hq₁_lt, hK₁_pos, hK₁_lt⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hcos := cos_q1_mem_Ioo hL
  set q := admissibleWavenumber L 1
  set K₁ := kernelFourierCos ndTopHatKernel q
  have h1c_pos : 0 < 1 - Real.cos q := by linarith [hcos.2]
  have hden_pos : 0 < 2 * K₁ * (1 - Real.cos q) := by positivity
  rw [hG, sub_lt_zero, div_lt_one hden_pos]
  rcases le_or_gt (Real.cos q) (1 / 2) with hcos_le | hcos_gt
  · have hnonneg : 0 ≤ (1 - K₁) * (1 - 2 * Real.cos q) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have hq_lt_pi3 : q < Real.pi / 3 := by
      by_contra hge; push Not at hge
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hq₁_lt.le hge
      rw [Real.cos_pi_div_three] at hle; linarith
    have hq_lt_105 : q < 105 / 100 := by linarith [Real.pi_lt_d2]
    have hq_sq : q ^ 2 < 11025 / 10000 := by nlinarith
    have hK₁_eq : K₁ = Real.sin q / q := kernelFourierCos_ndTopHatKernel_of_ne_zero hq₁_pos.ne'
    have hsin_gt := Real.sin_gt_sub_cube hq₁_pos
    have hK₁_gt : (8 / 10 : ℝ) < K₁ := by
      rw [hK₁_eq, lt_div_iff₀ hq₁_pos]
      have hq3 : q ^ 3 < 11025 / 10000 * q := by nlinarith
      linarith
    have h1mK_lt : 1 - K₁ < q ^ 2 / 6 := by
      rw [hK₁_eq, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add']
      have hq_ne : q ≠ 0 := hq₁_pos.ne'
      calc 1 - q ^ 2 / 6 = (q - q ^ 3 / 6) / q := by field_simp
        _ < Real.sin q / q := div_lt_div_of_pos_right hsin_gt hq₁_pos
    have h1mc_gt : 44 / 100 * q ^ 2 < 1 - Real.cos q := by
      have hc := cos_lt_taylor4 hq₁_pos
      have hq4 : q ^ 4 < 11025 / 10000 * q ^ 2 := by nlinarith [sq_pos_of_pos hq₁_pos]
      linarith
    have h2c_1 : 0 < 2 * Real.cos q - 1 := by linarith
    have h2c_1_lt : 2 * Real.cos q - 1 < 1 := by linarith [hcos.2]
    have hlhs : (1 - K₁) * (2 * Real.cos q - 1) < q ^ 2 / 6 := by
      nlinarith [sq_pos_of_pos hq₁_pos]
    have hrhs : 7 / 10 * q ^ 2 < 2 * K₁ * (1 - Real.cos q) := by
      nlinarith [sq_pos_of_pos hq₁_pos]
    nlinarith [sq_pos_of_pos hq₁_pos]

/-! ### 4. Unequal-Density (`ū₁ ≠ ū₂`) Sign-Regime Theorems -/

private theorem ratio_add_inv_gt_two {u₁bar u₂bar : ℝ} (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar)
    (hne : u₁bar ≠ u₂bar) :
    2 < Real.sqrt (u₂bar / u₁bar) + (Real.sqrt (u₂bar / u₁bar))⁻¹ := by
  set r : ℝ := Real.sqrt (u₂bar / u₁bar)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hu₂ hu₁)
  have hr_ne1 : r ≠ 1 := fun h1 ↦ by
    have hsq : r ^ 2 = 1 := by rw [h1, one_pow]
    rw [Real.sq_sqrt (div_pos hu₂ hu₁).le, div_eq_one_iff_eq hu₁.ne'] at hsq
    exact hne hsq.symm
  have hsq : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr_ne1)
  have heq : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by field_simp [hr_pos.ne']; ring
  linarith [div_pos hsq hr_pos]

private theorem unequal_lambda_pos_factor {a c : ℝ} (ha : 2 < a) :
    let disc := Real.sqrt (1 + 2 * a ^ 2)
    let cp := (1 + disc) / (2 * a)
    let cm := (1 - disc) / (2 * a)
    2 * c + a * (1 - 2 * c ^ 2) = -2 * a * (c - cp) * (c - cm) ∧
      -(Real.sqrt 2 / 2) < cm ∧ cm < -(1 / 2) ∧ Real.sqrt 2 / 2 < cp ∧ cp < 1 := by
  intro disc cp cm
  have ha0 : 0 < a := by linarith
  have hdisc_pos : 0 < disc := Real.sqrt_pos.mpr (by positivity)
  have hdisc_sq : disc ^ 2 = 1 + 2 * a ^ 2 := Real.sq_sqrt (by positivity)
  have hfac : 2 * c + a * (1 - 2 * c ^ 2) = -2 * a * (c - cp) * (c - cm) := by
    dsimp only [cp, cm]; field_simp [ha0.ne']; nlinarith [hdisc_sq]
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdisc_gt : Real.sqrt 2 * a < disc :=
    lt_of_pow_lt_pow_left₀ 2 hdisc_pos.le (by nlinarith [hdisc_sq, hsqrt2_sq])
  have hdisc_lt1 : disc < 2 * a - 1 :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith [hdisc_sq])
  have hdisc_gt2 : a + 1 < disc :=
    lt_of_pow_lt_pow_left₀ 2 hdisc_pos.le (by nlinarith [hdisc_sq])
  have hdisc_lt2 : disc < 1 + Real.sqrt 2 * a := by
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by nlinarith [hdisc_sq, hsqrt2_sq, mul_pos hpos2 ha0])
  refine ⟨hfac, ?_, ?_, ?_, ?_⟩
  · dsimp only [cm]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  · dsimp only [cm]; rw [div_lt_iff₀ (by positivity)]; linarith
  · dsimp only [cp]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  · dsimp only [cp]; rw [div_lt_one (by positivity)]; linarith

private theorem exists_L_cos_eq_of_mem_Ioo {lo hi y : ℝ} (hlo : 2 ≤ lo) (hlo_lt : lo < hi)
    (hy_lo : Real.cos (2 * Real.pi / lo) < y) (hy_hi : y < Real.cos (2 * Real.pi / hi)) :
    ∃ L ∈ Set.Ioo lo hi, Real.cos (2 * Real.pi / L) = y := by
  have hcont : ContinuousOn (fun L ↦ Real.cos (2 * Real.pi / L)) (Set.Icc lo hi) := fun L hL ↦
    (Real.continuous_cos.continuousAt.comp
      (continuousAt_const.div continuousAt_id (by dsimp; linarith [hlo, hL.1]))).continuousWithinAt
  obtain ⟨L, hL_mem, hL_eq⟩ := intermediate_value_Icc hlo_lt.le hcont ⟨hy_lo.le, hy_hi.le⟩
  dsimp only at hL_eq
  refine ⟨L, ⟨lt_of_le_of_ne hL_mem.1 ?_, lt_of_le_of_ne hL_mem.2 ?_⟩, hL_eq⟩
  · intro heq; rw [heq] at hy_lo; exact hy_lo.ne hL_eq
  · intro heq; rw [← heq] at hy_hi; exact hy_hi.ne' hL_eq

private theorem neg_two_mul_quad_neg_of_lt {a r₁ r₂ c : ℝ} (ha : 0 < a) (hr : r₁ < r₂)
    (hc : c < r₁) : -2 * a * (c - r₁) * (c - r₂) < 0 := by
  have h1 : c - r₁ < 0 := sub_neg.mpr hc
  have h2 : c - r₂ < 0 := sub_neg.mpr (hc.trans hr)
  calc -2 * a * (c - r₁) * (c - r₂) = (-2 * a) * ((c - r₁) * (c - r₂)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg h1 h2)

private theorem neg_two_mul_quad_pos_of_mem {a r₁ r₂ c : ℝ} (ha : 0 < a) (hc₁ : r₁ < c)
    (hc₂ : c < r₂) : 0 < -2 * a * (c - r₁) * (c - r₂) := by
  calc 0 < (-2 * a) * ((c - r₁) * (c - r₂)) :=
        mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (sub_pos.mpr hc₁)
          (sub_neg.mpr hc₂))
    _ = -2 * a * (c - r₁) * (c - r₂) := by ring

private theorem neg_two_mul_quad_neg_of_gt {a r₁ r₂ c : ℝ} (ha : 0 < a) (hr : r₁ < r₂)
    (hc : r₂ < c) : -2 * a * (c - r₁) * (c - r₂) < 0 := by
  have h1 : 0 < c - r₁ := sub_pos.mpr (hr.trans hc)
  have h2 : 0 < c - r₂ := sub_pos.mpr hc
  calc -2 * a * (c - r₁) * (c - r₂) = (-2 * a) * ((c - r₁) * (c - r₂)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (by linarith) (mul_pos h1 h2)

private theorem quad_lambda_regime {u₁bar r a r₁ r₂ L₁ L₂ : ℝ} {lam : ℝ → ℝ}
    (hu₁ : 0 < u₁bar) (hr_pos : 0 < r) (ha : 0 < a) (hr : r₁ < r₂)
    (hL₁_gt2 : 2 < L₁) (hL₂_gt2 : 2 < L₂)
    (hL₁_eq : Real.cos (2 * Real.pi / L₁) = r₁) (hL₂_eq : Real.cos (2 * Real.pi / L₂) = r₂)
    (hlam_eq : ∀ {L : ℝ}, 2 < L → lam L =
      (admissibleWavenumber L 1) ^ 2 *
        (-2 * a * (Real.cos (admissibleWavenumber L 1) - r₁) *
          (Real.cos (admissibleWavenumber L 1) - r₂)) /
        (4 * u₁bar ^ 2 * r * Real.sin (admissibleWavenumber L 1) ^ 2)) :
    lam L₁ = 0 ∧ lam L₂ = 0 ∧
      (∀ L ∈ Set.Ioo 2 L₁, lam L < 0) ∧
      (∀ L ∈ Set.Ioo L₁ L₂, 0 < lam L) ∧
      (∀ L : ℝ, L₂ < L → lam L < 0) := by
  have hq_simp : ∀ L : ℝ, admissibleWavenumber L 1 = 2 * Real.pi / L := fun L ↦ by
    simp [admissibleWavenumber_def]
  have hden : ∀ {L : ℝ}, 2 < L →
      0 < 4 * u₁bar ^ 2 * r * Real.sin (admissibleWavenumber L 1) ^ 2 := fun {L} hL ↦ by
    have hqL := admissibleWavenumber_one_mem_Ioo hL
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hqL.1 hqL.2
    positivity
  refine ⟨?_, ?_, fun L hL ↦ ?_, fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · rw [hlam_eq hL₁_gt2, hq_simp, hL₁_eq]; ring
  · rw [hlam_eq hL₂_gt2, hq_simp, hL₂_eq]; ring
  · rw [hlam_eq hL.1]
    have hqL := admissibleWavenumber_one_mem_Ioo hL.1
    have hc_lt : Real.cos (admissibleWavenumber L 1) < r₁ := by
      rw [← hL₁_eq, ← hq_simp L₁]; exact cos_q1_lt_of_lt hL.1 hL.2
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hqL.1) (neg_two_mul_quad_neg_of_lt ha hr hc_lt))
      (hden hL.1)
  · have hL2 : 2 < L := by linarith [hL.1, hL₁_gt2]
    rw [hlam_eq hL2]
    have hqL := admissibleWavenumber_one_mem_Ioo hL2
    have hc_gt : r₁ < Real.cos (admissibleWavenumber L 1) := by
      rw [← hL₁_eq, ← hq_simp L₁]; exact cos_q1_lt_of_lt hL₁_gt2 hL.1
    have hc_lt : Real.cos (admissibleWavenumber L 1) < r₂ := by
      rw [← hL₂_eq, ← hq_simp L₂]; exact cos_q1_lt_of_lt hL2 hL.2
    exact div_pos (mul_pos (sq_pos_of_pos hqL.1) (neg_two_mul_quad_pos_of_mem ha hc_gt hc_lt))
      (hden hL2)
  · have hL2 : 2 < L := by linarith [hL₂_gt2]
    rw [hlam_eq hL2]
    have hqL := admissibleWavenumber_one_mem_Ioo hL2
    have hc_gt : r₂ < Real.cos (admissibleWavenumber L 1) := by
      rw [← hL₂_eq, ← hq_simp L₂]; exact cos_q1_lt_of_lt hL₂_gt2 hL
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hqL.1) (neg_two_mul_quad_neg_of_gt ha hr hc_gt))
      (hden hL2)

/-- Complete unequal-density sign-regime theorem for `γ > 0`: there exist exact transition
lengths `L₁ ∈ (8 / 3, 3)` and `L₂ > 8` such that `Λ⁺(L₁) = Λ⁺(L₂) = 0`, `Λ⁺ < 0` on `(2, L₁)`,
`Λ⁺ > 0` on `(L₁, L₂)`, and `Λ⁺ < 0` on `(L₂, ∞)`. -/
theorem exists_roots_stuartLandauLambda_ndTopHat_pos_unequal {u₁bar u₂bar : ℝ}
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) (hne : u₁bar ≠ u₂bar) :
    ∃ L₁ ∈ Set.Ioo (8 / 3 : ℝ) 3, ∃ L₂ > (8 : ℝ),
      let lam : ℝ → ℝ := fun L ↦ stuartLandauLambda
        (instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
        u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1)
      lam L₁ = 0 ∧ lam L₂ = 0 ∧
      (∀ L ∈ Set.Ioo 2 L₁, lam L < 0) ∧
      (∀ L ∈ Set.Ioo L₁ L₂, 0 < lam L) ∧
      (∀ L : ℝ, L₂ < L → lam L < 0) := by
  set r := Real.sqrt (u₂bar / u₁bar)
  set a := r + r⁻¹
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hu₂ hu₁)
  have ha_gt : 2 < a := ratio_add_inv_gt_two hu₁ hu₂ hne
  obtain ⟨_, hcm_lo, hcm_hi, hcp_lo, hcp_hi⟩ := unequal_lambda_pos_factor (c := 0) ha_gt
  set disc := Real.sqrt (1 + 2 * a ^ 2)
  set cp := (1 + disc) / (2 * a)
  set cm := (1 - disc) / (2 * a)
  have hcm_lo' : Real.cos (2 * Real.pi / (8 / 3 : ℝ)) < cm := by
    rw [show 2 * Real.pi / (8 / 3 : ℝ) = 3 * Real.pi / 4 by ring, cos_three_pi_div_four]
    exact hcm_lo
  have hcm_hi' : cm < Real.cos (2 * Real.pi / 3) := by rw [cos_two_pi_div_three]; exact hcm_hi
  obtain ⟨L₁, hL₁_Ioo, hL₁_eq⟩ :=
    exists_L_cos_eq_of_mem_Ioo (by norm_num) (by norm_num) hcm_lo' hcm_hi'
  set δ := 1 - cp
  have hδ_pos : 0 < δ := by linarith
  set Lhi := max 9 (2 * Real.pi / Real.sqrt δ)
  have hLhi_gt8 : 8 < Lhi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hqhi_pos : 0 < 2 * Real.pi / Lhi := by positivity
  have hqhi_le : 2 * Real.pi / Lhi ≤ Real.sqrt δ := by
    rw [div_le_iff₀ (by linarith)]
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    calc 2 * Real.pi = (2 * Real.pi / Real.sqrt δ) * Real.sqrt δ := by field_simp
      _ ≤ Lhi * Real.sqrt δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsqrt_pos.le
      _ = Real.sqrt δ * Lhi := mul_comm _ _
  have hcos_hi : cp < Real.cos (2 * Real.pi / Lhi) := by
    have hlt := Real.one_sub_sq_div_two_lt_cos hqhi_pos.ne'
    have hsq : (2 * Real.pi / Lhi) ^ 2 ≤ δ :=
      (pow_le_pow_left₀ hqhi_pos.le hqhi_le 2).trans_eq (Real.sq_sqrt hδ_pos.le)
    linarith
  have hcp_lo' : Real.cos (2 * Real.pi / 8) < cp := by
    rw [show 2 * Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four]; exact hcp_lo
  obtain ⟨L₂, hL₂_Ioo, hL₂_eq⟩ := exists_L_cos_eq_of_mem_Ioo (by norm_num) hLhi_gt8 hcp_lo' hcos_hi
  have hlam_eq : ∀ {L : ℝ}, 2 < L → stuartLandauLambda
      (instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
      u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1) =
      (admissibleWavenumber L 1) ^ 2 *
        (-2 * a * (Real.cos (admissibleWavenumber L 1) - cm) *
          (Real.cos (admissibleWavenumber L 1) - cp)) /
        (4 * u₁bar ^ 2 * r * Real.sin (admissibleWavenumber L 1) ^ 2) := fun {L} hL ↦ by
    have h := stuartLandauLambda_ndTopHat_plus_eq hL hu₁ hu₂
    rw [h, (unequal_lambda_pos_factor (c := Real.cos (admissibleWavenumber L 1)) ha_gt).1]
    ring
  have hcm_lt_cp : cm < cp := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  exact ⟨L₁, hL₁_Ioo, L₂, hL₂_Ioo.1, quad_lambda_regime hu₁ hr_pos (by linarith) hcm_lt_cp
    (by linarith [hL₁_Ioo.1]) (by linarith [hL₂_Ioo.1]) hL₁_eq hL₂_eq hlam_eq⟩

/-- For `γ > 0`, `Λ < 0` for all `L ∈ (2, 8 / 3]` (subcritical, unequal or equal densities). -/
theorem stuartLandauLambda_ndTopHat_pos_unequal_neg_of_le {L u₁bar u₂bar : ℝ}
    (hL : 2 < L) (hL_ub : L ≤ 8 / 3) (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel q₁
    stuartLandauLambda γc u₁bar u₂bar ndTopHatKernel q₁ < 0 := by
  by_cases hne : u₁bar = u₂bar
  · subst hne; exact (stuartLandauLambda_ndTopHat_equal_pos_signs hL hu₁).1 (by linarith)
  · obtain ⟨L₁, hL₁, _, _, _, _, hneg, _, _⟩ :=
      exists_roots_stuartLandauLambda_ndTopHat_pos_unequal hu₁ hu₂ hne
    exact hneg L ⟨hL, lt_of_le_of_lt hL_ub hL₁.1⟩

/-- For `γ > 0` and unequal densities `ū₁ ≠ ū₂`, `Λ > 0` for all `L ∈ [3, 8]` (supercritical,
including at `L = 3`). -/
theorem stuartLandauLambda_ndTopHat_pos_unequal_pos_of_mem_Icc {L u₁bar u₂bar : ℝ}
    (hL : L ∈ Set.Icc 3 8) (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) (hne : u₁bar ≠ u₂bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel q₁
    0 < stuartLandauLambda γc u₁bar u₂bar ndTopHatKernel q₁ := by
  obtain ⟨L₁, hL₁, L₂, hL₂, _, _, _, hpos, _⟩ :=
    exists_roots_stuartLandauLambda_ndTopHat_pos_unequal hu₁ hu₂ hne
  exact hpos L ⟨lt_of_lt_of_le hL₁.2 hL.1, lt_of_le_of_lt hL.2 hL₂⟩

/-- For `γ > 0` and unequal densities `ū₁ ≠ ū₂`, `Λ < 0` for all sufficiently large `L > 8`. -/
theorem exists_threshold_stuartLandauLambda_ndTopHat_pos_unequal_high {u₁bar u₂bar : ℝ}
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) (hne : u₁bar ≠ u₂bar) :
    ∃ L₂ > (8 : ℝ), ∀ L ≥ L₂,
      stuartLandauLambda
        (instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
        u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1) < 0 := by
  obtain ⟨_, _, L_root, hgt8, _, _, _, _, hneg⟩ :=
    exists_roots_stuartLandauLambda_ndTopHat_pos_unequal hu₁ hu₂ hne
  exact ⟨L_root + 1, by linarith, fun L hL ↦ hneg L (by linarith)⟩

/-- Complete unequal-density sign-regime theorem for `γ < 0`: there exist exact transition
lengths `L₁⁻ ∈ (2, 8 / 3)` and `L₂⁻ ∈ (6, 8)` such that `Λ⁻(L₁⁻) = Λ⁻(L₂⁻) = 0`, `Λ⁻ < 0` on
`(2, L₁⁻)`, `Λ⁻ > 0` on `(L₁⁻, L₂⁻)`, and `Λ⁻ < 0` on `(L₂⁻, ∞)`. -/
theorem exists_roots_stuartLandauLambda_ndTopHat_neg_unequal {u₁bar u₂bar : ℝ}
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) (hne : u₁bar ≠ u₂bar) :
    ∃ L₁ ∈ Set.Ioo 2 (8 / 3 : ℝ), ∃ L₂ ∈ Set.Ioo (6 : ℝ) 8,
      let lam : ℝ → ℝ := fun L ↦ stuartLandauLambda
        (instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
        u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1)
      lam L₁ = 0 ∧ lam L₂ = 0 ∧
      (∀ L ∈ Set.Ioo 2 L₁, lam L < 0) ∧
      (∀ L ∈ Set.Ioo L₁ L₂, 0 < lam L) ∧
      (∀ L : ℝ, L₂ < L → lam L < 0) := by
  set r := Real.sqrt (u₂bar / u₁bar)
  set a := r + r⁻¹
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hu₂ hu₁)
  have ha_gt : 2 < a := ratio_add_inv_gt_two hu₁ hu₂ hne
  obtain ⟨_, hcm_lo, hcm_hi, hcp_lo, hcp_hi⟩ := unequal_lambda_pos_factor (c := 0) ha_gt
  set disc := Real.sqrt (1 + 2 * a ^ 2)
  set cp := (1 + disc) / (2 * a)
  set cm := (1 - disc) / (2 * a)
  have hncp_lo : Real.cos (2 * Real.pi / 2) < -cp := by
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]; linarith
  have hncp_hi : -cp < Real.cos (2 * Real.pi / (8 / 3 : ℝ)) := by
    rw [show 2 * Real.pi / (8 / 3 : ℝ) = 3 * Real.pi / 4 by ring, cos_three_pi_div_four]
    linarith
  obtain ⟨L₁, hL₁_Ioo, hL₁_eq⟩ :=
    exists_L_cos_eq_of_mem_Ioo le_rfl (by norm_num) hncp_lo hncp_hi
  have hncm_lo : Real.cos (2 * Real.pi / 6) < -cm := by
    rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]; linarith
  have hncm_hi : -cm < Real.cos (2 * Real.pi / 8) := by
    rw [show 2 * Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four]; linarith
  obtain ⟨L₂, hL₂_Ioo, hL₂_eq⟩ :=
    exists_L_cos_eq_of_mem_Ioo (by norm_num) (by norm_num) hncm_lo hncm_hi
  have hlam_eq : ∀ {L : ℝ}, 2 < L → stuartLandauLambda
      (instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
      u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1) =
      (admissibleWavenumber L 1) ^ 2 *
        (-2 * a * (Real.cos (admissibleWavenumber L 1) - (-cp)) *
          (Real.cos (admissibleWavenumber L 1) - (-cm))) /
        (4 * u₁bar ^ 2 * r * Real.sin (admissibleWavenumber L 1) ^ 2) := fun {L} hL ↦ by
    have h := stuartLandauLambda_ndTopHat_minus_eq hL hu₁ hu₂
    have hfac := (unequal_lambda_pos_factor (c := -Real.cos (admissibleWavenumber L 1)) ha_gt).1
    rw [h]; congr 2
    linarith [show 2 * (-Real.cos (admissibleWavenumber L 1)) +
        a * (1 - 2 * (-Real.cos (admissibleWavenumber L 1)) ^ 2) =
        -2 * Real.cos (admissibleWavenumber L 1) +
          (r + r⁻¹) * (1 - 2 * Real.cos (admissibleWavenumber L 1) ^ 2) by ring,
      show -2 * a * (-Real.cos (admissibleWavenumber L 1) - cp) *
        (-Real.cos (admissibleWavenumber L 1) - cm) =
        -2 * a * (Real.cos (admissibleWavenumber L 1) - (-cp)) *
          (Real.cos (admissibleWavenumber L 1) - (-cm)) by ring]
  have hncp_lt_ncm : -cp < -cm := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  exact ⟨L₁, hL₁_Ioo, L₂, hL₂_Ioo, quad_lambda_regime hu₁ hr_pos (by linarith) hncp_lt_ncm
    hL₁_Ioo.1 (by linarith [hL₂_Ioo.1]) hL₁_eq hL₂_eq hlam_eq⟩

/-- For `γ < 0` and unequal densities `ū₁ ≠ ū₂`, `Λ > 0` for all `L ∈ [8 / 3, 6]`
(supercritical). -/
theorem stuartLandauLambda_ndTopHat_neg_unequal_pos_of_mem_Icc {L u₁bar u₂bar : ℝ}
    (hL : L ∈ Set.Icc (8 / 3 : ℝ) 6) (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) (hne : u₁bar ≠ u₂bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel q₁
    0 < stuartLandauLambda γc u₁bar u₂bar ndTopHatKernel q₁ := by
  obtain ⟨L₁, hL₁, L₂, hL₂, _, _, _, hpos, _⟩ :=
    exists_roots_stuartLandauLambda_ndTopHat_neg_unequal hu₁ hu₂ hne
  exact hpos L ⟨lt_of_lt_of_le hL₁.2 hL.1, lt_of_le_of_lt hL.2 hL₂.1⟩

/-- For `γ < 0`, `Λ < 0` for all `L ≥ 8` (subcritical, unequal or equal densities). -/
theorem stuartLandauLambda_ndTopHat_neg_unequal_neg_of_le {L u₁bar u₂bar : ℝ}
    (hL : 8 ≤ L) (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁bar u₂bar ndTopHatKernel q₁
    stuartLandauLambda γc u₁bar u₂bar ndTopHatKernel q₁ < 0 := by
  by_cases hne : u₁bar = u₂bar
  · subst hne
    exact (stuartLandauLambda_ndTopHat_equal_neg_signs (by linarith) hu₁).2.2 (by linarith)
  · obtain ⟨_, _, L₂, hL₂, _, _, _, _, hneg⟩ :=
      exists_roots_stuartLandauLambda_ndTopHat_neg_unequal hu₁ hu₂ hne
    exact hneg L (lt_of_lt_of_le hL₂.2 hL)

/-! ### 5. Numerical Benchmark Regime Verifications (Figures 4–8) -/

/-- Unequal-density mutual-avoidance benchmark (`γ > 0`, `ū₁ = 0.1`, `ū₂ = 10`, Figure 4):
subcritical at `L = 2.7` and `L = 15`, supercritical at `L = 5`. -/
theorem benchmark_unequal_pos_regimes :
    let u₁ : ℝ := 1 / 10
    let u₂ : ℝ := 10
    stuartLandauLambda (instabilityThresholdPlus u₁ u₂ ndTopHatKernel
        (admissibleWavenumber (27 / 10) 1)) u₁ u₂ ndTopHatKernel
      (admissibleWavenumber (27 / 10) 1) < 0 ∧
    0 < stuartLandauLambda (instabilityThresholdPlus u₁ u₂ ndTopHatKernel
        (admissibleWavenumber 5 1)) u₁ u₂ ndTopHatKernel
      (admissibleWavenumber 5 1) ∧
    stuartLandauLambda (instabilityThresholdPlus u₁ u₂ ndTopHatKernel
        (admissibleWavenumber 15 1)) u₁ u₂ ndTopHatKernel
      (admissibleWavenumber 15 1) < 0 := by
  intro u₁ u₂
  have hu₁ : 0 < u₁ := by norm_num [u₁]
  have hu₂ : 0 < u₂ := by norm_num [u₂]
  have hne : u₁ ≠ u₂ := by norm_num [u₁, u₂]
  have hr : Real.sqrt (u₂ / u₁) = 10 := by
    have : u₂ / u₁ = 10 ^ 2 := by norm_num [u₁, u₂]
    rw [this, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · have hL : (2 : ℝ) < 27 / 10 := by norm_num
    have hlam := stuartLandauLambda_ndTopHat_plus_eq hL hu₁ hu₂
    obtain ⟨hq_pos, hq_lt, _, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hq_pos hq_lt
    have hden_pos : 0 < 4 * u₁ ^ 2 * 10 * Real.sin (admissibleWavenumber (27 / 10) 1) ^ 2 := by
      positivity
    have hq_eq : admissibleWavenumber (27 / 10) 1 = 3 * Real.pi / 4 - Real.pi / 108 := by
      simp [admissibleWavenumber_def]; ring
    set θ := Real.pi / 108
    have hθ_pos : 0 < θ := by positivity
    have hθ_ub : θ < 1 / 30 := by dsimp only [θ]; linarith [Real.pi_lt_d2]
    have hcos_θ := Real.one_sub_sq_div_two_lt_cos hθ_pos.ne'
    have hsin_θ := Real.sin_lt hθ_pos
    have hcos_q : Real.cos (admissibleWavenumber (27 / 10) 1) =
        -(Real.sqrt 2 / 2) * (Real.cos θ - Real.sin θ) := by
      rw [hq_eq, Real.cos_sub, cos_three_pi_div_four]
      have hsin_34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_four]
      rw [hsin_34]; ring
    have hsqrt2 : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hcos_ub : Real.cos (admissibleWavenumber (27 / 10) 1) < -(67 / 100) := by
      have hc_diff : (96 / 100 : ℝ) < Real.cos θ - Real.sin θ := by nlinarith
      nlinarith
    have hcos_lb := (cos_q1_mem_Ioo hL).1
    rw [hlam, hr]
    have hnum_neg : 2 * Real.cos (admissibleWavenumber (27 / 10) 1) +
        (10 + (10 : ℝ)⁻¹) * (1 - 2 * Real.cos (admissibleWavenumber (27 / 10) 1) ^ 2) < 0 := by
      nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hq_pos) hnum_neg) hden_pos
  · exact stuartLandauLambda_ndTopHat_pos_unequal_pos_of_mem_Icc ⟨by norm_num, by norm_num⟩
      hu₁ hu₂ hne
  · have hL : (2 : ℝ) < 15 := by norm_num
    have hlam := stuartLandauLambda_ndTopHat_plus_eq hL hu₁ hu₂
    obtain ⟨hq_pos, hq_lt, _, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hq_pos hq_lt
    have hden_pos : 0 < 4 * u₁ ^ 2 * 10 * Real.sin (admissibleWavenumber 15 1) ^ 2 := by
      positivity
    have hq_lt6 : admissibleWavenumber 15 1 < Real.pi / 6 := by
      simp only [admissibleWavenumber_def, Nat.cast_one, mul_one]; nlinarith [Real.pi_pos]
    have hcos_gt : Real.sqrt 3 / 2 < Real.cos (admissibleWavenumber 15 1) := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hq_pos.le (by nlinarith [Real.pi_pos]) hq_lt6
    have hcos_lt := (cos_q1_mem_Ioo hL).2
    have hcos_sq : 3 / 4 < Real.cos (admissibleWavenumber 15 1) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hcos_gt (by positivity) (by norm_num : 2 ≠ 0)
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
    rw [hlam, hr]
    have hnum_neg : 2 * Real.cos (admissibleWavenumber 15 1) +
        (10 + (10 : ℝ)⁻¹) * (1 - 2 * Real.cos (admissibleWavenumber 15 1) ^ 2) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hq_pos) hnum_neg) hden_pos

/-- Unequal-density mutual-attraction benchmark (`γ < 0`, `ū₁ = 0.1`, `ū₂ = 10`, Figure 5):
subcritical at `L = 2.5` and `L = 10`, supercritical at `L = 5`. -/
theorem benchmark_unequal_neg_regimes :
    let u₁ : ℝ := 1 / 10
    let u₂ : ℝ := 10
    stuartLandauLambda (instabilityThresholdMinus u₁ u₂ ndTopHatKernel
        (admissibleWavenumber (5 / 2) 1)) u₁ u₂ ndTopHatKernel
      (admissibleWavenumber (5 / 2) 1) < 0 ∧
    0 < stuartLandauLambda (instabilityThresholdMinus u₁ u₂ ndTopHatKernel
        (admissibleWavenumber 5 1)) u₁ u₂ ndTopHatKernel
      (admissibleWavenumber 5 1) ∧
    stuartLandauLambda (instabilityThresholdMinus u₁ u₂ ndTopHatKernel
        (admissibleWavenumber 10 1)) u₁ u₂ ndTopHatKernel
      (admissibleWavenumber 10 1) < 0 := by
  intro u₁ u₂
  have hu₁ : 0 < u₁ := by norm_num [u₁]
  have hu₂ : 0 < u₂ := by norm_num [u₂]
  have hne : u₁ ≠ u₂ := by norm_num [u₁, u₂]
  have hr : Real.sqrt (u₂ / u₁) = 10 := by
    have : u₂ / u₁ = 10 ^ 2 := by norm_num [u₁, u₂]
    rw [this, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · have hL : (2 : ℝ) < 5 / 2 := by norm_num
    have hlam := stuartLandauLambda_ndTopHat_minus_eq hL hu₁ hu₂
    obtain ⟨hq_pos, hq_lt, _, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hq_pos hq_lt
    have hden_pos : 0 < 4 * u₁ ^ 2 * 10 * Real.sin (admissibleWavenumber (5 / 2) 1) ^ 2 := by
      positivity
    have hq_eq : admissibleWavenumber (5 / 2) 1 = Real.pi - Real.pi / 5 := by
      simp [admissibleWavenumber_def]; ring
    have hcos_eq : Real.cos (admissibleWavenumber (5 / 2) 1) = -(1 + Real.sqrt 5) / 4 := by
      rw [hq_eq, Real.cos_pi_sub, Real.cos_pi_div_five]; ring
    have hsqrt5 : (22 / 10 : ℝ) < Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have hcos_ub : Real.cos (admissibleWavenumber (5 / 2) 1) < -(4 / 5) := by
      rw [hcos_eq]; linarith
    have hcos_lb := (cos_q1_mem_Ioo hL).1
    rw [hlam, hr]
    have hnum_neg : -2 * Real.cos (admissibleWavenumber (5 / 2) 1) +
        (10 + (10 : ℝ)⁻¹) * (1 - 2 * Real.cos (admissibleWavenumber (5 / 2) 1) ^ 2) < 0 := by
      nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hq_pos) hnum_neg) hden_pos
  · exact stuartLandauLambda_ndTopHat_neg_unequal_pos_of_mem_Icc ⟨by norm_num, by norm_num⟩
      hu₁ hu₂ hne
  · exact stuartLandauLambda_ndTopHat_neg_unequal_neg_of_le (by norm_num) hu₁ hu₂

/-- Equal-density benchmarks (`ū₁ = ū₂ = 10` for `γ > 0` at `L ∈ {3.1, 4}` and `γ < 0` at
`L ∈ {5, 10}`, Figures 6–7; and `ū₁ = ū₂ = 1` for `γ > 0` at `L ∈ {10, 20, 50}`, Figure 8). -/
theorem benchmark_equal_regimes :
    let lamP := fun u L ↦ stuartLandauLambda
      (instabilityThresholdPlus u u ndTopHatKernel (admissibleWavenumber L 1))
      u u ndTopHatKernel (admissibleWavenumber L 1)
    let gamP := fun u L ↦ stabilityGamma (lamP u L)
      (zeroModeMu (instabilityThresholdPlus u u ndTopHatKernel (admissibleWavenumber L 1))
        u ndTopHatKernel) (amplitudeEta u) (amplitudeNu u (admissibleWavenumber L 1))
    let lamM := fun u L ↦ stuartLandauLambda
      (instabilityThresholdMinus u u ndTopHatKernel (admissibleWavenumber L 1))
      u u ndTopHatKernel (admissibleWavenumber L 1)
    let gamM := fun u L ↦ stabilityGamma (lamM u L)
      (zeroModeMu (instabilityThresholdMinus u u ndTopHatKernel (admissibleWavenumber L 1))
        u ndTopHatKernel) (amplitudeEta u) (amplitudeNu u (admissibleWavenumber L 1))
    (0 < lamP 10 (31 / 10) ∧ gamP 10 (31 / 10) < 0) ∧
    (0 < lamP 10 4 ∧ 0 < gamP 10 4) ∧
    (0 < lamM 10 5 ∧ gamM 10 5 < 0) ∧
    (lamM 10 10 < 0 ∧ gamM 10 10 < 0) ∧
    (0 < lamP 1 10 ∧ 0 < gamP 1 10) ∧
    (0 < lamP 1 20 ∧ 0 < gamP 1 20) ∧
    (0 < lamP 1 50 ∧ 0 < gamP 1 50) := by
  intro lamP gamP lamM gamM
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(stuartLandauLambda_ndTopHat_equal_pos_signs (by norm_num) h10).2.2 (by norm_num),
      stabilityGamma_ndTopHat_pos_neg_of_mem_Ioc ⟨by norm_num, by norm_num⟩ h10⟩
  · exact ⟨(stuartLandauLambda_ndTopHat_equal_pos_signs (by norm_num) h10).2.2 (by norm_num),
      stabilityGamma_ndTopHat_pos_pos_of_le (by norm_num) h10⟩
  · exact ⟨(stuartLandauLambda_ndTopHat_equal_neg_signs (by norm_num) h10).1 (by norm_num),
      stabilityGamma_ndTopHat_neg_lt_zero (by norm_num) h10⟩
  · exact ⟨(stuartLandauLambda_ndTopHat_equal_neg_signs (by norm_num) h10).2.2 (by norm_num),
      stabilityGamma_ndTopHat_neg_lt_zero (by norm_num) h10⟩
  · exact ⟨(stuartLandauLambda_ndTopHat_equal_pos_signs (by norm_num) h1).2.2 (by norm_num),
      stabilityGamma_ndTopHat_pos_pos_of_le (by norm_num) h1⟩
  · exact ⟨(stuartLandauLambda_ndTopHat_equal_pos_signs (by norm_num) h1).2.2 (by norm_num),
      stabilityGamma_ndTopHat_pos_pos_of_le (by norm_num) h1⟩
  · exact ⟨(stuartLandauLambda_ndTopHat_equal_pos_signs (by norm_num) h1).2.2 (by norm_num),
      stabilityGamma_ndTopHat_pos_pos_of_le (by norm_num) h1⟩

end Papers.arxiv_2305_14954
