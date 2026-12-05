module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagesh Kale, "New Retarded Nonlinear
   Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications",
   arXiv:2310.06053 (v1), https://arxiv.org/abs/2310.06053. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06053.NonlinearIntegralHelpers

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 2.7, Remark 2.4, and Non-Vacuity Witness of `arXiv:2310.06053`

Formalizes Theorem 2.7 (`\label{t5}`) and Remark 2.4 of Nagesh Kale, *New Retarded Nonlinear
Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications*
(`arXiv:2310.06053v1`), including the direct `[0, δ]` bound, the `retardedInv` form `\eqref{5e7}`
with corrected parenthesization, `retardedInv f`, and `1 / f'(f⁻¹(·))` factors, a sharpness
counterexample to the literal `\eqref{5e7}` formula, Remark 2.4(1)–(4), and a joint non-vacuity
witness on concrete non-degenerate retarded data.

## Main declarations
- `Papers.«arxiv-2310.06053».theorem_2_7_direct`: Theorem 2.7 (`\label{t5}`, direct `[0, δ]` form).
- `Papers.«arxiv-2310.06053».theorem_2_7_inv`: corrected `\eqref{5e7}` bound on `[0, f(δ)]`.
- `Papers.«arxiv-2310.06053».theorem_2_7_counterexample`: sharpness witness for literal
  `\eqref{5e7}`.
- `Papers.«arxiv-2310.06053».remark_2_4_specializations`: Remark 2.4(1)–(4) specializations.
- `Papers.«arxiv-2310.06053».nonlinear_integral_hypotheses_inhabited`: joint non-vacuity witness.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 2 (`\label{t5}`, `\eqref{5e7}`, and Remark 2.4).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-- **Theorem 2.7 (`\label{t5}`, direct `[0, δ]` form)**:
For nonnegative continuous `u, Ψ₁, Ψ₂, Ψ₃` on `[0, ∞)`, nondecreasing `a, f, Φ ∈ C¹([0, ∞))` with
`a δ ≥ 1`, `Φ δ ≥ 1`, and `0 ≤ f δ ≤ δ`, and exponents `1 ≤ γ₂ ≤ γ₁`, `κ > 0`, if
`u(δ)^γ₁ ≤ Φ(δ) * (a(δ) + ∫₀^{f(δ)} Ψ₁(θ) u(θ) dθ +`
`∫₀^{f(δ)} Ψ₂(θ) (u(θ)^γ₁ + ∫₀^θ Ψ₃(ξ) u(ξ)^γ₂ dξ)^{1/γ₂} dθ)`,
then `u(δ)` satisfies the sharp `[0, δ]` differential Grönwall bound raised to `1 / γ₁`. -/
theorem theorem_2_7_direct {u Ψ₁ Ψ₂ Ψ₃ a f Φ : ℝ → ℝ} {γ₁ γ₂ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (ha_mono : MonotoneOn a (Ici 0))
    (ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_mono : MonotoneOn f (Ici 0))
    (hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) (hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hΦ : ContDiffOn ℝ 1 Φ (Ici 0)) (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ Φ δ)
    (hγ₂ : 1 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ Φ δ * (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ₂ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₂) ^ (1 / γ₂))) :
    ∀ δ ∈ Ici (0 : ℝ),
      u δ ≤ (Φ 0 * a 0 * Real.exp (∫ s in (0 : ℝ)..δ, (derivWithin Φ (Ici 0) s / Φ s +
          zeta1 γ₁ κ * Φ s * derivWithin f (Ici 0) s * Ψ₁ (f s) +
          zeta9 γ₂ κ * Φ s * derivWithin f (Ici 0) s * Ψ₂ (f s) +
          zeta3 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s))) +
        ∫ s in (0 : ℝ)..δ, (Φ s * derivWithin a (Ici 0) s +
          zeta2 γ₁ κ * Φ s * derivWithin f (Ici 0) s * Ψ₁ (f s) +
          zeta10 γ₂ κ * Φ s * derivWithin f (Ici 0) s * Ψ₂ (f s) +
          zeta4 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s)) *
          Real.exp (∫ τ in s..δ, (derivWithin Φ (Ici 0) τ / Φ τ +
            zeta1 γ₁ κ * Φ τ * derivWithin f (Ici 0) τ * Ψ₁ (f τ) +
            zeta9 γ₂ κ * Φ τ * derivWithin f (Ici 0) τ * Ψ₂ (f τ) +
            zeta3 γ₁ γ₂ κ * derivWithin f (Ici 0) τ * Ψ₃ (f τ)))) ^ (1 / γ₁) := by
  have hγ₁ : 1 ≤ γ₁ := hγ₂.trans hγ₁₂
  have hγ₁_pos : 0 < γ₁ := zero_lt_one.trans_le hγ₁
  have hγ₂_pos : 0 < γ₂ := zero_lt_one.trans_le hγ₂
  have hf_zero : f 0 = 0 := f_zero_eq_zero hf₀ hf_le
  have hf_cont := hf.continuousOn
  have hf'_cont := continuousOn_derivWithin_Ici hf
  have ha'_cont := continuousOn_derivWithin_Ici ha
  have hΦ_cont := hΦ.continuousOn
  have hΦ'_cont := continuousOn_derivWithin_Ici hΦ
  let h₁ : ℝ → ℝ := fun θ ↦ Ψ₁ θ * u θ
  let h₃u : ℝ → ℝ := fun ξ ↦ Ψ₃ ξ * u ξ ^ γ₂
  let innerW : ℝ → ℝ := fun θ ↦ (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, h₃u ξ) ^ (1 / γ₂)
  let h₂ : ℝ → ℝ := fun θ ↦ Ψ₂ θ * innerW θ
  have hh₁_cont : ContinuousOn h₁ (Ici 0) := hΨ₁_cont.mul hu_cont
  have hh₁₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₁ θ := fun θ hθ ↦ mul_nonneg (hΨ₁₀ θ hθ) (hu₀ θ hθ)
  have hh₃u_cont : ContinuousOn h₃u (Ici 0) :=
    hΨ₃_cont.mul (continuousOn_rpow_const_Ici hu_cont hγ₂_pos.le)
  have hh₃u₀ : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ h₃u ξ := fun ξ hξ ↦
    mul_nonneg (hΨ₃₀ ξ hξ) (Real.rpow_nonneg (hu₀ ξ hξ) γ₂)
  have hinnerW_cont : ContinuousOn innerW (Ici 0) := continuousOn_rpow_const_Ici
    ((continuousOn_rpow_const_Ici hu_cont hγ₁_pos.le).add (continuousOn_integral_Ici hh₃u_cont))
    (one_div_nonneg.mpr hγ₂_pos.le)
  have hinnerW₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ innerW θ := fun θ hθ ↦
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (hu₀ θ hθ) γ₁)
      (intervalIntegral.integral_nonneg hθ fun ξ hξ ↦ hh₃u₀ ξ hξ.1)) _
  have hh₂_cont : ContinuousOn h₂ (Ici 0) := hΨ₂_cont.mul hinnerW_cont
  have hh₂₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₂ θ := fun θ hθ ↦ mul_nonneg (hΨ₂₀ θ hθ) (hinnerW₀ θ hθ)
  let R : ℝ → ℝ := fun δ ↦ a δ + (∫ θ in (0 : ℝ)..f δ, h₁ θ) + ∫ θ in (0 : ℝ)..f δ, h₂ θ
  let v : ℝ → ℝ := fun δ ↦ Φ δ * R δ
  have hR₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ R δ := fun δ hδ ↦ by
    linarith [ha₁ δ hδ, integral_comp_nonneg hh₁₀ hf₀ hδ, integral_comp_nonneg hh₂₀ hf₀ hδ]
  have hv₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ v δ := fun δ hδ ↦ by nlinarith [hΦ₁ δ hδ, hR₁ δ hδ]
  have hv_mono : MonotoneOn v (Ici 0) := fun δ₁ hδ₁ δ₂ hδ₂ h₁₂ ↦
    mul_le_mul (hΦ_mono hδ₁ hδ₂ h₁₂) (add_le_add (add_le_add (ha_mono hδ₁ hδ₂ h₁₂)
      (monotoneOn_integral_comp_Ici hh₁_cont hh₁₀ hf_mono hf₀ hδ₁ hδ₂ h₁₂))
      (monotoneOn_integral_comp_Ici hh₂_cont hh₂₀ hf_mono hf₀ hδ₁ hδ₂ h₁₂))
      (zero_le_one.trans (hR₁ δ₁ hδ₁)) (zero_le_one.trans (hΦ₁ δ₂ hδ₂))
  have hR_cont : ContinuousOn R (Ici 0) :=
    (ha.continuousOn.add (continuousOn_integral_comp_Ici hh₁_cont hf_cont hf₀)).add
      (continuousOn_integral_comp_Ici hh₂_cont hf_cont hf₀)
  have hv_cont : ContinuousOn v (Ici 0) := hΦ_cont.mul hR_cont
  have huv₁ : ∀ δ ∈ Ici (0 : ℝ), u δ ≤ v δ ^ (1 / γ₁) := fun δ hδ ↦
    rpow_le_rpow_inv_of_rpow_le (hu₀ δ hδ) hγ₁_pos (hineq δ hδ)
  have huv₂ : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₂ ≤ v δ ^ (γ₂ / γ₁) := fun δ hδ ↦
    (Real.rpow_le_rpow (hu₀ δ hδ) (huv₁ δ hδ) hγ₂_pos.le).trans_eq (by
      rw [← Real.rpow_mul (zero_le_one.trans (hv₁ δ hδ)), one_div_mul_eq_div])
  let h₃v : ℝ → ℝ := fun ξ ↦ Ψ₃ ξ * v ξ ^ (γ₂ / γ₁)
  let w : ℝ → ℝ := fun δ ↦ v δ + ∫ ξ in (0 : ℝ)..f δ, h₃v ξ
  have hh₃v_cont : ContinuousOn h₃v (Ici 0) :=
    hΨ₃_cont.mul (continuousOn_rpow_const_Ici hv_cont (div_nonneg hγ₂_pos.le hγ₁_pos.le))
  have hh₃v₀ : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ h₃v ξ := fun ξ hξ ↦
    mul_nonneg (hΨ₃₀ ξ hξ) (Real.rpow_nonneg (zero_le_one.trans (hv₁ ξ hξ)) _)
  have hvw : ∀ δ ∈ Ici (0 : ℝ), v δ ≤ w δ := fun δ hδ ↦
    le_add_of_nonneg_right (integral_comp_nonneg hh₃v₀ hf₀ hδ)
  have hw₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ w δ := fun δ hδ ↦ (hv₁ δ hδ).trans (hvw δ hδ)
  let R' : ℝ → ℝ := fun s ↦ derivWithin a (Ici 0) s +
    derivWithin f (Ici 0) s * h₁ (f s) + derivWithin f (Ici 0) s * h₂ (f s)
  let v' : ℝ → ℝ := fun s ↦ derivWithin Φ (Ici 0) s * R s + Φ s * R' s
  let w' : ℝ → ℝ := fun s ↦ v' s + derivWithin f (Ici 0) s * h₃v (f s)
  have hR_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt R (R' s) (Ici 0) s := fun s hs ↦ by
    have h1 := ((hasDerivWithinAt_Ici_of_contDiffOn ha hs).add
      (hasDerivWithinAt_integral_comp_Ici hh₁_cont hf hf₀ hs)).add
      (hasDerivWithinAt_integral_comp_Ici hh₂_cont hf hf₀ hs)
    convert h1 using 1; ring
  have hv_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_Ici_of_contDiffOn hΦ hs).mul (hR_deriv s hs)
  have hw_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs ↦ by
    have h1 := (hv_deriv s hs).add (hasDerivWithinAt_integral_comp_Ici hh₃v_cont hf hf₀ hs)
    convert h1 using 1; ring
  let b : ℝ → ℝ := fun s ↦ derivWithin Φ (Ici 0) s / Φ s +
    zeta1 γ₁ κ * Φ s * derivWithin f (Ici 0) s * Ψ₁ (f s) +
    zeta9 γ₂ κ * Φ s * derivWithin f (Ici 0) s * Ψ₂ (f s) +
    zeta3 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s)
  let g : ℝ → ℝ := fun s ↦ Φ s * derivWithin a (Ici 0) s +
    zeta2 γ₁ κ * Φ s * derivWithin f (Ici 0) s * Ψ₁ (f s) +
    zeta10 γ₂ κ * Φ s * derivWithin f (Ici 0) s * Ψ₂ (f s) +
    zeta4 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s)
  have hf'_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin f (Ici 0) s := fun s hs ↦
    derivWithin_Ici_nonneg_of_monotoneOn hf hf_mono hs
  have hΦ'_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin Φ (Ici 0) s := fun s hs ↦
    derivWithin_Ici_nonneg_of_monotoneOn hΦ hΦ_mono hs
  have hw_ineq : ∀ s ∈ Ici (0 : ℝ), w' s ≤ b s * w s + g s := by
    intro s hs
    have hfs : f s ∈ Ici 0 := hf₀ s hs
    have hvf_le_v : v (f s) ≤ v s := hv_mono hfs hs (hf_le s hs)
    have hvf_le_w : v (f s) ≤ w s := hvf_le_v.trans (hvw s hs)
    have hΦ_pos : 0 < Φ s := zero_lt_one.trans_le (hΦ₁ s hs)
    have hR_eq : R s = v s / Φ s := by simp only [v]; rw [mul_div_cancel_left₀ _ hΦ_pos.ne']
    have ht0 : derivWithin Φ (Ici 0) s * R s ≤ (derivWithin Φ (Ici 0) s / Φ s) * w s := by
      rw [hR_eq, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hvw s hs) (hΦ'_nn s hs)) hΦ_pos.le
    have huf_bound : u (f s) ≤ zeta1 γ₁ κ * w s + zeta2 γ₁ κ :=
      ((huv₁ (f s) hfs).trans (Real.rpow_le_rpow (zero_le_one.trans (hv₁ (f s) hfs))
        hvf_le_w (one_div_nonneg.mpr hγ₁_pos.le))).trans
        (rpow_inv_le_zeta1_zeta2 (zero_le_one.trans (hw₁ s hs)) hγ₁ hκ)
    have hinner_bound : innerW (f s) ≤ zeta9 γ₂ κ * w s + zeta10 γ₂ κ := by
      have hle_w : u (f s) ^ γ₁ + (∫ ξ in (0 : ℝ)..f s, h₃u ξ) ≤ w s :=
        add_le_add ((hineq (f s) hfs).trans hvf_le_v)
          (intervalIntegral.integral_mono_on hfs
            ((hh₃u_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hfs)
            ((hh₃v_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hfs)
            fun ξ hξ ↦ mul_le_mul_of_nonneg_left (huv₂ ξ hξ.1) (hΨ₃₀ ξ hξ.1))
      exact (Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (hu₀ (f s) hfs) γ₁)
        (intervalIntegral.integral_nonneg hfs fun ξ hξ ↦ hh₃u₀ ξ hξ.1))
        hle_w (one_div_nonneg.mpr hγ₂_pos.le)).trans
        (rpow_inv_le_zeta9_zeta10 (zero_le_one.trans (hw₁ s hs)) hγ₂ hκ)
    have hvf_div_bound : v (f s) ^ (γ₂ / γ₁) ≤ zeta3 γ₁ γ₂ κ * w s + zeta4 γ₁ γ₂ κ :=
      (Real.rpow_le_rpow (zero_le_one.trans (hv₁ (f s) hfs)) hvf_le_w
        (div_nonneg hγ₂_pos.le hγ₁_pos.le)).trans
        (rpow_div_le_zeta3_zeta4 (zero_le_one.trans (hw₁ s hs)) hγ₂_pos.le hγ₁₂ hγ₁_pos.ne' hκ)
    have hR'_le : R' s ≤ derivWithin a (Ici 0) s +
        derivWithin f (Ici 0) s * Ψ₁ (f s) * (zeta1 γ₁ κ * w s + zeta2 γ₁ κ) +
        derivWithin f (Ici 0) s * Ψ₂ (f s) * (zeta9 γ₂ κ * w s + zeta10 γ₂ κ) := by
      dsimp only [R', h₁, h₂]
      have h1 := mul_le_mul_of_nonneg_left huf_bound (mul_nonneg (hf'_nn s hs) (hΨ₁₀ (f s) hfs))
      have h2 := mul_le_mul_of_nonneg_left hinner_bound (mul_nonneg (hf'_nn s hs) (hΨ₂₀ (f s) hfs))
      linarith
    have hΦR'_le := mul_le_mul_of_nonneg_left hR'_le hΦ_pos.le
    have h3_le : derivWithin f (Ici 0) s * h₃v (f s) ≤
        derivWithin f (Ici 0) s * Ψ₃ (f s) * (zeta3 γ₁ γ₂ κ * w s + zeta4 γ₁ γ₂ κ) := by
      dsimp only [h₃v]
      have := mul_le_mul_of_nonneg_left hvf_div_bound (mul_nonneg (hf'_nn s hs) (hΨ₃₀ (f s) hfs))
      linarith
    dsimp only [w', v', b, g]; linarith
  have hw_cont : ContinuousOn w (Ici 0) :=
    hv_cont.add (continuousOn_integral_comp_Ici hh₃v_cont hf_cont hf₀)
  have hw'_cont : ContinuousOn w' (Ici 0) :=
    ((hΦ'_cont.mul hR_cont).add (hΦ_cont.mul ((ha'_cont.add
      (hf'_cont.mul (continuousOn_comp_f_Ici hh₁_cont hf_cont hf₀))).add
      (hf'_cont.mul (continuousOn_comp_f_Ici hh₂_cont hf_cont hf₀))))).add
      (hf'_cont.mul (continuousOn_comp_f_Ici hh₃v_cont hf_cont hf₀))
  have hterm : ∀ {c : ℝ} {Ψ : ℝ → ℝ}, ContinuousOn Ψ (Ici 0) →
      ContinuousOn (fun s ↦ c * Φ s * derivWithin f (Ici 0) s * Ψ (f s)) (Ici 0) := fun hΨ ↦
    ((continuousOn_const.mul hΦ_cont).mul hf'_cont).mul (continuousOn_comp_f_Ici hΨ hf_cont hf₀)
  have hb_cont : ContinuousOn b (Ici 0) :=
    (((hΦ'_cont.div hΦ_cont fun s hs ↦ (zero_lt_one.trans_le (hΦ₁ s hs)).ne').add
      (hterm hΨ₁_cont)).add (hterm hΨ₂_cont)).add
      ((continuousOn_const.mul hf'_cont).mul (continuousOn_comp_f_Ici hΨ₃_cont hf_cont hf₀))
  have hg_cont : ContinuousOn g (Ici 0) :=
    (((hΦ_cont.mul ha'_cont).add (hterm hΨ₁_cont)).add (hterm hΨ₂_cont)).add
      ((continuousOn_const.mul hf'_cont).mul (continuousOn_comp_f_Ici hΨ₃_cont hf_cont hf₀))
  intro δ hδ
  have hgron := le_mul_exp_add_integral_of_hasDerivAt_le
    (hw_cont.mono Icc_subset_Ici_self) (hw'_cont.mono Icc_subset_Ici_self)
    (hb_cont.mono Icc_subset_Ici_self) (hg_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ add_nonneg (add_nonneg (add_nonneg
      (div_nonneg (hΦ'_nn t ht.1) (zero_le_one.trans (hΦ₁ t ht.1)))
      (mul_nonneg
        (mul_nonneg (mul_nonneg (zeta1_nonneg hγ₁_pos hκ) (zero_le_one.trans (hΦ₁ t ht.1)))
          (hf'_nn t ht.1)) (hΨ₁₀ (f t) (hf₀ t ht.1))))
      (mul_nonneg
        (mul_nonneg (mul_nonneg (zeta9_pos hγ₂_pos hκ).le (zero_le_one.trans (hΦ₁ t ht.1)))
          (hf'_nn t ht.1)) (hΨ₂₀ (f t) (hf₀ t ht.1))))
      (mul_nonneg (mul_nonneg (zeta3_nonneg hγ₁_pos hγ₂_pos.le hκ)
        (hf'_nn t ht.1)) (hΨ₃₀ (f t) (hf₀ t ht.1))))
    (fun s hs ↦ (hw_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (fun s hs ↦ hw_ineq s hs.1) δ ⟨hδ, le_rfl⟩
  have hw0 : w 0 = Φ 0 * a 0 := by simp [w, v, R, hf_zero]
  rw [hw0] at hgron
  exact ((huv₁ δ hδ).trans (Real.rpow_le_rpow (zero_le_one.trans (hv₁ δ hδ))
    (hvw δ hδ) (one_div_nonneg.mpr hγ₁_pos.le))).trans
    (Real.rpow_le_rpow (zero_le_one.trans (hw₁ δ hδ)) hgron (one_div_nonneg.mpr hγ₁_pos.le))

/-- **Theorem 2.7 (`\label{t5}`, `retardedInv` form on `[0, f(δ)]` with corrected
parenthesization, `retardedInv f`, and `1 / derivWithin f (Ici 0) (retardedInv f ·)`)**:
For strictly increasing `f ∈ C¹([0, ∞))` with `f(0) = 0` and `f'(s) > 0`, changing variables
`θ = f(s)` in `theorem_2_7_direct` gives the exact `[0, f(δ)]` bound. -/
theorem theorem_2_7_inv {u Ψ₁ Ψ₂ Ψ₃ a f Φ : ℝ → ℝ} {γ₁ γ₂ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (ha_mono : MonotoneOn a (Ici 0))
    (ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0))
    (hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) (hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hf_deriv_pos : ∀ s ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) s)
    (hΦ : ContDiffOn ℝ 1 Φ (Ici 0)) (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ Φ δ)
    (hγ₂ : 1 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ Φ δ * (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ₂ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₂) ^ (1 / γ₂))) :
    ∀ δ ∈ Ici (0 : ℝ), u δ ≤ (Φ 0 * a 0 * Real.exp (∫ θ in (0 : ℝ)..f δ,
        (derivWithin Φ (Ici 0) (retardedInv f θ) /
          (Φ (retardedInv f θ) * derivWithin f (Ici 0) (retardedInv f θ)) +
          zeta1 γ₁ κ * Φ (retardedInv f θ) * Ψ₁ θ +
          zeta9 γ₂ κ * Φ (retardedInv f θ) * Ψ₂ θ + zeta3 γ₁ γ₂ κ * Ψ₃ θ)) +
      ∫ ξ in (0 : ℝ)..f δ,
        (Φ (retardedInv f ξ) * derivWithin a (Ici 0) (retardedInv f ξ) *
            (1 / derivWithin f (Ici 0) (retardedInv f ξ)) +
          zeta2 γ₁ κ * Φ (retardedInv f ξ) * Ψ₁ ξ +
          zeta10 γ₂ κ * Φ (retardedInv f ξ) * Ψ₂ ξ + zeta4 γ₁ γ₂ κ * Ψ₃ ξ) *
        Real.exp (∫ θ in ξ..f δ,
          (derivWithin Φ (Ici 0) (retardedInv f θ) /
            (Φ (retardedInv f θ) * derivWithin f (Ici 0) (retardedInv f θ)) +
            zeta1 γ₁ κ * Φ (retardedInv f θ) * Ψ₁ θ +
            zeta9 γ₂ κ * Φ (retardedInv f θ) * Ψ₂ θ + zeta3 γ₁ γ₂ κ * Ψ₃ θ))) ^ (1 / γ₁) := by
  have hf_zero : f 0 = 0 := f_zero_eq_zero hf₀ hf_le
  have hdir := theorem_2_7_direct hu_cont hu₀ hΨ₁_cont hΨ₁₀ hΨ₂_cont hΨ₂₀ hΨ₃_cont hΨ₃₀
    ha ha_mono ha₁ hf hf_strict.monotoneOn hf₀ hf_le hΦ hΦ_mono hΦ₁ hγ₂ hγ₁₂ hκ hineq
  let b : ℝ → ℝ := fun s ↦ derivWithin Φ (Ici 0) s / Φ s +
    zeta1 γ₁ κ * Φ s * derivWithin f (Ici 0) s * Ψ₁ (f s) +
    zeta9 γ₂ κ * Φ s * derivWithin f (Ici 0) s * Ψ₂ (f s) +
    zeta3 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s)
  let bInv : ℝ → ℝ := fun θ ↦ derivWithin Φ (Ici 0) (retardedInv f θ) /
      (Φ (retardedInv f θ) * derivWithin f (Ici 0) (retardedInv f θ)) +
    zeta1 γ₁ κ * Φ (retardedInv f θ) * Ψ₁ θ +
    zeta9 γ₂ κ * Φ (retardedInv f θ) * Ψ₂ θ + zeta3 γ₁ γ₂ κ * Ψ₃ θ
  let g : ℝ → ℝ := fun s ↦ Φ s * derivWithin a (Ici 0) s +
    zeta2 γ₁ κ * Φ s * derivWithin f (Ici 0) s * Ψ₁ (f s) +
    zeta10 γ₂ κ * Φ s * derivWithin f (Ici 0) s * Ψ₂ (f s) +
    zeta4 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s)
  let gInv : ℝ → ℝ := fun ξ ↦ Φ (retardedInv f ξ) * derivWithin a (Ici 0) (retardedInv f ξ) *
      (1 / derivWithin f (Ici 0) (retardedInv f ξ)) +
    zeta2 γ₁ κ * Φ (retardedInv f ξ) * Ψ₁ ξ +
    zeta10 γ₂ κ * Φ (retardedInv f ξ) * Ψ₂ ξ + zeta4 γ₁ γ₂ κ * Ψ₃ ξ
  intro δ hδ
  have hinv_cont := continuousOn_retardedInv hf.continuousOn hf_strict hf_zero hδ
  have hinv_mem : ∀ θ ∈ Icc 0 (f δ), retardedInv f θ ∈ Ici 0 := fun θ hθ ↦
    (retardedInv_mem_Icc hf.continuousOn hf_strict hf_zero hδ hθ).1
  have hΦ_inv : ContinuousOn (fun θ ↦ Φ (retardedInv f θ)) (Icc 0 (f δ)) :=
    hΦ.continuousOn.comp hinv_cont hinv_mem
  have hterm_inv : ∀ {c : ℝ} {Ψ : ℝ → ℝ}, ContinuousOn Ψ (Ici 0) →
      ContinuousOn (fun θ ↦ c * Φ (retardedInv f θ) * Ψ θ) (Icc 0 (f δ)) := fun hΨ ↦
    (continuousOn_const.mul hΦ_inv).mul (hΨ.mono Icc_subset_Ici_self)
  have hbInv_cont : ContinuousOn bInv (Icc 0 (f δ)) :=
    (((((continuousOn_derivWithin_Ici hΦ).comp hinv_cont hinv_mem).div
      (hΦ_inv.mul ((continuousOn_derivWithin_Ici hf).comp hinv_cont hinv_mem))
      fun θ hθ ↦ mul_ne_zero (zero_lt_one.trans_le (hΦ₁ _ (hinv_mem θ hθ))).ne'
        (hf_deriv_pos _ (hinv_mem θ hθ)).ne').add
      (hterm_inv hΨ₁_cont)).add (hterm_inv hΨ₂_cont)).add
      (continuousOn_const.mul (hΨ₃_cont.mono Icc_subset_Ici_self))
  have hgInv_cont : ContinuousOn gInv (Icc 0 (f δ)) :=
    ((((hΦ_inv.mul (continuousOn_div_derivWithin_retardedInv ha hf hf_strict hf_zero
        hf_deriv_pos hδ)).congr fun ξ _ ↦ by simp only [Pi.mul_apply]; ring).add
      (hterm_inv hΨ₁_cont)).add (hterm_inv hΨ₂_cont)).add
      (continuousOn_const.mul (hΨ₃_cont.mono Icc_subset_Ici_self))
  have hb_match : ∀ t ∈ Icc 0 δ, bInv (f t) * derivWithin f (Ici 0) t = b t := fun t ht ↦ by
    have hft_ne : derivWithin f (Ici 0) t ≠ 0 := (hf_deriv_pos t ht.1).ne'
    simp only [bInv, b, retardedInv_apply_eq hf_strict ht.1]; field_simp [hft_ne]
  have hg_match : ∀ s ∈ Icc 0 δ, gInv (f s) * derivWithin f (Ici 0) s = g s := fun s hs ↦ by
    have hfs_ne : derivWithin f (Ici 0) s ≠ 0 := (hf_deriv_pos s hs.1).ne'
    simp only [gInv, g, retardedInv_apply_eq hf_strict hs.1]; field_simp [hfs_ne]
  have hexp_eq :=
    integral_exp_retardedInv_eq hf hf_strict hf_zero ⟨le_rfl, hδ⟩ hbInv_cont hb_match
  rw [hf_zero] at hexp_eq
  have hforc_eq := integral_forcing_exp_retardedInv_eq hf hf_strict hf_zero hδ hbInv_cont
    hgInv_cont hb_match hg_match
  calc u δ ≤ (Φ 0 * a 0 * Real.exp (∫ s in (0 : ℝ)..δ, b s) +
        ∫ s in (0 : ℝ)..δ, g s * Real.exp (∫ τ in s..δ, b τ)) ^ (1 / γ₁) := hdir δ hδ
    _ = (Φ 0 * a 0 * Real.exp (∫ θ in (0 : ℝ)..f δ, bInv θ) +
        ∫ ξ in (0 : ℝ)..f δ, gInv ξ * Real.exp (∫ θ in ξ..f δ, bInv θ)) ^ (1 / γ₁) := by
      rw [hexp_eq, hforc_eq]

/-- **Sharpness counterexample to literal `\eqref{5e7}` in Theorem 2.7**:
With `γ₁ = 1, γ₂ = 1, κ = 1`, `Ψ₁ = Ψ₂ = Ψ₃ = 0`, `a(δ) = 1 + δ`, `Φ(δ) = 1 + δ`,
`f(δ) = δ / 2`, and `u(δ) = (1 + δ) ^ 2`, every hypothesis of Theorem 2.7 holds and `u(2) = 9`,
whereas the paper's literal `\eqref{5e7}` formula (even with parentheses around the forcing sum)
evaluates at `δ = 2` to `3 * Real.sqrt 3 / 2 < 9`. -/
theorem theorem_2_7_counterexample :
    let u : ℝ → ℝ := fun δ ↦ (1 + δ) ^ 2
    let a : ℝ → ℝ := fun δ ↦ 1 + δ
    let Φ : ℝ → ℝ := fun δ ↦ 1 + δ
    let f : ℝ → ℝ := fun δ ↦ δ / 2
    let aInv : ℝ → ℝ := fun ξ ↦ ξ - 1
    let Ψ : ℝ → ℝ := fun _ ↦ 0
    (∀ δ ∈ Ici (0 : ℝ), u δ ^ (1 : ℝ) ≤ Φ δ * (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ θ * (u θ ^ (1 : ℝ) + ∫ ξ in (0 : ℝ)..θ, Ψ ξ * u ξ ^ (1 : ℝ)) ^
          (1 / (1 : ℝ)))) ∧
    u 2 = 9 ∧
    let expFactor : ℝ := Real.exp (∫ θ in (0 : ℝ)..f 2,
      (derivWithin Φ (Ici 0) (retardedInv f θ) * (Φ (retardedInv f θ))⁻¹ +
        zeta1 1 1 * Φ (retardedInv f θ) * Ψ θ +
        zeta9 1 1 * Φ (retardedInv f θ) * Ψ θ + zeta3 1 1 1 * Ψ θ))
    let paper5e7Parenthesized : ℝ := (Φ 0 * a 0 * expFactor +
      ∫ ξ in (0 : ℝ)..f 2, (Φ (aInv ξ) * deriv a (aInv ξ) + zeta2 1 1 * Φ (aInv ξ) * Ψ ξ +
          zeta10 1 1 * Φ (aInv ξ) * Ψ ξ + zeta4 1 1 1 * Ψ ξ) * expFactor) ^ (1 / (1 : ℝ))
    paper5e7Parenthesized = 3 * Real.sqrt 3 / 2 ∧ paper5e7Parenthesized < u 2 := by
  intro u a Φ f aInv Ψ
  refine ⟨fun δ _ ↦ by simp only [u, a, Φ, Ψ, zero_mul, intervalIntegral.integral_zero,
    add_zero, Real.rpow_one]; ring_nf; exact le_rfl, by norm_num [u], ?_⟩
  intro expFactor paper5e7Parenthesized
  have hf_strict : StrictMonoOn f (Ici 0) := fun x _ y _ hxy ↦ by dsimp [f]; linarith
  have hf2 : f 2 = 1 := by norm_num [f]
  have hint_log : (∫ θ in (0 : ℝ)..1, (1 + 2 * θ)⁻¹) = Real.log 3 / 2 := by
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + 2 * t) / 2) ((1 + 2 * θ)⁻¹) θ := by
      intro θ hθ; rw [uIcc_of_le zero_le_one] at hθ
      have hpos : 1 + 2 * θ ≠ 0 := by linarith [hθ.1]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) (0 + 2 * 1) θ :=
        (hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_id θ).const_mul 2)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 2 * t) / 2)
          ((0 + 2 * 1) / (1 + 2 * θ) / 2) θ := (hd1.log hpos).div_const 2
      convert hd2 using 1; field_simp [hpos]; ring
    have hint_cont : IntervalIntegrable (fun θ : ℝ ↦ (1 + 2 * θ)⁻¹) volume 0 1 :=
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
        fun θ hθ ↦ by dsimp; linarith [hθ.1]).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]; norm_num [Real.log_one]
  have hexp_val : expFactor = Real.sqrt 3 := by
    have hint1 : (∫ θ in (0 : ℝ)..f 2,
        (derivWithin Φ (Ici 0) (retardedInv f θ) * (Φ (retardedInv f θ))⁻¹ +
          zeta1 1 1 * Φ (retardedInv f θ) * Ψ θ +
          zeta9 1 1 * Φ (retardedInv f θ) * Ψ θ + zeta3 1 1 1 * Ψ θ)) = Real.log 3 / 2 := by
      rw [hf2]
      have hcongr : (∫ θ in (0 : ℝ)..1,
          (derivWithin Φ (Ici 0) (retardedInv f θ) * (Φ (retardedInv f θ))⁻¹ +
            zeta1 1 1 * Φ (retardedInv f θ) * Ψ θ +
            zeta9 1 1 * Φ (retardedInv f θ) * Ψ θ + zeta3 1 1 1 * Ψ θ)) =
          ∫ θ in (0 : ℝ)..1, (1 + 2 * θ)⁻¹ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le zero_le_one] at hθ
        have h2θ : 0 ≤ 2 * θ := by linarith [hθ.1]
        have hinv_eq : retardedInv f θ = 2 * θ := by
          have h : f (2 * θ) = θ := by dsimp [f]; ring
          conv_lhs => rw [← h]
          exact retardedInv_apply_eq hf_strict h2θ
        simp [hinv_eq, derivWithin_one_add_Ici h2θ, Φ, Ψ]
      rw [hcongr, hint_log]
    dsimp only [expFactor]
    rw [hint1, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1; ring
  have ha_deriv : ∀ x : ℝ, deriv a x = 1 := fun x ↦ by
    have hd : HasDerivAt a (0 + 1) x := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    simpa using hd.deriv
  have hint_id : (∫ ξ in (0 : ℝ)..1, ξ) = 1 / 2 := by
    have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ξ ξ := fun ξ _ ↦ by
      simpa using ((hasDerivAt_id ξ).pow 2).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuousOn_id.intervalIntegrable_of_Icc zero_le_one)]; norm_num
  have hforc_val : (∫ ξ in (0 : ℝ)..f 2,
      (Φ (aInv ξ) * deriv a (aInv ξ) + zeta2 1 1 * Φ (aInv ξ) * Ψ ξ +
        zeta10 1 1 * Φ (aInv ξ) * Ψ ξ + zeta4 1 1 1 * Ψ ξ) * expFactor) = Real.sqrt 3 / 2 := by
    rw [hf2, hexp_val]
    have hcongr : (∫ ξ in (0 : ℝ)..1,
        (Φ (aInv ξ) * deriv a (aInv ξ) + zeta2 1 1 * Φ (aInv ξ) * Ψ ξ +
          zeta10 1 1 * Φ (aInv ξ) * Ψ ξ + zeta4 1 1 1 * Ψ ξ) * Real.sqrt 3) =
        ∫ ξ in (0 : ℝ)..1, ξ * Real.sqrt 3 :=
      intervalIntegral.integral_congr fun ξ _ ↦ by simp [Ψ, ha_deriv, Φ, aInv]
    rw [hcongr, intervalIntegral.integral_mul_const, hint_id]; ring
  have hval : paper5e7Parenthesized = 3 * Real.sqrt 3 / 2 := by
    dsimp only [paper5e7Parenthesized]; rw [hforc_val, hexp_val]
    simp only [Φ, a, add_zero, one_mul, div_self one_ne_zero, Real.rpow_one]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hsqrt3 : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **Remark 2.4(1)–(4) specializations of Theorem 2.7**:
(1) `Φ(δ) = 1` (Shakoor et al. 2023);
(2) `Φ(δ) = 1, a(δ) = c ≥ 1, Ψ₂ = Ψ₃ = 0, f(δ) = δ, γ₁ = γ₂ = 1, κ = 1` (Gronwall–Bellman);
(3) `Φ(δ) = 1, a(δ) = c ≥ 1, Ψ₁ = 0, f(δ) = δ, κ = 1` (Bainov–Simeonov, Theorem 2.3);
(4) `Φ(δ) = 1, a(δ) = c ≥ 1, Ψ₁ = 0, f(δ) = δ, γ₁ = γ₂ = 1, κ = 1` (Pachpatte). -/
theorem remark_2_4_specializations :
    (∀ {u Ψ₁ Ψ₂ Ψ₃ a f : ℝ → ℝ} {γ₁ γ₂ κ : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₁ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ) →
      ContinuousOn Ψ₂ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) →
      ContDiffOn ℝ 1 a (Ici 0) → MonotoneOn a (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) →
      ContDiffOn ℝ 1 f (Ici 0) → MonotoneOn f (Ici 0) →
      (∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) → (∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) →
      1 ≤ γ₂ → γ₂ ≤ γ₁ → 0 < κ →
      (∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ,
          Ψ₂ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₂) ^ (1 / γ₂)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ (a 0 * Real.exp (∫ s in (0 : ℝ)..δ,
          (zeta1 γ₁ κ * derivWithin f (Ici 0) s * Ψ₁ (f s) +
            zeta9 γ₂ κ * derivWithin f (Ici 0) s * Ψ₂ (f s) +
            zeta3 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s))) +
        ∫ s in (0 : ℝ)..δ, (derivWithin a (Ici 0) s +
            zeta2 γ₁ κ * derivWithin f (Ici 0) s * Ψ₁ (f s) +
            zeta10 γ₂ κ * derivWithin f (Ici 0) s * Ψ₂ (f s) +
            zeta4 γ₁ γ₂ κ * derivWithin f (Ici 0) s * Ψ₃ (f s)) *
          Real.exp (∫ τ in s..δ, (zeta1 γ₁ κ * derivWithin f (Ici 0) τ * Ψ₁ (f τ) +
              zeta9 γ₂ κ * derivWithin f (Ici 0) τ * Ψ₂ (f τ) +
              zeta3 γ₁ γ₂ κ * derivWithin f (Ici 0) τ * Ψ₃ (f τ)))) ^ (1 / γ₁)) ∧
    (∀ {u Ψ₁ : ℝ → ℝ} {c : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₁ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ) → 1 ≤ c →
      (∀ δ ∈ Ici (0 : ℝ), u δ ≤ c + ∫ θ in (0 : ℝ)..δ, Ψ₁ θ * u θ) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ c * Real.exp (∫ s in (0 : ℝ)..δ, Ψ₁ s)) ∧
    (∀ {u Ψ₂ Ψ₃ : ℝ → ℝ} {c γ₁ γ₂ : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₂ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) → 1 ≤ c → 1 ≤ γ₂ → γ₂ ≤ γ₁ →
      (∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ c + ∫ θ in (0 : ℝ)..δ,
        Ψ₂ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₂) ^ (1 / γ₂)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤
        (c * Real.exp (∫ s in (0 : ℝ)..δ, ((1 / γ₂) * Ψ₂ s + (γ₂ / γ₁) * Ψ₃ s)) +
        ∫ s in (0 : ℝ)..δ, (((γ₂ - 1) / γ₂) * Ψ₂ s + ((γ₁ - γ₂) / γ₁) * Ψ₃ s) *
          Real.exp (∫ τ in s..δ, ((1 / γ₂) * Ψ₂ τ + (γ₂ / γ₁) * Ψ₃ τ))) ^ (1 / γ₁)) ∧
    (∀ {u Ψ₂ Ψ₃ : ℝ → ℝ} {c : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₂ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) → 1 ≤ c →
      (∀ δ ∈ Ici (0 : ℝ), u δ ≤ c + ∫ θ in (0 : ℝ)..δ,
        Ψ₂ θ * (u θ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ c * Real.exp (∫ s in (0 : ℝ)..δ, (Ψ₂ s + Ψ₃ s))) := by
  have hid : ContDiffOn ℝ 1 (id : ℝ → ℝ) (Ici 0) := contDiffOn_id (𝕜 := ℝ) (E := ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u Ψ₁ Ψ₂ Ψ₃ a f γ₁ γ₂ κ hu_c hu₀ hΨ₁_c hΨ₁₀ hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀
      ha ha_m ha₁ hf hf_m hf₀ hf_le hγ₂ hγ₁₂ hκ hineq δ hδ
    simpa [derivWithin_const_Ici] using theorem_2_7_direct hu_c hu₀ hΨ₁_c hΨ₁₀ hΨ₂_c hΨ₂₀
      hΨ₃_c hΨ₃₀ ha ha_m ha₁ hf hf_m hf₀ hf_le contDiffOn_const monotoneOn_const
      (fun _ _ ↦ le_rfl) hγ₂ hγ₁₂ hκ (fun s hs ↦ by rw [one_mul]; exact hineq s hs) δ hδ
  · intro u Ψ₁ c hu_c hu₀ hΨ₁_c hΨ₁₀ hc hineq δ hδ
    have h := theorem_2_7_direct hu_c hu₀ hΨ₁_c hΨ₁₀ continuousOn_const (fun _ _ ↦ le_rfl)
      continuousOn_const (fun _ _ ↦ le_rfl) contDiffOn_const monotoneOn_const (fun _ _ ↦ hc)
      hid monotoneOn_id (fun _ h ↦ h) (fun _ _ ↦ le_rfl)
      contDiffOn_const monotoneOn_const (fun _ _ ↦ le_rfl) le_rfl le_rfl zero_lt_one
      (fun s hs ↦ by simpa [Real.rpow_one] using hineq s hs) δ hδ
    simp only [zeta1_one, zeta2_one, zeta3_one, zeta4_one, zeta9_one, zeta10_one,
      sub_self, zero_div, div_self one_ne_zero, zero_mul, mul_zero, add_zero, zero_add,
      derivWithin_const_Ici, intervalIntegral.integral_zero, Real.rpow_one, one_mul, id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ (fun d s ↦ d * Ψ₁ s)] at h
    simpa using h
  · intro u Ψ₂ Ψ₃ c γ₁ γ₂ hu_c hu₀ hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀ hc hγ₂ hγ₁₂ hineq δ hδ
    have h := theorem_2_7_direct hu_c hu₀ continuousOn_const (fun _ _ ↦ le_rfl)
      hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀ contDiffOn_const monotoneOn_const (fun _ _ ↦ hc)
      hid monotoneOn_id (fun _ h ↦ h) (fun _ _ ↦ le_rfl)
      contDiffOn_const monotoneOn_const (fun _ _ ↦ le_rfl) hγ₂ hγ₁₂ zero_lt_one
      (fun s hs ↦ by simpa using hineq s hs) δ hδ
    simp only [zeta3_one, zeta4_one, zeta9_one, zeta10_one, derivWithin_const_Ici,
      mul_zero, zero_add, add_zero, one_mul, id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ
      (fun d s ↦ 0 / 1 + 1 / γ₂ * 1 * d * Ψ₂ s + γ₂ / γ₁ * d * Ψ₃ s)] at h
    refine h.trans_eq (congrArg (· ^ (1 / γ₁)) (congrArg₂ (· + ·) ?_ ?_))
    · exact congrArg (c * Real.exp ·) (intervalIntegral.integral_congr fun s _ ↦ by ring)
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hδ] at hs
      rw [derivWithin_id_Ici hs.1, integral_id_deriv_congr hs.1 hs.2
        (fun d τ ↦ 0 / 1 + 1 / γ₂ * 1 * d * Ψ₂ τ + γ₂ / γ₁ * d * Ψ₃ τ)]
      exact congrArg₂ (· * Real.exp ·) (by ring)
        (intervalIntegral.integral_congr fun τ _ ↦ by ring)
  · intro u Ψ₂ Ψ₃ c hu_c hu₀ hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀ hc hineq δ hδ
    have h := theorem_2_7_direct hu_c hu₀ continuousOn_const (fun _ _ ↦ le_rfl)
      hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀ contDiffOn_const monotoneOn_const (fun _ _ ↦ hc)
      hid monotoneOn_id (fun _ h ↦ h) (fun _ _ ↦ le_rfl)
      contDiffOn_const monotoneOn_const (fun _ _ ↦ le_rfl) le_rfl le_rfl zero_lt_one
      (fun s hs ↦ by simpa [Real.rpow_one] using hineq s hs) δ hδ
    simp only [zeta1_one, zeta2_one, zeta3_one, zeta4_one, zeta9_one, zeta10_one,
      sub_self, zero_div, div_self one_ne_zero, zero_mul, mul_zero, add_zero,
      zero_add, derivWithin_const_Ici, intervalIntegral.integral_zero, Real.rpow_one, one_mul,
      id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ (fun d s ↦ d * Ψ₂ s + d * Ψ₃ s)] at h
    simpa using h

/-- **Joint non-vacuity witness** for `theorem_2_5_inv`, `theorem_2_6_inv`, and
`theorem_2_7_inv`: on the concrete non-degenerate retarded data `u(δ) = 1`, `a(δ) = 1 + δ`,
`Φ(δ) = 1 + δ`, `f(δ) = δ / 2`, `Ψᵢ(δ) = 1`, with exponents `γ₁ = 2`, `γ₂ = 2`, `γ₃ = 1`,
`γ₄ = 1`, and `κ = 1`, every regularity, monotonicity, strict monotonicity, positivity, and
integral inequality hypothesis of Theorems 2.5, 2.6, and 2.7 holds simultaneously. -/
theorem nonlinear_integral_hypotheses_inhabited :
    let u : ℝ → ℝ := fun _ ↦ 1; let a : ℝ → ℝ := fun δ ↦ 1 + δ
    let Φ : ℝ → ℝ := fun δ ↦ 1 + δ; let f : ℝ → ℝ := fun δ ↦ δ / 2
    let Ψ : ℝ → ℝ := fun _ ↦ 1; let γ₁ : ℝ := 2; let γ₂ : ℝ := 2
    let γ₃ : ℝ := 1; let γ₄ : ℝ := 1; let κ : ℝ := 1
    ContinuousOn u (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) ∧
    ContinuousOn Ψ (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ δ) ∧
    ContDiffOn ℝ 1 a (Ici 0) ∧ MonotoneOn a (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) ∧
    ContDiffOn ℝ 1 Φ (Ici 0) ∧ MonotoneOn Φ (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 1 ≤ Φ δ) ∧
    ContDiffOn ℝ 1 f (Ici 0) ∧ StrictMonoOn f (Ici 0) ∧
    (∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) ∧ (∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) ∧
    (∀ s ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) s) ∧
    0 < γ₄ ∧ γ₄ ≤ γ₁ ∧ 1 ≤ γ₂ ∧ γ₂ ≤ γ₁ ∧ 0 ≤ γ₃ ∧ γ₃ < γ₂ ∧ 0 < κ ∧
    (∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ θ * (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) ^ γ₄) ∧
    (∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, (Ψ θ * u θ + Ψ θ)) +
      ∫ θ in (0 : ℝ)..f δ,
        (Ψ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, (Ψ ξ * u ξ ^ γ₂ + Ψ ξ)) ^ (1 / γ₁) +
          Ψ θ)) ∧
    (∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ Φ δ * (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ ξ * u ξ ^ γ₂) ^ (1 / γ₂))) := by
  intro u a Φ f Ψ γ₁ γ₂ γ₃ γ₄ κ
  have ha_cd : ContDiffOn ℝ 1 a (Ici 0) := contDiffOn_const.add contDiffOn_id
  have ha_mono : MonotoneOn a (Ici 0) := fun x _ y _ hxy ↦ by dsimp [a]; linarith
  have ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ := fun δ hδ ↦ by dsimp [a]; linarith [mem_Ici.mp hδ]
  have hf_cd : ContDiffOn ℝ 1 f (Ici 0) := contDiffOn_id.div_const 2
  have hf_strict : StrictMonoOn f (Ici 0) := fun x _ y _ hxy ↦ by dsimp [f]; linarith
  have hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ := fun δ hδ ↦ by dsimp [f]; linarith [mem_Ici.mp hδ]
  have hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ := fun δ hδ ↦ by dsimp [f]; linarith [mem_Ici.mp hδ]
  have hf_pos : ∀ s ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) s := fun s hs ↦ by
    rw [derivWithin_half_Ici hs]; norm_num
  have hint1_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ ∫ θ in (0 : ℝ)..f δ, Ψ θ * u θ := fun δ hδ ↦
    intervalIntegral.integral_nonneg (hf₀ δ hδ) fun _ _ ↦ by norm_num [Ψ, u]
  have hint2_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ ∫ θ in (0 : ℝ)..f δ,
      Ψ θ * (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ ξ * u ξ ^ γ₃) ^ (1 / γ₂) := fun δ hδ ↦
    intervalIntegral.integral_nonneg (hf₀ δ hδ) fun θ hθ ↦ mul_nonneg (by norm_num [Ψ])
      (Real.rpow_nonneg (add_nonneg (by norm_num [u])
        (intervalIntegral.integral_nonneg hθ.1 fun _ _ ↦ by norm_num [Ψ, u])) _)
  have hint3_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ ∫ θ in (0 : ℝ)..f δ, (Ψ θ * u θ + Ψ θ) := fun δ hδ ↦
    intervalIntegral.integral_nonneg (hf₀ δ hδ) fun _ _ ↦ by norm_num [Ψ, u]
  have hint4_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ ∫ θ in (0 : ℝ)..f δ,
      (Ψ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, (Ψ ξ * u ξ ^ γ₂ + Ψ ξ)) ^ (1 / γ₁) + Ψ θ) :=
    fun δ hδ ↦ intervalIntegral.integral_nonneg (hf₀ δ hδ) fun θ hθ ↦ add_nonneg
      (mul_nonneg (by norm_num [Ψ]) (Real.rpow_nonneg (add_nonneg (by norm_num [u])
        (intervalIntegral.integral_nonneg hθ.1 fun _ _ ↦ by norm_num [Ψ, u])) _)) (by norm_num [Ψ])
  have hint5_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ ∫ θ in (0 : ℝ)..f δ,
      Ψ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ ξ * u ξ ^ γ₂) ^ (1 / γ₂) := fun δ hδ ↦
    intervalIntegral.integral_nonneg (hf₀ δ hδ) fun θ hθ ↦ mul_nonneg (by norm_num [Ψ])
      (Real.rpow_nonneg (add_nonneg (by norm_num [u])
        (intervalIntegral.integral_nonneg hθ.1 fun _ _ ↦ by norm_num [Ψ, u])) _)
  refine ⟨continuousOn_const, fun _ _ ↦ zero_le_one, continuousOn_const, fun _ _ ↦ zero_le_one,
    ha_cd, ha_mono, ha₁, ha_cd, ha_mono, ha₁, hf_cd, hf_strict, hf₀, hf_le, hf_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · intro δ hδ
    have hu1 : u δ ^ γ₁ = 1 := by norm_num [u, γ₁]
    rw [hu1]; dsimp only [γ₄]; rw [Real.rpow_one]
    exact (ha₁ δ hδ).trans ((le_add_of_nonneg_right (hint1_nonneg δ hδ)).trans
      (le_add_of_nonneg_right (hint2_nonneg δ hδ)))
  · intro δ hδ
    have hu1 : u δ ^ γ₁ = 1 := by norm_num [u, γ₁]
    rw [hu1]
    exact (ha₁ δ hδ).trans ((le_add_of_nonneg_right (hint3_nonneg δ hδ)).trans
      (le_add_of_nonneg_right (hint4_nonneg δ hδ)))
  · intro δ hδ
    have hu1 : u δ ^ γ₁ = 1 := by norm_num [u, γ₁]
    rw [hu1]
    have hR : 1 ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ, Ψ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ ξ * u ξ ^ γ₂) ^ (1 / γ₂) :=
      (ha₁ δ hδ).trans ((le_add_of_nonneg_right (hint1_nonneg δ hδ)).trans
        (le_add_of_nonneg_right (hint5_nonneg δ hδ)))
    have hmul := mul_le_mul (ha₁ δ hδ) hR zero_le_one (zero_le_one.trans (ha₁ δ hδ))
    simpa only [one_mul] using hmul

end

end Papers.arxiv_2310_06053
