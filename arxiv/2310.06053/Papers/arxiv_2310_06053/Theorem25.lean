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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 2.5 and Remark 2.2 of `arXiv:2310.06053`

Formalizes Theorem 2.5 (`\label{t1}`) and Remark 2.2 of Nagesh Kale, *New Retarded Nonlinear
Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications*
(`arXiv:2310.06053v1`), including the direct `[0, δ]` bound, the sharp `retardedInv` bound on
`[0, f(δ)]`, the zero-lower-limit form `\eqref{e18}` with the corrected `1 / f'(f⁻¹(θ))` factor,
and a sharpness counterexample to the literal `\eqref{e18}` formula.

## Main declarations
- `Papers.«arxiv-2310.06053».theorem_2_5_direct`: Theorem 2.5 (`\label{t1}`, direct `[0, δ]` form).
- `Papers.«arxiv-2310.06053».theorem_2_5_inv_sharp`: sharp `[0, f(δ)]` change-of-variables bound.
- `Papers.«arxiv-2310.06053».theorem_2_5_inv`: corrected `\eqref{e18}` bound with `1 / f'`.
- `Papers.«arxiv-2310.06053».theorem_2_5_counterexample`: sharpness witness for literal
  `\eqref{e18}`.
- `Papers.«arxiv-2310.06053».remark_2_2_specializations`: Remark 2.2(1)–(3) specializations.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 2 (`\label{t1}`, `\eqref{e18}`, and Remark 2.2).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-- **Theorem 2.5 (`\label{t1}`, direct `[0, δ]` form)**:
For nonnegative continuous `u, Ψ₁, Ψ₂, Ψ₃` on `[0, ∞)`, nondecreasing `a, f ∈ C¹([0, ∞))` with
`a δ ≥ 1` and `0 ≤ f δ ≤ δ`, and exponents `0 < γ₄ ≤ γ₁`, `0 ≤ γ₃ < γ₂`, `1 ≤ γ₂`, `κ > 0`, if
`u(δ)^γ₁ ≤ (a(δ) + ∫₀^{f(δ)} Ψ₁(θ) u(θ) dθ +`
`∫₀^{f(δ)} Ψ₂(θ) (u(θ)^γ₂ + ∫₀^θ Ψ₃(ξ) u(ξ)^γ₃ dξ)^{1/γ₂} dθ)^γ₄`,
then `u(δ)` satisfies the sharp `[0, δ]` differential Grönwall bound. (Note: the paper lists
`u' ∈ Cf_{ℝ_+}` as an unused hypothesis and omits `1 ≤ γ₂` used in `v^{γ₂ - 1} ≤ w^{γ₂ - 1}`.) -/
theorem theorem_2_5_direct {u Ψ₁ Ψ₂ Ψ₃ a f : ℝ → ℝ} {γ₁ γ₂ γ₃ γ₄ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (ha_mono : MonotoneOn a (Ici 0))
    (ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf_mono : MonotoneOn f (Ici 0)) (hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) (hγ₄ : 0 < γ₄) (hγ₁₄ : γ₄ ≤ γ₁)
    (hγ₂ : 1 ≤ γ₂) (hγ₃ : 0 ≤ γ₃) (hγ₂₃ : γ₃ < γ₂) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ₂ θ * (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) ^ γ₄) :
    ∀ δ ∈ Ici (0 : ℝ), u δ ≤ ((zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * a 0) ^ (γ₂ - γ₃) *
        Real.exp (∫ s in (0 : ℝ)..δ, zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) * (derivWithin a (Ici 0) s +
          derivWithin f (Ici 0) s * Ψ₁ (f s) + derivWithin f (Ici 0) s * Ψ₂ (f s))) +
      ∫ s in (0 : ℝ)..δ, ((γ₂ - γ₃) / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s) *
        Real.exp (∫ τ in s..δ, zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) * (derivWithin a (Ici 0) τ +
          derivWithin f (Ici 0) τ * Ψ₁ (f τ) + derivWithin f (Ici 0) τ * Ψ₂ (f τ)))) ^
      (1 / (γ₂ - γ₃)) := by
  have hγ₁ : 0 < γ₁ := hγ₄.trans_le hγ₁₄
  have hγ₂_pos : 0 < γ₂ := zero_lt_one.trans_le hγ₂
  have hγ₂₃_pos : 0 < γ₂ - γ₃ := sub_pos.mpr hγ₂₃
  have hζ₈_pos : 0 < zeta8 γ₁ γ₄ κ := zeta8_pos hγ₁ hγ₄ hκ
  have hf_zero : f 0 = 0 := f_zero_eq_zero hf₀ hf_le
  have hf_cont := hf.continuousOn
  have hf'_cont := continuousOn_derivWithin_Ici hf
  have ha'_cont := continuousOn_derivWithin_Ici ha
  let h₁ : ℝ → ℝ := fun θ ↦ Ψ₁ θ * u θ
  let innerW : ℝ → ℝ := fun θ ↦ (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)
  let h₂ : ℝ → ℝ := fun θ ↦ Ψ₂ θ * innerW θ
  have hh₁_cont : ContinuousOn h₁ (Ici 0) := hΨ₁_cont.mul hu_cont
  have hh₁₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₁ θ := fun θ hθ ↦ mul_nonneg (hΨ₁₀ θ hθ) (hu₀ θ hθ)
  have hΨ₃u_cont : ContinuousOn (fun ξ ↦ Ψ₃ ξ * u ξ ^ γ₃) (Ici 0) :=
    hΨ₃_cont.mul (continuousOn_rpow_const_Ici hu_cont hγ₃)
  have hΨ₃u₀ : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ ξ * u ξ ^ γ₃ := fun ξ hξ ↦
    mul_nonneg (hΨ₃₀ ξ hξ) (Real.rpow_nonneg (hu₀ ξ hξ) γ₃)
  have hinnerW_cont : ContinuousOn innerW (Ici 0) :=
    continuousOn_inner_rpow_Ici hu_cont hΨ₃u_cont hγ₂_pos.le (one_div_nonneg.mpr hγ₂_pos.le)
  have hinnerW₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ innerW θ := inner_rpow_nonneg_Ici hu₀ hΨ₃u₀
  have hh₂_cont : ContinuousOn h₂ (Ici 0) := hΨ₂_cont.mul hinnerW_cont
  have hh₂₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₂ θ := fun θ hθ ↦ mul_nonneg (hΨ₂₀ θ hθ) (hinnerW₀ θ hθ)
  let R : ℝ → ℝ := fun δ ↦ a δ + (∫ θ in (0 : ℝ)..f δ, h₁ θ) + ∫ θ in (0 : ℝ)..f δ, h₂ θ
  let v : ℝ → ℝ := fun δ ↦ zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * R δ
  have ha_le_R : ∀ δ ∈ Ici (0 : ℝ), a δ ≤ R δ := retarded_sum_ge_a hh₁₀ hh₂₀ hf₀
  have hR₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ R δ := fun δ hδ ↦ (ha₁ δ hδ).trans (ha_le_R δ hδ)
  have huv : ∀ δ ∈ Ici (0 : ℝ), u δ ≤ v δ := fun δ hδ ↦ by
    have hR0 : 0 ≤ R δ := zero_le_one.trans (hR₁ δ hδ)
    have h1 := rpow_le_rpow_inv_of_rpow_le (hu₀ δ hδ) hγ₁ (hineq δ hδ)
    rw [← Real.rpow_mul hR0, mul_one_div] at h1
    exact h1.trans (rpow_div_le_zeta7_zeta8 hR0 hγ₄.le hγ₁₄ hγ₁.ne' hκ)
  have hv₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ v δ := fun δ hδ ↦
    (one_le_zeta7_add_zeta8_mul (ha₁ δ hδ) hγ₄ hγ₁₄ hκ).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (ha_le_R δ hδ) hζ₈_pos.le) _)
  have hv_mono : MonotoneOn v (Ici 0) := fun δ₁ hδ₁ δ₂ hδ₂ h₁₂ ↦ add_le_add_right
    (mul_le_mul_of_nonneg_left
      (monotoneOn_retarded_sum_Ici ha_mono hf_mono hf₀ hh₁_cont hh₁₀ hh₂_cont hh₂₀ hδ₁ hδ₂ h₁₂)
      hζ₈_pos.le) _
  have hv_cont : ContinuousOn v (Ici 0) := continuousOn_const.add
    (continuousOn_const.mul
      (continuousOn_retarded_sum_Ici ha.continuousOn hf_cont hf₀ hh₁_cont hh₂_cont))
  let v' : ℝ → ℝ := fun s ↦ zeta8 γ₁ γ₄ κ * (derivWithin a (Ici 0) s +
    derivWithin f (Ici 0) s * h₁ (f s) + derivWithin f (Ici 0) s * h₂ (f s))
  have hv_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs ↦ by
    have hR_d := hasDerivWithinAt_retarded_sum_Ici ha hf hf₀ hh₁_cont hh₂_cont hs
    exact (hR_d.const_mul (zeta8 γ₁ γ₄ κ)).const_add (zeta7 γ₁ γ₄ κ)
  let W : ℝ → ℝ := fun s ↦ v s ^ γ₂ + ∫ ξ in (0 : ℝ)..f s, Ψ₃ ξ * v ξ ^ γ₃
  let w : ℝ → ℝ := fun s ↦ W s ^ (1 / γ₂)
  have hΨ₃v_cont : ContinuousOn (fun ξ ↦ Ψ₃ ξ * v ξ ^ γ₃) (Ici 0) :=
    hΨ₃_cont.mul (continuousOn_rpow_const_Ici hv_cont hγ₃)
  have hΨ₃v₀ : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ ξ * v ξ ^ γ₃ := fun ξ hξ ↦
    mul_nonneg (hΨ₃₀ ξ hξ) (Real.rpow_nonneg (zero_le_one.trans (hv₁ ξ hξ)) γ₃)
  have hW_ge_vrpow : ∀ s ∈ Ici (0 : ℝ), v s ^ γ₂ ≤ W s := fun s hs ↦
    le_add_of_nonneg_right (integral_comp_nonneg hΨ₃v₀ hf₀ hs)
  have hW₁ : ∀ s ∈ Ici (0 : ℝ), 1 ≤ W s := fun s hs ↦
    (Real.one_le_rpow (hv₁ s hs) hγ₂_pos.le).trans (hW_ge_vrpow s hs)
  have hvw : ∀ s ∈ Ici (0 : ℝ), v s ≤ w s := fun s hs ↦ by
    dsimp only [w]
    rw [one_div, (Real.rpow_rpow_inv (zero_le_one.trans (hv₁ s hs)) hγ₂_pos.ne').symm]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans (hv₁ s hs)) γ₂)
      (hW_ge_vrpow s hs) (inv_nonneg.mpr hγ₂_pos.le)
  have hw₁ : ∀ s ∈ Ici (0 : ℝ), 1 ≤ w s := fun s hs ↦ (hv₁ s hs).trans (hvw s hs)
  let W' : ℝ → ℝ := fun s ↦
    γ₂ * v s ^ (γ₂ - 1) * v' s + derivWithin f (Ici 0) s * (Ψ₃ (f s) * v (f s) ^ γ₃)
  let w' : ℝ → ℝ := fun s ↦ (1 / γ₂) * W s ^ (1 / γ₂ - 1) * W' s
  have hW_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici 0) s := fun s hs ↦ by
    have h1 := (hasDerivWithinAt_rpow_Ici (p := γ₂) (hv_deriv s hs)
      (zero_lt_one.trans_le (hv₁ s hs))).add
      (hasDerivWithinAt_integral_comp_Ici hΨ₃v_cont hf hf₀ hs)
    dsimp only [W, W']; convert h1 using 1; ring
  have hw_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_rpow_Ici (p := 1 / γ₂) (hW_deriv s hs) (zero_lt_one.trans_le (hW₁ s hs))
  have hf'_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin f (Ici 0) s := fun s hs ↦
    derivWithin_Ici_nonneg_of_monotoneOn hf hf_mono hs
  have ha'_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin a (Ici 0) s := fun s hs ↦
    derivWithin_Ici_nonneg_of_monotoneOn ha ha_mono hs
  have hw_bound : ∀ s ∈ Ici (0 : ℝ), w' s ≤
      zeta8 γ₁ γ₄ κ * (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s * Ψ₁ (f s) +
        derivWithin f (Ici 0) s * Ψ₂ (f s)) * w s +
      (1 / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s) * w s ^ (γ₃ - γ₂ + 1) := by
    intro s hs
    have hfs : f s ∈ Ici 0 := hf₀ s hs
    have hvf_le_v : v (f s) ≤ v s := hv_mono hfs hs (hf_le s hs)
    have huf_le_w : u (f s) ≤ w s := ((huv (f s) hfs).trans hvf_le_v).trans (hvw s hs)
    have hvf_le_w : v (f s) ≤ w s := hvf_le_v.trans (hvw s hs)
    have hinner_le_w : innerW (f s) ≤ w s := by
      refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (hu₀ (f s) hfs) γ₂)
        (intervalIntegral.integral_nonneg hfs fun ξ hξ ↦ hΨ₃u₀ ξ hξ.1)) ?_
        (one_div_nonneg.mpr hγ₂_pos.le)
      exact add_le_add
        (Real.rpow_le_rpow (hu₀ (f s) hfs) ((huv (f s) hfs).trans hvf_le_v) hγ₂_pos.le)
        (intervalIntegral.integral_mono_on hfs
          ((hΨ₃u_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hfs)
          ((hΨ₃v_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hfs)
          fun ξ hξ ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hu₀ ξ hξ.1) (huv ξ hξ.1) hγ₃) (hΨ₃₀ ξ hξ.1))
    have hv'_le : v' s ≤ zeta8 γ₁ γ₄ κ *
        (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s * Ψ₁ (f s) * w s +
          derivWithin f (Ici 0) s * Ψ₂ (f s) * w s) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) hζ₈_pos.le
      · dsimp only [h₁]
        have := mul_le_mul_of_nonneg_left huf_le_w (mul_nonneg (hf'_nn s hs) (hΨ₁₀ (f s) hfs))
        linarith
      · dsimp only [h₂]
        have := mul_le_mul_of_nonneg_left hinner_le_w (mul_nonneg (hf'_nn s hs) (hΨ₂₀ (f s) hfs))
        linarith
    have hv'_nonneg : 0 ≤ v' s := mul_nonneg hζ₈_pos.le
      (add_nonneg (add_nonneg (ha'_nn s hs) (mul_nonneg (hf'_nn s hs) (hh₁₀ (f s) hfs)))
        (mul_nonneg (hf'_nn s hs) (hh₂₀ (f s) hfs)))
    have hW_pos : 0 < W s := zero_lt_one.trans_le (hW₁ s hs)
    have hw_pos : 0 < w s := zero_lt_one.trans_le (hw₁ s hs)
    have hWpow : W s ^ (1 / γ₂ - 1) = w s ^ (1 - γ₂) := by
      dsimp only [w]; rw [← Real.rpow_mul hW_pos.le]; congr 1; field_simp [hγ₂_pos.ne']
    have hW'_le : W' s ≤ γ₂ * w s ^ (γ₂ - 1) * v' s +
        derivWithin f (Ici 0) s * Ψ₃ (f s) * w s ^ γ₃ := by
      dsimp only [W']
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (hv₁ s hs)) (hvw s hs) (sub_nonneg.mpr hγ₂))
        hγ₂_pos.le) hv'_nonneg
      have h2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (hv₁ (f s) hfs)) hvf_le_w hγ₃)
        (mul_nonneg (hf'_nn s hs) (hΨ₃₀ (f s) hfs))
      linarith
    have hpow1 : w s ^ (1 - γ₂) * w s ^ (γ₂ - 1) = 1 := by rw [← Real.rpow_add hw_pos]; simp
    have hpow2 : w s ^ (1 - γ₂) * w s ^ γ₃ = w s ^ (γ₃ - γ₂ + 1) := by
      rw [← Real.rpow_add hw_pos]; congr 1; ring
    have hstep := mul_le_mul_of_nonneg_left hW'_le
      (mul_nonneg (one_div_nonneg.mpr hγ₂_pos.le) (Real.rpow_nonneg hw_pos.le (1 - γ₂)))
    have hdist : (1 / γ₂) * w s ^ (1 - γ₂) *
        (γ₂ * w s ^ (γ₂ - 1) * v' s + derivWithin f (Ici 0) s * Ψ₃ (f s) * w s ^ γ₃) =
        ((1 / γ₂) * γ₂) * (w s ^ (1 - γ₂) * w s ^ (γ₂ - 1)) * v' s +
        (1 / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s) * (w s ^ (1 - γ₂) * w s ^ γ₃) := by ring
    rw [hdist, one_div_mul_cancel hγ₂_pos.ne', hpow1, hpow2, one_mul, one_mul] at hstep
    dsimp only [w']; rw [hWpow]
    have ha_w : derivWithin a (Ici 0) s ≤ derivWithin a (Ici 0) s * w s :=
      le_mul_of_one_le_right (ha'_nn s hs) (hw₁ s hs)
    have hv'_le_w : v' s ≤ zeta8 γ₁ γ₄ κ * (derivWithin a (Ici 0) s +
        derivWithin f (Ici 0) s * Ψ₁ (f s) + derivWithin f (Ici 0) s * Ψ₂ (f s)) * w s := by
      calc v' s ≤ zeta8 γ₁ γ₄ κ * (derivWithin a (Ici 0) s +
            derivWithin f (Ici 0) s * Ψ₁ (f s) * w s +
            derivWithin f (Ici 0) s * Ψ₂ (f s) * w s) := hv'_le
        _ ≤ zeta8 γ₁ γ₄ κ * (derivWithin a (Ici 0) s * w s +
            derivWithin f (Ici 0) s * Ψ₁ (f s) * w s +
            derivWithin f (Ici 0) s * Ψ₂ (f s) * w s) :=
          mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left ha_w _) _) hζ₈_pos.le
        _ = zeta8 γ₁ γ₄ κ * (derivWithin a (Ici 0) s +
            derivWithin f (Ici 0) s * Ψ₁ (f s) + derivWithin f (Ici 0) s * Ψ₂ (f s)) * w s := by
          ring
    exact hstep.trans (add_le_add_left hv'_le_w _)
  let z : ℝ → ℝ := fun s ↦ w s ^ (γ₂ - γ₃)
  let z' : ℝ → ℝ := fun s ↦ (γ₂ - γ₃) * w s ^ (γ₂ - γ₃ - 1) * w' s
  let b : ℝ → ℝ := fun s ↦ zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) * (derivWithin a (Ici 0) s +
    derivWithin f (Ici 0) s * Ψ₁ (f s) + derivWithin f (Ici 0) s * Ψ₂ (f s))
  let g : ℝ → ℝ := fun s ↦ ((γ₂ - γ₃) / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s)
  have hz_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_rpow_Ici (p := γ₂ - γ₃) (hw_deriv s hs) (zero_lt_one.trans_le (hw₁ s hs))
  have hz_ineq : ∀ s ∈ Ici (0 : ℝ), z' s ≤ b s * z s + g s := by
    intro s hs
    have hw_ge_one : 1 ≤ w s := hw₁ s hs
    have hw_pos : 0 < w s := zero_lt_one.trans_le hw_ge_one
    have h1 := mul_le_mul_of_nonneg_left (hw_bound s hs)
      (mul_nonneg hγ₂₃_pos.le (Real.rpow_nonneg hw_pos.le (γ₂ - γ₃ - 1)))
    have hpow_z : w s ^ (γ₂ - γ₃ - 1) * w s = z s := by
      have h : w s ^ (γ₂ - γ₃ - 1) * w s ^ (1 : ℝ) = w s ^ (γ₂ - γ₃) := by
        rw [← Real.rpow_add hw_pos]; simp
      simpa [z] using h
    have hpow_one : w s ^ (γ₂ - γ₃ - 1) * w s ^ (γ₃ - γ₂ + 1) = 1 := by
      rw [← Real.rpow_add hw_pos]; have : γ₂ - γ₃ - 1 + (γ₃ - γ₂ + 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    have heq1 : (γ₂ - γ₃) * w s ^ (γ₂ - γ₃ - 1) *
        (zeta8 γ₁ γ₄ κ * (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s * Ψ₁ (f s) +
          derivWithin f (Ici 0) s * Ψ₂ (f s)) * w s +
        (1 / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s) * w s ^ (γ₃ - γ₂ + 1)) =
        zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) * derivWithin a (Ici 0) s * (w s ^ (γ₂ - γ₃ - 1) * w s) +
        zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
          (derivWithin f (Ici 0) s * Ψ₁ (f s) + derivWithin f (Ici 0) s * Ψ₂ (f s)) *
          (w s ^ (γ₂ - γ₃ - 1) * w s) +
        ((γ₂ - γ₃) / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s) *
          (w s ^ (γ₂ - γ₃ - 1) * w s ^ (γ₃ - γ₂ + 1)) := by ring
    rw [heq1, hpow_z, hpow_one, mul_one] at h1
    have heq2 : b s * z s = zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) * derivWithin a (Ici 0) s * z s +
        zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
          (derivWithin f (Ici 0) s * Ψ₁ (f s) + derivWithin f (Ici 0) s * Ψ₂ (f s)) * z s := by
      simp only [b]; ring
    dsimp only [z']; linarith
  have hW_cont : ContinuousOn W (Ici 0) :=
    (continuousOn_rpow_const_Ici hv_cont hγ₂_pos.le).add
      (continuousOn_integral_comp_Ici hΨ₃v_cont hf_cont hf₀)
  have hw_cont : ContinuousOn w (Ici 0) :=
    continuousOn_rpow_const_Ici hW_cont (one_div_nonneg.mpr hγ₂_pos.le)
  have hv'_cont : ContinuousOn v' (Ici 0) := continuousOn_const.mul ((ha'_cont.add
    (hf'_cont.mul (continuousOn_comp_f_Ici hh₁_cont hf_cont hf₀))).add
    (hf'_cont.mul (continuousOn_comp_f_Ici hh₂_cont hf_cont hf₀)))
  have hW'_cont : ContinuousOn W' (Ici 0) :=
    ((continuousOn_const.mul (continuousOn_rpow_const_Ici hv_cont (sub_nonneg.mpr hγ₂))).mul
      hv'_cont).add (hf'_cont.mul (continuousOn_comp_f_Ici hΨ₃v_cont hf_cont hf₀))
  have hw'_cont : ContinuousOn w' (Ici 0) :=
    (continuousOn_const.mul (hW_cont.rpow_const fun s hs ↦
      Or.inl (zero_lt_one.trans_le (hW₁ s hs)).ne')).mul hW'_cont
  have hz_cont : ContinuousOn z (Ici 0) := continuousOn_rpow_const_Ici hw_cont hγ₂₃_pos.le
  have hz'_cont : ContinuousOn z' (Ici 0) :=
    (continuousOn_const.mul (hw_cont.rpow_const fun s hs ↦
      Or.inl (zero_lt_one.trans_le (hw₁ s hs)).ne')).mul hw'_cont
  have hb_cont : ContinuousOn b (Ici 0) := continuousOn_const.mul ((ha'_cont.add
    (hf'_cont.mul (continuousOn_comp_f_Ici hΨ₁_cont hf_cont hf₀))).add
    (hf'_cont.mul (continuousOn_comp_f_Ici hΨ₂_cont hf_cont hf₀)))
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuousOn_const.mul hf'_cont).mul (continuousOn_comp_f_Ici hΨ₃_cont hf_cont hf₀)
  intro δ hδ
  have hgron := le_mul_exp_add_integral_of_hasDerivAt_le
    (hz_cont.mono Icc_subset_Ici_self) (hz'_cont.mono Icc_subset_Ici_self)
    (hb_cont.mono Icc_subset_Ici_self) (hg_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ mul_nonneg (mul_nonneg hζ₈_pos.le hγ₂₃_pos.le)
      (add_nonneg (add_nonneg (ha'_nn t ht.1)
        (mul_nonneg (hf'_nn t ht.1) (hΨ₁₀ (f t) (hf₀ t ht.1))))
        (mul_nonneg (hf'_nn t ht.1) (hΨ₂₀ (f t) (hf₀ t ht.1)))))
    (fun s hs ↦ (hz_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (fun s hs ↦ hz_ineq s hs.1) δ ⟨hδ, le_rfl⟩
  have huz : u δ ≤ z δ ^ (1 / (γ₂ - γ₃)) := by
    rw [one_div]
    exact ((huv δ hδ).trans (hvw δ hδ)).trans_eq
      (Real.rpow_rpow_inv (zero_le_one.trans (hw₁ δ hδ)) hγ₂₃_pos.ne').symm
  have hz0 : z 0 = (zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * a 0) ^ (γ₂ - γ₃) := by
    have hv0_pos : 0 ≤ v 0 := zero_le_one.trans (hv₁ 0 (mem_Ici.mpr le_rfl))
    simp only [z, w, W, hf_zero, intervalIntegral.integral_same, add_zero]
    rw [one_div, Real.rpow_rpow_inv hv0_pos hγ₂_pos.ne']; simp [v, R, hf_zero]
  rw [hz0] at hgron
  exact huz.trans (Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans (hw₁ δ hδ)) _)
    hgron (one_div_nonneg.mpr hγ₂₃_pos.le))

/-- **Theorem 2.5 (`\label{t1}`, sharp `retardedInv` form on `[0, f(δ)]`)**:
When `f` is strictly increasing on `[0, ∞)` with `f(0) = 0` and `f'(s) > 0`, changing variables
`θ = f(s)` in `theorem_2_5_direct` yields the sharp `[0, f(δ)]` bound with inner integral
`∫_ξ^{f(δ)}` and factor `1 / f'(f⁻¹(θ))` on `a'(f⁻¹(θ))`. -/
theorem theorem_2_5_inv_sharp {u Ψ₁ Ψ₂ Ψ₃ a f : ℝ → ℝ} {γ₁ γ₂ γ₃ γ₄ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (ha_mono : MonotoneOn a (Ici 0))
    (ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf_strict : StrictMonoOn f (Ici 0)) (hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hf_deriv_pos : ∀ s ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) s)
    (hγ₄ : 0 < γ₄) (hγ₁₄ : γ₄ ≤ γ₁) (hγ₂ : 1 ≤ γ₂) (hγ₃ : 0 ≤ γ₃) (hγ₂₃ : γ₃ < γ₂)
    (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ₂ θ * (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) ^ γ₄) :
    ∀ δ ∈ Ici (0 : ℝ), u δ ≤ ((zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * a 0) ^ (γ₂ - γ₃) *
        Real.exp (∫ θ in (0 : ℝ)..f δ, zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
          (derivWithin a (Ici 0) (retardedInv f θ) /
            derivWithin f (Ici 0) (retardedInv f θ) + Ψ₁ θ + Ψ₂ θ)) +
      ∫ ξ in (0 : ℝ)..f δ, ((γ₂ - γ₃) / γ₂) * Ψ₃ ξ *
        Real.exp (∫ θ in ξ..f δ, zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
          (derivWithin a (Ici 0) (retardedInv f θ) /
            derivWithin f (Ici 0) (retardedInv f θ) + Ψ₁ θ + Ψ₂ θ))) ^ (1 / (γ₂ - γ₃)) := by
  have hf_zero : f 0 = 0 := f_zero_eq_zero hf₀ hf_le
  have hdir := theorem_2_5_direct hu_cont hu₀ hΨ₁_cont hΨ₁₀ hΨ₂_cont hΨ₂₀ hΨ₃_cont hΨ₃₀
    ha ha_mono ha₁ hf hf_strict.monotoneOn hf₀ hf_le hγ₄ hγ₁₄ hγ₂ hγ₃ hγ₂₃ hκ hineq
  let b : ℝ → ℝ := fun s ↦ zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
    (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s * Ψ₁ (f s) +
      derivWithin f (Ici 0) s * Ψ₂ (f s))
  let bInv : ℝ → ℝ := fun θ ↦ zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
    (derivWithin a (Ici 0) (retardedInv f θ) /
      derivWithin f (Ici 0) (retardedInv f θ) + Ψ₁ θ + Ψ₂ θ)
  let g : ℝ → ℝ := fun s ↦ ((γ₂ - γ₃) / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s)
  let gInv : ℝ → ℝ := fun ξ ↦ ((γ₂ - γ₃) / γ₂) * Ψ₃ ξ
  intro δ hδ
  have hbInv_cont : ContinuousOn bInv (Icc 0 (f δ)) :=
    continuousOn_const.mul
      (((continuousOn_div_derivWithin_retardedInv ha hf hf_strict hf_zero hf_deriv_pos hδ).add
        (hΨ₁_cont.mono Icc_subset_Ici_self)).add (hΨ₂_cont.mono Icc_subset_Ici_self))
  have hgInv_cont : ContinuousOn gInv (Icc 0 (f δ)) :=
    continuousOn_const.mul (hΨ₃_cont.mono Icc_subset_Ici_self)
  have hb_match : ∀ t ∈ Icc 0 δ, bInv (f t) * derivWithin f (Ici 0) t = b t := fun t ht ↦ by
    have hft_ne : derivWithin f (Ici 0) t ≠ 0 := (hf_deriv_pos t ht.1).ne'
    simp only [bInv, b, retardedInv_apply_eq hf_strict ht.1]; field_simp [hft_ne]
  have hg_match : ∀ s ∈ Icc 0 δ, gInv (f s) * derivWithin f (Ici 0) s = g s := fun s _ ↦ by
    simp only [gInv, g]; ring
  have hexp_eq :=
    integral_exp_retardedInv_eq hf hf_strict hf_zero ⟨le_rfl, hδ⟩ hbInv_cont hb_match
  rw [hf_zero] at hexp_eq
  have hforc_eq := integral_forcing_exp_retardedInv_eq hf hf_strict hf_zero hδ hbInv_cont
    hgInv_cont hb_match hg_match
  calc u δ ≤ ((zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * a 0) ^ (γ₂ - γ₃) *
        Real.exp (∫ s in (0 : ℝ)..δ, b s) +
      ∫ s in (0 : ℝ)..δ, g s * Real.exp (∫ τ in s..δ, b τ)) ^ (1 / (γ₂ - γ₃)) := hdir δ hδ
    _ = ((zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * a 0) ^ (γ₂ - γ₃) *
        Real.exp (∫ θ in (0 : ℝ)..f δ, bInv θ) +
      ∫ ξ in (0 : ℝ)..f δ, gInv ξ * Real.exp (∫ θ in ξ..f δ, bInv θ)) ^ (1 / (γ₂ - γ₃)) := by
      rw [hexp_eq, hforc_eq]

/-- **Theorem 2.5 (`\label{t1}`, zero-lower-limit form `\eqref{e18}` with corrected `1 / f'`)**:
Deduces the paper's zero-lower-limit outer exponential in `\eqref{e18}` from
`theorem_2_5_inv_sharp` by monotonicity of the nonnegative exponential integrand on `[0, ξ]`. -/
theorem theorem_2_5_inv {u Ψ₁ Ψ₂ Ψ₃ a f : ℝ → ℝ} {γ₁ γ₂ γ₃ γ₄ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (ha_mono : MonotoneOn a (Ici 0))
    (ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf_strict : StrictMonoOn f (Ici 0)) (hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hf_deriv_pos : ∀ s ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) s)
    (hγ₄ : 0 < γ₄) (hγ₁₄ : γ₄ ≤ γ₁) (hγ₂ : 1 ≤ γ₂) (hγ₃ : 0 ≤ γ₃) (hγ₂₃ : γ₃ < γ₂)
    (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ₂ θ * (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) ^ γ₄) :
    ∀ δ ∈ Ici (0 : ℝ), u δ ≤ ((zeta7 γ₁ γ₄ κ + zeta8 γ₁ γ₄ κ * a 0) ^ (γ₂ - γ₃) *
        Real.exp (∫ θ in (0 : ℝ)..f δ, zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
          (derivWithin a (Ici 0) (retardedInv f θ) /
            derivWithin f (Ici 0) (retardedInv f θ) + Ψ₁ θ + Ψ₂ θ)) +
      ∫ ξ in (0 : ℝ)..f δ, ((γ₂ - γ₃) / γ₂) * Ψ₃ ξ *
        Real.exp (∫ θ in (0 : ℝ)..f δ, zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
          (derivWithin a (Ici 0) (retardedInv f θ) /
            derivWithin f (Ici 0) (retardedInv f θ) + Ψ₁ θ + Ψ₂ θ))) ^ (1 / (γ₂ - γ₃)) := by
  have hγ₁ : 0 < γ₁ := hγ₄.trans_le hγ₁₄
  have hγ₂_pos : 0 < γ₂ := zero_lt_one.trans_le hγ₂
  have hγ₂₃_pos : 0 < γ₂ - γ₃ := sub_pos.mpr hγ₂₃
  have hζ₈_pos : 0 < zeta8 γ₁ γ₄ κ := zeta8_pos hγ₁ hγ₄ hκ
  have hf_zero : f 0 = 0 := f_zero_eq_zero hf₀ hf_le
  have hsharp := theorem_2_5_inv_sharp hu_cont hu₀ hΨ₁_cont hΨ₁₀ hΨ₂_cont hΨ₂₀ hΨ₃_cont hΨ₃₀
    ha ha_mono ha₁ hf hf_strict hf₀ hf_le hf_deriv_pos hγ₄ hγ₁₄ hγ₂ hγ₃ hγ₂₃ hκ hineq
  let bInv : ℝ → ℝ := fun θ ↦ zeta8 γ₁ γ₄ κ * (γ₂ - γ₃) *
    (derivWithin a (Ici 0) (retardedInv f θ) /
      derivWithin f (Ici 0) (retardedInv f θ) + Ψ₁ θ + Ψ₂ θ)
  intro δ hδ
  have hinv_mem : ∀ θ ∈ Icc 0 (f δ), retardedInv f θ ∈ Ici 0 := fun θ hθ ↦
    (retardedInv_mem_Icc hf.continuousOn hf_strict hf_zero hδ hθ).1
  have hbInv_cont : ContinuousOn bInv (Icc 0 (f δ)) :=
    continuousOn_const.mul
      (((continuousOn_div_derivWithin_retardedInv ha hf hf_strict hf_zero hf_deriv_pos hδ).add
        (hΨ₁_cont.mono Icc_subset_Ici_self)).add (hΨ₂_cont.mono Icc_subset_Ici_self))
  have hbInv_nonneg : ∀ θ ∈ Icc 0 (f δ), 0 ≤ bInv θ := fun θ hθ ↦
    mul_nonneg (mul_nonneg hζ₈_pos.le hγ₂₃_pos.le)
      (add_nonneg (add_nonneg
        (div_nonneg (derivWithin_Ici_nonneg_of_monotoneOn ha ha_mono (hinv_mem θ hθ))
          (hf_deriv_pos _ (hinv_mem θ hθ)).le)
        (hΨ₁₀ θ hθ.1)) (hΨ₂₀ θ hθ.1))
  have hbInv_int : IntervalIntegrable bInv volume 0 (f δ) :=
    hbInv_cont.intervalIntegrable_of_Icc (hf₀ δ hδ)
  have hint_le : (∫ ξ in (0 : ℝ)..f δ, ((γ₂ - γ₃) / γ₂) * Ψ₃ ξ *
      Real.exp (∫ θ in ξ..f δ, bInv θ)) ≤
      ∫ ξ in (0 : ℝ)..f δ, ((γ₂ - γ₃) / γ₂) * Ψ₃ ξ *
        Real.exp (∫ θ in (0 : ℝ)..f δ, bInv θ) := by
    refine intervalIntegral.integral_mono_on (hf₀ δ hδ)
      (((continuousOn_const.mul (hΨ₃_cont.mono Icc_subset_Ici_self)).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_integral_right_Icc (hf₀ δ hδ) hbInv_cont))).intervalIntegrable_of_Icc
        (hf₀ δ hδ))
      (((continuousOn_const.mul (hΨ₃_cont.mono Icc_subset_Ici_self)).mul
        continuousOn_const).intervalIntegrable_of_Icc (hf₀ δ hδ))
      fun ξ hξ ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (div_nonneg hγ₂₃_pos.le hγ₂_pos.le) (hΨ₃₀ ξ hξ.1))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hbInv_int.mono_set (by
        rw [uIcc_of_le hξ.1, uIcc_of_le (hf₀ δ hδ)]; exact Icc_subset_Icc_right hξ.2))
      (hbInv_int.mono_set (by
        rw [uIcc_of_le hξ.2, uIcc_of_le (hf₀ δ hδ)]; exact Icc_subset_Icc_left hξ.1))
    have h0ξ : 0 ≤ ∫ θ in (0 : ℝ)..ξ, bInv θ :=
      intervalIntegral.integral_nonneg hξ.1 fun θ hθ ↦ hbInv_nonneg θ ⟨hθ.1, hθ.2.trans hξ.2⟩
    linarith
  refine (hsharp δ hδ).trans (Real.rpow_le_rpow ?_ (add_le_add_right hint_le _)
    (one_div_nonneg.mpr hγ₂₃_pos.le))
  refine add_nonneg (mul_nonneg (Real.rpow_nonneg ?_ _) (Real.exp_nonneg _))
    (intervalIntegral.integral_nonneg (hf₀ δ hδ) fun ξ hξ ↦
      mul_nonneg (mul_nonneg (div_nonneg hγ₂₃_pos.le hγ₂_pos.le) (hΨ₃₀ ξ hξ.1))
        (Real.exp_nonneg _))
  linarith [one_le_zeta7_add_zeta8_mul (ha₁ 0 (mem_Ici.mpr le_rfl)) hγ₄ hγ₁₄ hκ]

/-- **Sharpness counterexample to literal `\eqref{e18}` in Theorem 2.5**:
With `γ₁ = γ₄ = 1`, `γ₂ = 2`, `γ₃ = 1`, `κ = 1`, `Ψ₁ = Ψ₂ = Ψ₃ = 0`, `a(δ) = 1 + δ`,
`f(δ) = δ / 2`, and `u(δ) = 1 + δ`, every hypothesis of Theorem 2.5 holds, `u(2) = 3`, whereas
the paper's literal `\eqref{e18}` without `1 / f'(f⁻¹(θ))` evaluates at `δ = 2` to
`exp 1 < 3`. -/
theorem theorem_2_5_counterexample :
    let u : ℝ → ℝ := fun δ ↦ 1 + δ; let a : ℝ → ℝ := fun δ ↦ 1 + δ
    let f : ℝ → ℝ := fun δ ↦ δ / 2; let Ψ : ℝ → ℝ := fun _ ↦ 0
    (∀ δ ∈ Ici (0 : ℝ), u δ ^ (1 : ℝ) ≤ (a δ + (∫ θ in (0 : ℝ)..f δ, Ψ θ * u θ) +
      ∫ θ in (0 : ℝ)..f δ,
        Ψ θ * (u θ ^ (2 : ℝ) + ∫ ξ in (0 : ℝ)..θ, Ψ θ * u ξ ^ (1 : ℝ)) ^
          (1 / (2 : ℝ))) ^ (1 : ℝ)) ∧ u 2 = 3 ∧
    ((zeta7 1 1 1 + zeta8 1 1 1 * a 0) ^ ((2 : ℝ) - 1) *
        Real.exp (∫ θ in (0 : ℝ)..f 2, zeta8 1 1 1 * ((2 : ℝ) - 1) *
          (derivWithin a (Ici 0) (retardedInv f θ) + Ψ θ + Ψ θ)) +
      ∫ ξ in (0 : ℝ)..f 2, (((2 : ℝ) - 1) / 2) * Ψ ξ *
        Real.exp (∫ θ in (0 : ℝ)..f 2, zeta8 1 1 1 * ((2 : ℝ) - 1) *
          (derivWithin a (Ici 0) (retardedInv f θ) + Ψ θ + Ψ θ))) ^ (1 / ((2 : ℝ) - 1)) <
      u 2 := by
  intro u a f Ψ
  refine ⟨fun δ _ ↦ by simp [u, a, Ψ], by norm_num [u], ?_⟩
  have hf2 : f 2 = 1 := by norm_num [f]
  have hf_strict : StrictMonoOn f (Ici 0) := fun x _ y _ hxy ↦ by dsimp [f]; linarith
  have hint : (∫ θ in (0 : ℝ)..1, zeta8 1 1 1 * ((2 : ℝ) - 1) *
      (derivWithin a (Ici 0) (retardedInv f θ) + Ψ θ + Ψ θ)) = 1 := by
    have hcongr : (∫ θ in (0 : ℝ)..1, zeta8 1 1 1 * ((2 : ℝ) - 1) *
        (derivWithin a (Ici 0) (retardedInv f θ) + Ψ θ + Ψ θ)) =
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hθ
      have h2θ : 0 ≤ 2 * θ := by linarith [hθ.1]
      have hinv_eq : retardedInv f θ = 2 * θ := by
        have h : f (2 * θ) = θ := by dsimp [f]; ring
        conv_lhs => rw [← h]
        exact retardedInv_apply_eq hf_strict h2θ
      dsimp only [a]
      simp [zeta8_one, Ψ, hinv_eq, derivWithin_one_add_Ici h2θ]; norm_num
    rw [hcongr]; norm_num
  rw [hf2, hint]
  simp only [zeta7_one, zeta8_one, sub_self, zero_div, div_self one_ne_zero, zero_add, one_mul]
  norm_num [a, u]
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one] at hb
  rw [abs_le] at hb; norm_num at hb; linarith

/-- **Remark 2.2(1)–(3) specializations of Theorem 2.5**:
(1) `γ₁ = γ₄ = 1, κ = 1` (Shakoor et al. 2023, Theorem 2.1);
(2) `a(δ) = c ≥ 1, Ψ₂ = Ψ₃ = 0, γ₁ = γ₄ = 1, f(δ) = δ, κ = 1` (Gronwall–Bellman);
(3) `a(δ) = c ≥ 1, Ψ₁ = 0, γ₁ = γ₄ = 1, f(δ) = δ, κ = 1` (Bainov–Simeonov, Theorem 2.3). -/
theorem remark_2_2_specializations :
    (∀ {u Ψ₁ Ψ₂ Ψ₃ a f : ℝ → ℝ} {γ₂ γ₃ : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₁ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ) →
      ContinuousOn Ψ₂ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) →
      ContDiffOn ℝ 1 a (Ici 0) → MonotoneOn a (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) →
      ContDiffOn ℝ 1 f (Ici 0) → MonotoneOn f (Ici 0) →
      (∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) → (∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) →
      1 ≤ γ₂ → 0 ≤ γ₃ → γ₃ < γ₂ →
      (∀ δ ∈ Ici (0 : ℝ), u δ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ,
          Ψ₂ θ * (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ (a 0 ^ (γ₂ - γ₃) *
          Real.exp (∫ s in (0 : ℝ)..δ, (γ₂ - γ₃) *
            (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s * Ψ₁ (f s) +
              derivWithin f (Ici 0) s * Ψ₂ (f s))) +
        ∫ s in (0 : ℝ)..δ, ((γ₂ - γ₃) / γ₂) * derivWithin f (Ici 0) s * Ψ₃ (f s) *
          Real.exp (∫ τ in s..δ, (γ₂ - γ₃) * (derivWithin a (Ici 0) τ +
            derivWithin f (Ici 0) τ * Ψ₁ (f τ) + derivWithin f (Ici 0) τ * Ψ₂ (f τ)))) ^
        (1 / (γ₂ - γ₃))) ∧
    (∀ {u Ψ₁ : ℝ → ℝ} {c : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₁ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ) → 1 ≤ c →
      (∀ δ ∈ Ici (0 : ℝ), u δ ≤ c + ∫ θ in (0 : ℝ)..δ, Ψ₁ θ * u θ) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ c * Real.exp (∫ s in (0 : ℝ)..δ, Ψ₁ s)) ∧
    (∀ {u Ψ₂ Ψ₃ : ℝ → ℝ} {c γ₂ γ₃ : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₂ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) →
      1 ≤ c → 1 ≤ γ₂ → 0 ≤ γ₃ → γ₃ < γ₂ →
      (∀ δ ∈ Ici (0 : ℝ), u δ ≤ c + ∫ θ in (0 : ℝ)..δ,
        Ψ₂ θ * (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤
        (c ^ (γ₂ - γ₃) * Real.exp (∫ s in (0 : ℝ)..δ, (γ₂ - γ₃) * Ψ₂ s) +
        ∫ s in (0 : ℝ)..δ, ((γ₂ - γ₃) / γ₂) * Ψ₃ s *
          Real.exp (∫ τ in s..δ, (γ₂ - γ₃) * Ψ₂ τ)) ^ (1 / (γ₂ - γ₃))) := by
  have hid : ContDiffOn ℝ 1 (id : ℝ → ℝ) (Ici 0) := contDiffOn_id (𝕜 := ℝ) (E := ℝ)
  refine ⟨?_, ?_, ?_⟩
  · intro u Ψ₁ Ψ₂ Ψ₃ a f γ₂ γ₃ hu_c hu₀ hΨ₁_c hΨ₁₀ hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀
      ha ha_m ha₁ hf hf_m hf₀ hf_le hγ₂ hγ₃ hγ₂₃ hineq δ hδ
    simpa [zeta7_one, zeta8_one] using theorem_2_5_direct hu_c hu₀ hΨ₁_c hΨ₁₀ hΨ₂_c hΨ₂₀
      hΨ₃_c hΨ₃₀ ha ha_m ha₁ hf hf_m hf₀ hf_le zero_lt_one le_rfl hγ₂ hγ₃ hγ₂₃ zero_lt_one
      (fun s hs ↦ by simpa [Real.rpow_one] using hineq s hs) δ hδ
  · intro u Ψ₁ c hu_c hu₀ hΨ₁_c hΨ₁₀ hc hineq δ hδ
    have h := theorem_2_5_direct hu_c hu₀ hΨ₁_c hΨ₁₀ continuousOn_const (fun _ _ ↦ le_rfl)
      continuousOn_const (fun _ _ ↦ le_rfl) contDiffOn_const monotoneOn_const (fun _ _ ↦ hc)
      hid monotoneOn_id (fun _ h ↦ h) (fun _ _ ↦ le_rfl) zero_lt_one le_rfl
      (by norm_num : (1 : ℝ) ≤ 2) zero_le_one (by norm_num : (1 : ℝ) < 2) zero_lt_one
      (fun s hs ↦ by simpa [Real.rpow_one] using hineq s hs) δ hδ
    simp only [zeta7_one, zeta8_one, sub_self, zero_div, div_self one_ne_zero, zero_add,
      one_mul, zero_mul, mul_zero, intervalIntegral.integral_zero, add_zero,
      derivWithin_const_Ici, id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ (fun d s ↦ (2 - 1) * (d * Ψ₁ s))] at h
    norm_num at h; exact h
  · intro u Ψ₂ Ψ₃ c γ₂ γ₃ hu_c hu₀ hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀ hc hγ₂ hγ₃ hγ₂₃ hineq δ hδ
    have h := theorem_2_5_direct hu_c hu₀ continuousOn_const (fun _ _ ↦ le_rfl)
      hΨ₂_c hΨ₂₀ hΨ₃_c hΨ₃₀ contDiffOn_const monotoneOn_const (fun _ _ ↦ hc) hid monotoneOn_id
      (fun _ h ↦ h) (fun _ _ ↦ le_rfl) zero_lt_one le_rfl hγ₂ hγ₃ hγ₂₃ zero_lt_one
      (fun s hs ↦ by simpa using hineq s hs) δ hδ
    simp only [zeta7_one, zeta8_one, sub_self, zero_div, div_self one_ne_zero, zero_add, one_mul,
      derivWithin_const_Ici, mul_zero, add_zero, id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ (fun d s ↦ (γ₂ - γ₃) * (d * Ψ₂ s))] at h
    refine h.trans_eq (congrArg (· ^ (1 / (γ₂ - γ₃))) (congrArg₂ (· + ·) ?_ ?_))
    · exact congrArg (c ^ (γ₂ - γ₃) * Real.exp ·)
        (intervalIntegral.integral_congr fun s _ ↦ by ring)
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hδ] at hs; rw [derivWithin_id_Ici hs.1,
        integral_id_deriv_congr hs.1 hs.2 (fun d τ ↦ (γ₂ - γ₃) * (d * Ψ₂ τ))]
      exact congrArg₂ (· * Real.exp ·) (by ring)
        (intervalIntegral.integral_congr fun τ _ ↦ by ring)

end

end Papers.arxiv_2310_06053
