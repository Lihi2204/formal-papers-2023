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
# Theorem 2.6 and Remark 2.3 of `arXiv:2310.06053`

Formalizes Theorem 2.6 (`\label{t4}`) and Remark 2.3 of Nagesh Kale, *New Retarded Nonlinear
Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications*
(`arXiv:2310.06053v1`), including the direct `[0, δ]` bound, the `retardedInv` form `\eqref{4e7}`
with the corrected outer exponent `1 / γ₁` and `1 / f'(f⁻¹(ξ))` factor, a sharpness counterexample
to the literal `\eqref{4e7}` formula, and Remark 2.3(1)–(4).

## Main declarations
- `Papers.«arxiv-2310.06053».theorem_2_6_direct`: Theorem 2.6 (`\label{t4}`, direct `[0, δ]` form).
- `Papers.«arxiv-2310.06053».theorem_2_6_inv`: corrected `\eqref{4e7}` bound with `1 / γ₁` and
  `1 / f'`.
- `Papers.«arxiv-2310.06053».theorem_2_6_counterexample`: sharpness witness for literal
  `\eqref{4e7}`.
- `Papers.«arxiv-2310.06053».remark_2_3_specializations`: Remark 2.3(1)–(4) specializations.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 2 (`\label{t4}`, `\eqref{4e7}`, and Remark 2.3).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-- **Theorem 2.6 (`\label{t4}`, direct `[0, δ]` form with corrected outer exponent `1 / γ₁`)**:
For nonnegative continuous `u, Ψ₁, ..., Ψ₆` on `[0, ∞)`, nondecreasing `a, f ∈ C¹([0, ∞))` with
`a δ ≥ 1` and `0 ≤ f δ ≤ δ`, and exponents `1 ≤ γ₂ ≤ γ₁`, `κ > 0`, if
`u(δ)^γ₁ ≤ a(δ) + ∫₀^{f(δ)} (Ψ₁(θ) u(θ) + Ψ₂(θ)) dθ +`
`∫₀^{f(δ)} (Ψ₃(θ) (u(θ)^γ₁ + ∫₀^θ (Ψ₄(ξ) u(ξ)^γ₂ + Ψ₅(ξ)) dξ)^{1/γ₁} + Ψ₆(θ)) dθ`,
then `u(δ)` satisfies the explicit `[0, δ]` linear-exponential bound raised to `1 / γ₁`. -/
theorem theorem_2_6_direct {u Ψ₁ Ψ₂ Ψ₃ Ψ₄ Ψ₅ Ψ₆ a f : ℝ → ℝ} {γ₁ γ₂ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (hΨ₄_cont : ContinuousOn Ψ₄ (Ici 0)) (hΨ₄₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₄ δ)
    (hΨ₅_cont : ContinuousOn Ψ₅ (Ici 0)) (hΨ₅₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₅ δ)
    (hΨ₆_cont : ContinuousOn Ψ₆ (Ici 0)) (hΨ₆₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₆ δ)
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (ha_mono : MonotoneOn a (Ici 0))
    (ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_mono : MonotoneOn f (Ici 0))
    (hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) (hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hγ₂ : 1 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, (Ψ₁ θ * u θ + Ψ₂ θ)) +
      ∫ θ in (0 : ℝ)..f δ,
        (Ψ₃ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, (Ψ₄ ξ * u ξ ^ γ₂ + Ψ₅ ξ)) ^ (1 / γ₁) +
          Ψ₆ θ)) :
    ∀ δ ∈ Ici (0 : ℝ), u δ ≤ (a 0 * Real.exp (∫ s in (0 : ℝ)..δ, derivWithin f (Ici 0) s *
        (zeta1 γ₁ κ * Ψ₁ (f s) + zeta1 γ₁ κ * Ψ₃ (f s) + zeta3 γ₁ γ₂ κ * Ψ₄ (f s))) +
      ∫ s in (0 : ℝ)..δ, (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s *
        (zeta2 γ₁ κ * Ψ₁ (f s) + Ψ₂ (f s) + zeta2 γ₁ κ * Ψ₃ (f s) +
          Ψ₆ (f s) + zeta4 γ₁ γ₂ κ * Ψ₄ (f s) + Ψ₅ (f s))) *
        Real.exp (∫ τ in s..δ, derivWithin f (Ici 0) τ *
          (zeta1 γ₁ κ * Ψ₁ (f τ) + zeta1 γ₁ κ * Ψ₃ (f τ) + zeta3 γ₁ γ₂ κ * Ψ₄ (f τ)))) ^
      (1 / γ₁) := by
  have hγ₁ : 1 ≤ γ₁ := hγ₂.trans hγ₁₂
  have hγ₁_pos : 0 < γ₁ := zero_lt_one.trans_le hγ₁
  have hγ₂_pos : 0 < γ₂ := zero_lt_one.trans_le hγ₂
  have hf_zero : f 0 = 0 := f_zero_eq_zero hf₀ hf_le
  have hf_cont := hf.continuousOn
  have hf'_cont := continuousOn_derivWithin_Ici hf
  have ha'_cont := continuousOn_derivWithin_Ici ha
  let h₁ : ℝ → ℝ := fun θ ↦ Ψ₁ θ * u θ + Ψ₂ θ
  let h₄u : ℝ → ℝ := fun ξ ↦ Ψ₄ ξ * u ξ ^ γ₂ + Ψ₅ ξ
  let innerW : ℝ → ℝ := fun θ ↦ (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, h₄u ξ) ^ (1 / γ₁)
  let h₃ : ℝ → ℝ := fun θ ↦ Ψ₃ θ * innerW θ + Ψ₆ θ
  have hh₁_cont : ContinuousOn h₁ (Ici 0) := (hΨ₁_cont.mul hu_cont).add hΨ₂_cont
  have hh₁₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₁ θ := fun θ hθ ↦
    add_nonneg (mul_nonneg (hΨ₁₀ θ hθ) (hu₀ θ hθ)) (hΨ₂₀ θ hθ)
  have hh₄u_cont : ContinuousOn h₄u (Ici 0) :=
    (hΨ₄_cont.mul (continuousOn_rpow_const_Ici hu_cont hγ₂_pos.le)).add hΨ₅_cont
  have hh₄u₀ : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ h₄u ξ := fun ξ hξ ↦
    add_nonneg (mul_nonneg (hΨ₄₀ ξ hξ) (Real.rpow_nonneg (hu₀ ξ hξ) γ₂)) (hΨ₅₀ ξ hξ)
  have hinnerW_cont : ContinuousOn innerW (Ici 0) := continuousOn_rpow_const_Ici
    ((continuousOn_rpow_const_Ici hu_cont hγ₁_pos.le).add (continuousOn_integral_Ici hh₄u_cont))
    (one_div_nonneg.mpr hγ₁_pos.le)
  have hinnerW₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ innerW θ := fun θ hθ ↦
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (hu₀ θ hθ) γ₁)
      (intervalIntegral.integral_nonneg hθ fun ξ hξ ↦ hh₄u₀ ξ hξ.1)) _
  have hh₃_cont : ContinuousOn h₃ (Ici 0) := (hΨ₃_cont.mul hinnerW_cont).add hΨ₆_cont
  have hh₃₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₃ θ := fun θ hθ ↦
    add_nonneg (mul_nonneg (hΨ₃₀ θ hθ) (hinnerW₀ θ hθ)) (hΨ₆₀ θ hθ)
  let v : ℝ → ℝ := fun δ ↦ a δ + (∫ θ in (0 : ℝ)..f δ, h₁ θ) + ∫ θ in (0 : ℝ)..f δ, h₃ θ
  have hv₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ v δ := fun δ hδ ↦ by
    linarith [ha₁ δ hδ, integral_comp_nonneg hh₁₀ hf₀ hδ, integral_comp_nonneg hh₃₀ hf₀ hδ]
  have hv_mono : MonotoneOn v (Ici 0) := fun δ₁ hδ₁ δ₂ hδ₂ h₁₂ ↦
    add_le_add (add_le_add (ha_mono hδ₁ hδ₂ h₁₂)
      (monotoneOn_integral_comp_Ici hh₁_cont hh₁₀ hf_mono hf₀ hδ₁ hδ₂ h₁₂))
      (monotoneOn_integral_comp_Ici hh₃_cont hh₃₀ hf_mono hf₀ hδ₁ hδ₂ h₁₂)
  have hv_cont : ContinuousOn v (Ici 0) :=
    (ha.continuousOn.add (continuousOn_integral_comp_Ici hh₁_cont hf_cont hf₀)).add
      (continuousOn_integral_comp_Ici hh₃_cont hf_cont hf₀)
  have huv₁ : ∀ δ ∈ Ici (0 : ℝ), u δ ≤ v δ ^ (1 / γ₁) := fun δ hδ ↦
    rpow_le_rpow_inv_of_rpow_le (hu₀ δ hδ) hγ₁_pos (hineq δ hδ)
  have huv₂ : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₂ ≤ v δ ^ (γ₂ / γ₁) := fun δ hδ ↦
    (Real.rpow_le_rpow (hu₀ δ hδ) (huv₁ δ hδ) hγ₂_pos.le).trans_eq (by
      rw [← Real.rpow_mul (zero_le_one.trans (hv₁ δ hδ)), one_div_mul_eq_div])
  let h₄v : ℝ → ℝ := fun ξ ↦ Ψ₄ ξ * v ξ ^ (γ₂ / γ₁) + Ψ₅ ξ
  let w : ℝ → ℝ := fun δ ↦ v δ + ∫ ξ in (0 : ℝ)..f δ, h₄v ξ
  have hh₄v_cont : ContinuousOn h₄v (Ici 0) :=
    (hΨ₄_cont.mul (continuousOn_rpow_const_Ici hv_cont (div_nonneg hγ₂_pos.le hγ₁_pos.le))).add
      hΨ₅_cont
  have hh₄v₀ : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ h₄v ξ := fun ξ hξ ↦
    add_nonneg (mul_nonneg (hΨ₄₀ ξ hξ) (Real.rpow_nonneg (zero_le_one.trans (hv₁ ξ hξ)) _))
      (hΨ₅₀ ξ hξ)
  have hvw : ∀ δ ∈ Ici (0 : ℝ), v δ ≤ w δ := fun δ hδ ↦
    le_add_of_nonneg_right (integral_comp_nonneg hh₄v₀ hf₀ hδ)
  have hw₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ w δ := fun δ hδ ↦ (hv₁ δ hδ).trans (hvw δ hδ)
  let v' : ℝ → ℝ := fun s ↦ derivWithin a (Ici 0) s +
    derivWithin f (Ici 0) s * h₁ (f s) + derivWithin f (Ici 0) s * h₃ (f s)
  let w' : ℝ → ℝ := fun s ↦ v' s + derivWithin f (Ici 0) s * h₄v (f s)
  have hv_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs ↦ by
    have h1 := ((hasDerivWithinAt_Ici_of_contDiffOn ha hs).add
      (hasDerivWithinAt_integral_comp_Ici hh₁_cont hf hf₀ hs)).add
      (hasDerivWithinAt_integral_comp_Ici hh₃_cont hf hf₀ hs)
    convert h1 using 1; ring
  have hw_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs ↦ by
    have h1 := (hv_deriv s hs).add (hasDerivWithinAt_integral_comp_Ici hh₄v_cont hf hf₀ hs)
    convert h1 using 1; ring
  let b : ℝ → ℝ := fun s ↦ derivWithin f (Ici 0) s *
    (zeta1 γ₁ κ * Ψ₁ (f s) + zeta1 γ₁ κ * Ψ₃ (f s) + zeta3 γ₁ γ₂ κ * Ψ₄ (f s))
  let g : ℝ → ℝ := fun s ↦ derivWithin a (Ici 0) s + derivWithin f (Ici 0) s *
    (zeta2 γ₁ κ * Ψ₁ (f s) + Ψ₂ (f s) + zeta2 γ₁ κ * Ψ₃ (f s) +
      Ψ₆ (f s) + zeta4 γ₁ γ₂ κ * Ψ₄ (f s) + Ψ₅ (f s))
  have hf'_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin f (Ici 0) s := fun s hs ↦
    derivWithin_Ici_nonneg_of_monotoneOn hf hf_mono hs
  have hw_ineq : ∀ s ∈ Ici (0 : ℝ), w' s ≤ b s * w s + g s := by
    intro s hs
    have hfs : f s ∈ Ici 0 := hf₀ s hs
    have hvf_le_v : v (f s) ≤ v s := hv_mono hfs hs (hf_le s hs)
    have hvf_le_w : v (f s) ≤ w s := hvf_le_v.trans (hvw s hs)
    have huf_bound : u (f s) ≤ zeta1 γ₁ κ * w s + zeta2 γ₁ κ :=
      ((huv₁ (f s) hfs).trans (Real.rpow_le_rpow (zero_le_one.trans (hv₁ (f s) hfs))
        hvf_le_w (one_div_nonneg.mpr hγ₁_pos.le))).trans
        (rpow_inv_le_zeta1_zeta2 (zero_le_one.trans (hw₁ s hs)) hγ₁ hκ)
    have hinner_bound : innerW (f s) ≤ zeta1 γ₁ κ * w s + zeta2 γ₁ κ := by
      have hle_w : u (f s) ^ γ₁ + (∫ ξ in (0 : ℝ)..f s, h₄u ξ) ≤ w s :=
        add_le_add ((hineq (f s) hfs).trans hvf_le_v)
          (intervalIntegral.integral_mono_on hfs
            ((hh₄u_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hfs)
            ((hh₄v_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hfs)
            fun ξ hξ ↦ add_le_add_left
              (mul_le_mul_of_nonneg_left (huv₂ ξ hξ.1) (hΨ₄₀ ξ hξ.1)) (Ψ₅ ξ))
      exact (Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (hu₀ (f s) hfs) γ₁)
        (intervalIntegral.integral_nonneg hfs fun ξ hξ ↦ hh₄u₀ ξ hξ.1))
        hle_w (one_div_nonneg.mpr hγ₁_pos.le)).trans
        (rpow_inv_le_zeta1_zeta2 (zero_le_one.trans (hw₁ s hs)) hγ₁ hκ)
    have hvf_div_bound : v (f s) ^ (γ₂ / γ₁) ≤ zeta3 γ₁ γ₂ κ * w s + zeta4 γ₁ γ₂ κ :=
      (Real.rpow_le_rpow (zero_le_one.trans (hv₁ (f s) hfs)) hvf_le_w
        (div_nonneg hγ₂_pos.le hγ₁_pos.le)).trans
        (rpow_div_le_zeta3_zeta4 (zero_le_one.trans (hw₁ s hs)) hγ₂_pos.le hγ₁₂ hγ₁_pos.ne' hκ)
    have ht1 := mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left huf_bound (hΨ₁₀ (f s) hfs)) (Ψ₂ (f s))) (hf'_nn s hs)
    have ht3 := mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hinner_bound (hΨ₃₀ (f s) hfs)) (Ψ₆ (f s))) (hf'_nn s hs)
    have ht4 := mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hvf_div_bound (hΨ₄₀ (f s) hfs)) (Ψ₅ (f s))) (hf'_nn s hs)
    dsimp only [w', v', b, g, h₁, h₃, h₄v] at ht1 ht3 ht4 ⊢; linarith
  have hw_cont : ContinuousOn w (Ici 0) :=
    hv_cont.add (continuousOn_integral_comp_Ici hh₄v_cont hf_cont hf₀)
  have hw'_cont : ContinuousOn w' (Ici 0) :=
    ((ha'_cont.add (hf'_cont.mul (continuousOn_comp_f_Ici hh₁_cont hf_cont hf₀))).add
      (hf'_cont.mul (continuousOn_comp_f_Ici hh₃_cont hf_cont hf₀))).add
      (hf'_cont.mul (continuousOn_comp_f_Ici hh₄v_cont hf_cont hf₀))
  have hb_cont : ContinuousOn b (Ici 0) := hf'_cont.mul
    (((continuousOn_const.mul (continuousOn_comp_f_Ici hΨ₁_cont hf_cont hf₀)).add
      (continuousOn_const.mul (continuousOn_comp_f_Ici hΨ₃_cont hf_cont hf₀))).add
      (continuousOn_const.mul (continuousOn_comp_f_Ici hΨ₄_cont hf_cont hf₀)))
  have hg_cont : ContinuousOn g (Ici 0) := ha'_cont.add (hf'_cont.mul
    ((((((continuousOn_const.mul (continuousOn_comp_f_Ici hΨ₁_cont hf_cont hf₀)).add
      (continuousOn_comp_f_Ici hΨ₂_cont hf_cont hf₀)).add
      (continuousOn_const.mul (continuousOn_comp_f_Ici hΨ₃_cont hf_cont hf₀))).add
      (continuousOn_comp_f_Ici hΨ₆_cont hf_cont hf₀)).add
      (continuousOn_const.mul (continuousOn_comp_f_Ici hΨ₄_cont hf_cont hf₀))).add
      (continuousOn_comp_f_Ici hΨ₅_cont hf_cont hf₀)))
  intro δ hδ
  have hgron := le_mul_exp_add_integral_of_hasDerivAt_le
    (hw_cont.mono Icc_subset_Ici_self) (hw'_cont.mono Icc_subset_Ici_self)
    (hb_cont.mono Icc_subset_Ici_self) (hg_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ mul_nonneg (hf'_nn t ht.1)
      (add_nonneg (add_nonneg (mul_nonneg (zeta1_nonneg hγ₁_pos hκ) (hΨ₁₀ (f t) (hf₀ t ht.1)))
        (mul_nonneg (zeta1_nonneg hγ₁_pos hκ) (hΨ₃₀ (f t) (hf₀ t ht.1))))
        (mul_nonneg (zeta3_nonneg hγ₁_pos hγ₂_pos.le hκ) (hΨ₄₀ (f t) (hf₀ t ht.1)))))
    (fun s hs ↦ (hw_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (fun s hs ↦ hw_ineq s hs.1) δ ⟨hδ, le_rfl⟩
  have hw0 : w 0 = a 0 := by simp [w, v, hf_zero]
  rw [hw0] at hgron
  exact ((huv₁ δ hδ).trans (Real.rpow_le_rpow (zero_le_one.trans (hv₁ δ hδ))
    (hvw δ hδ) (one_div_nonneg.mpr hγ₁_pos.le))).trans
    (Real.rpow_le_rpow (zero_le_one.trans (hw₁ δ hδ)) hgron (one_div_nonneg.mpr hγ₁_pos.le))

/-- **Theorem 2.6 (`\label{t4}`, `retardedInv` form on `[0, f(δ)]` with corrected `1 / γ₁` and
`1 / f'`)**:
For strictly increasing `f ∈ C¹([0, ∞))` with `f(0) = 0` and `f'(s) > 0`, changing variables
`θ = f(s)` in `theorem_2_6_direct` gives the exact `[0, f(δ)]` bound. -/
theorem theorem_2_6_inv {u Ψ₁ Ψ₂ Ψ₃ Ψ₄ Ψ₅ Ψ₆ a f : ℝ → ℝ} {γ₁ γ₂ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (hΨ₄_cont : ContinuousOn Ψ₄ (Ici 0)) (hΨ₄₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₄ δ)
    (hΨ₅_cont : ContinuousOn Ψ₅ (Ici 0)) (hΨ₅₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₅ δ)
    (hΨ₆_cont : ContinuousOn Ψ₆ (Ici 0)) (hΨ₆₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₆ δ)
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (ha_mono : MonotoneOn a (Ici 0))
    (ha₁ : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0))
    (hf₀ : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) (hf_le : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hf_deriv_pos : ∀ s ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) s)
    (hγ₂ : 1 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, (Ψ₁ θ * u θ + Ψ₂ θ)) +
      ∫ θ in (0 : ℝ)..f δ,
        (Ψ₃ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, (Ψ₄ ξ * u ξ ^ γ₂ + Ψ₅ ξ)) ^ (1 / γ₁) +
          Ψ₆ θ)) :
    ∀ δ ∈ Ici (0 : ℝ), u δ ≤ (a 0 * Real.exp (∫ θ in (0 : ℝ)..f δ,
        zeta1 γ₁ κ * Ψ₁ θ + zeta1 γ₁ κ * Ψ₃ θ + zeta3 γ₁ γ₂ κ * Ψ₄ θ) +
      ∫ ξ in (0 : ℝ)..f δ,
        (derivWithin a (Ici 0) (retardedInv f ξ) / derivWithin f (Ici 0) (retardedInv f ξ) +
          zeta2 γ₁ κ * Ψ₁ ξ + Ψ₂ ξ + zeta2 γ₁ κ * Ψ₃ ξ + Ψ₆ ξ +
          zeta4 γ₁ γ₂ κ * Ψ₄ ξ + Ψ₅ ξ) *
        Real.exp (∫ θ in ξ..f δ,
          zeta1 γ₁ κ * Ψ₁ θ + zeta1 γ₁ κ * Ψ₃ θ + zeta3 γ₁ γ₂ κ * Ψ₄ θ)) ^ (1 / γ₁) := by
  have hf_zero : f 0 = 0 := f_zero_eq_zero hf₀ hf_le
  have hdir := theorem_2_6_direct hu_cont hu₀ hΨ₁_cont hΨ₁₀ hΨ₂_cont hΨ₂₀ hΨ₃_cont hΨ₃₀
    hΨ₄_cont hΨ₄₀ hΨ₅_cont hΨ₅₀ hΨ₆_cont hΨ₆₀ ha ha_mono ha₁ hf hf_strict.monotoneOn
    hf₀ hf_le hγ₂ hγ₁₂ hκ hineq
  let b : ℝ → ℝ := fun s ↦ derivWithin f (Ici 0) s *
    (zeta1 γ₁ κ * Ψ₁ (f s) + zeta1 γ₁ κ * Ψ₃ (f s) + zeta3 γ₁ γ₂ κ * Ψ₄ (f s))
  let bInv : ℝ → ℝ := fun θ ↦ zeta1 γ₁ κ * Ψ₁ θ + zeta1 γ₁ κ * Ψ₃ θ + zeta3 γ₁ γ₂ κ * Ψ₄ θ
  let g : ℝ → ℝ := fun s ↦ derivWithin a (Ici 0) s + derivWithin f (Ici 0) s *
    (zeta2 γ₁ κ * Ψ₁ (f s) + Ψ₂ (f s) + zeta2 γ₁ κ * Ψ₃ (f s) +
      Ψ₆ (f s) + zeta4 γ₁ γ₂ κ * Ψ₄ (f s) + Ψ₅ (f s))
  let gInv : ℝ → ℝ := fun ξ ↦
    derivWithin a (Ici 0) (retardedInv f ξ) / derivWithin f (Ici 0) (retardedInv f ξ) +
      zeta2 γ₁ κ * Ψ₁ ξ + Ψ₂ ξ + zeta2 γ₁ κ * Ψ₃ ξ + Ψ₆ ξ + zeta4 γ₁ γ₂ κ * Ψ₄ ξ + Ψ₅ ξ
  intro δ hδ
  have hbInv_cont : ContinuousOn bInv (Icc 0 (f δ)) :=
    ((continuousOn_const.mul (hΨ₁_cont.mono Icc_subset_Ici_self)).add
      (continuousOn_const.mul (hΨ₃_cont.mono Icc_subset_Ici_self))).add
      (continuousOn_const.mul (hΨ₄_cont.mono Icc_subset_Ici_self))
  have hgInv_cont : ContinuousOn gInv (Icc 0 (f δ)) :=
    (((((((continuousOn_div_derivWithin_retardedInv ha hf hf_strict hf_zero hf_deriv_pos hδ).add
      (continuousOn_const.mul (hΨ₁_cont.mono Icc_subset_Ici_self))).add
      (hΨ₂_cont.mono Icc_subset_Ici_self)).add
      (continuousOn_const.mul (hΨ₃_cont.mono Icc_subset_Ici_self))).add
      (hΨ₆_cont.mono Icc_subset_Ici_self)).add
      (continuousOn_const.mul (hΨ₄_cont.mono Icc_subset_Ici_self))).add
      (hΨ₅_cont.mono Icc_subset_Ici_self))
  have hb_match : ∀ t ∈ Icc 0 δ, bInv (f t) * derivWithin f (Ici 0) t = b t := fun t _ ↦ by
    simp only [bInv, b]; ring
  have hg_match : ∀ s ∈ Icc 0 δ, gInv (f s) * derivWithin f (Ici 0) s = g s := fun s hs ↦ by
    have hfs_ne : derivWithin f (Ici 0) s ≠ 0 := (hf_deriv_pos s hs.1).ne'
    simp only [gInv, g, retardedInv_apply_eq hf_strict hs.1]; field_simp [hfs_ne]; ring
  have hexp_eq :=
    integral_exp_retardedInv_eq hf hf_strict hf_zero ⟨le_rfl, hδ⟩ hbInv_cont hb_match
  rw [hf_zero] at hexp_eq
  have hforc_eq := integral_forcing_exp_retardedInv_eq hf hf_strict hf_zero hδ hbInv_cont
    hgInv_cont hb_match hg_match
  calc u δ ≤ (a 0 * Real.exp (∫ s in (0 : ℝ)..δ, b s) +
        ∫ s in (0 : ℝ)..δ, g s * Real.exp (∫ τ in s..δ, b τ)) ^ (1 / γ₁) := hdir δ hδ
    _ = (a 0 * Real.exp (∫ θ in (0 : ℝ)..f δ, bInv θ) +
        ∫ ξ in (0 : ℝ)..f δ, gInv ξ * Real.exp (∫ θ in ξ..f δ, bInv θ)) ^ (1 / γ₁) := by
      rw [hexp_eq, hforc_eq]

/-- **Sharpness counterexample to literal `\eqref{4e7}` in Theorem 2.6**:
With `γ₁ = γ₂ = 1`, `κ = 1`, `Ψ₁ = ... = Ψ₆ = 0`, `a(δ) = 1 + δ`, `f(δ) = δ / 2`, and
`u(δ) = 1 + δ`, `u(2) = 3`, whereas the literal `\eqref{4e7}` without `1 / f'(f⁻¹(ξ))` (even
with outer exponent `1 / γ₁ = 1`) evaluates at `δ = 2` to `2 < 3`. -/
theorem theorem_2_6_counterexample :
    let u : ℝ → ℝ := fun δ ↦ 1 + δ
    let a : ℝ → ℝ := fun δ ↦ 1 + δ
    let f : ℝ → ℝ := fun δ ↦ δ / 2
    let Ψ : ℝ → ℝ := fun _ ↦ 0
    (∀ δ ∈ Ici (0 : ℝ), u δ ^ (1 : ℝ) ≤ a δ + (∫ θ in (0 : ℝ)..f δ, (Ψ θ * u θ + Ψ θ)) +
      ∫ θ in (0 : ℝ)..f δ,
        (Ψ θ * (u θ ^ (1 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (Ψ ξ * u ξ ^ (1 : ℝ) + Ψ ξ)) ^
          (1 / (1 : ℝ)) + Ψ θ)) ∧ u 2 = 3 ∧
    (a 0 * Real.exp (∫ θ in (0 : ℝ)..f 2,
        zeta1 1 1 * Ψ θ + zeta1 1 1 * Ψ θ + zeta3 1 1 1 * Ψ θ) +
      ∫ ξ in (0 : ℝ)..f 2, (derivWithin a (Ici 0) (retardedInv f ξ) + zeta2 1 1 * Ψ ξ + Ψ ξ +
          zeta2 1 1 * Ψ ξ + Ψ ξ + zeta4 1 1 1 * Ψ ξ + Ψ ξ) *
        Real.exp (∫ θ in ξ..f 2,
          zeta1 1 1 * Ψ θ + zeta1 1 1 * Ψ θ + zeta3 1 1 1 * Ψ θ)) ^ (1 / (1 : ℝ)) < u 2 := by
  intro u a f Ψ
  refine ⟨fun δ _ ↦ by simp [u, a, Ψ], by norm_num [u], ?_⟩
  have hf2 : f 2 = 1 := by norm_num [f]
  have hf_strict : StrictMonoOn f (Ici 0) := fun x _ y _ hxy ↦ by dsimp [f]; linarith
  have hint : (∫ ξ in (0 : ℝ)..1,
      (derivWithin a (Ici 0) (retardedInv f ξ) + zeta2 1 1 * Ψ ξ + Ψ ξ +
        zeta2 1 1 * Ψ ξ + Ψ ξ + zeta4 1 1 1 * Ψ ξ + Ψ ξ) *
      Real.exp (∫ θ in ξ..1,
        zeta1 1 1 * Ψ θ + zeta1 1 1 * Ψ θ + zeta3 1 1 1 * Ψ θ)) = 1 := by
    have hcongr : (∫ ξ in (0 : ℝ)..1,
        (derivWithin a (Ici 0) (retardedInv f ξ) + zeta2 1 1 * Ψ ξ + Ψ ξ +
          zeta2 1 1 * Ψ ξ + Ψ ξ + zeta4 1 1 1 * Ψ ξ + Ψ ξ) *
        Real.exp (∫ θ in ξ..1,
          zeta1 1 1 * Ψ θ + zeta1 1 1 * Ψ θ + zeta3 1 1 1 * Ψ θ)) =
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hξ
      have h2ξ : 0 ≤ 2 * ξ := by linarith [hξ.1]
      have hinv_eq : retardedInv f ξ = 2 * ξ := by
        have h : f (2 * ξ) = ξ := by dsimp [f]; ring
        conv_lhs => rw [← h]
        exact retardedInv_apply_eq hf_strict h2ξ
      dsimp only [a]
      simp [zeta1_one, zeta2_one, zeta3_one, zeta4_one, Ψ, hinv_eq,
        derivWithin_one_add_Ici h2ξ]
    rw [hcongr]; norm_num
  rw [hf2, hint]
  simp only [zeta1_one, zeta3_one, Ψ, mul_zero, add_zero, intervalIntegral.integral_zero,
    Real.exp_zero, mul_one, div_self one_ne_zero, Real.rpow_one]
  norm_num [a, u]

/-- **Remark 2.3(1)–(4) specializations of Theorem 2.6**:
(1) `Ψ₂ = Ψ₅ = Ψ₆ = 0` (Shakoor et al. 2023, Theorem 2.4);
(2) `a(δ) = c ≥ 1, Ψ₂ = Ψ₃ = 0, γ₁ = γ₂ = 1, f(δ) = δ, κ = 1` (Gronwall–Bellman);
(3) `a(δ) = c ≥ 1, Ψ₁ = Ψ₂ = Ψ₅ = Ψ₆ = 0, f(δ) = δ, κ = 1` (Bainov–Simeonov, Theorem 2.3);
(4) `a(δ) = c ≥ 1, Ψ₁ = Ψ₂ = Ψ₅ = Ψ₆ = 0, f(δ) = δ, γ₁ = γ₂ = 1, κ = 1` (Pachpatte). -/
theorem remark_2_3_specializations :
    (∀ {u Ψ₁ Ψ₃ Ψ₄ a f : ℝ → ℝ} {γ₁ γ₂ κ : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₁ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) →
      ContinuousOn Ψ₄ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₄ δ) →
      ContDiffOn ℝ 1 a (Ici 0) → MonotoneOn a (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) →
      ContDiffOn ℝ 1 f (Ici 0) → MonotoneOn f (Ici 0) →
      (∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) → (∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) →
      1 ≤ γ₂ → γ₂ ≤ γ₁ → 0 < κ →
      (∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ,
          Ψ₃ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ₄ ξ * u ξ ^ γ₂) ^ (1 / γ₁)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ (a 0 * Real.exp (∫ s in (0 : ℝ)..δ, derivWithin f (Ici 0) s *
          (zeta1 γ₁ κ * Ψ₁ (f s) + zeta1 γ₁ κ * Ψ₃ (f s) + zeta3 γ₁ γ₂ κ * Ψ₄ (f s))) +
        ∫ s in (0 : ℝ)..δ, (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s *
          (zeta2 γ₁ κ * Ψ₁ (f s) + zeta2 γ₁ κ * Ψ₃ (f s) + zeta4 γ₁ γ₂ κ * Ψ₄ (f s))) *
          Real.exp (∫ τ in s..δ, derivWithin f (Ici 0) τ *
            (zeta1 γ₁ κ * Ψ₁ (f τ) + zeta1 γ₁ κ * Ψ₃ (f τ) + zeta3 γ₁ γ₂ κ * Ψ₄ (f τ)))) ^
        (1 / γ₁)) ∧
    (∀ {u Ψ₁ : ℝ → ℝ} {c : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₁ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ) → 1 ≤ c →
      (∀ δ ∈ Ici (0 : ℝ), u δ ≤ c + ∫ θ in (0 : ℝ)..δ, Ψ₁ θ * u θ) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ c * Real.exp (∫ s in (0 : ℝ)..δ, Ψ₁ s)) ∧
    (∀ {u Ψ₃ Ψ₄ : ℝ → ℝ} {c γ₁ γ₂ : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) →
      ContinuousOn Ψ₄ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₄ δ) → 1 ≤ c → 1 ≤ γ₂ → γ₂ ≤ γ₁ →
      (∀ δ ∈ Ici (0 : ℝ), u δ ^ γ₁ ≤ c + ∫ θ in (0 : ℝ)..δ,
        Ψ₃ θ * (u θ ^ γ₁ + ∫ ξ in (0 : ℝ)..θ, Ψ₄ ξ * u ξ ^ γ₂) ^ (1 / γ₁)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤
        (c * Real.exp (∫ s in (0 : ℝ)..δ, ((1 / γ₁) * Ψ₃ s + (γ₂ / γ₁) * Ψ₄ s)) +
        ∫ s in (0 : ℝ)..δ, (((γ₁ - 1) / γ₁) * Ψ₃ s + ((γ₁ - γ₂) / γ₁) * Ψ₄ s) *
          Real.exp (∫ τ in s..δ, ((1 / γ₁) * Ψ₃ τ + (γ₂ / γ₁) * Ψ₄ τ))) ^ (1 / γ₁)) ∧
    (∀ {u Ψ₃ Ψ₄ : ℝ → ℝ} {c : ℝ},
      ContinuousOn u (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) →
      ContinuousOn Ψ₃ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) →
      ContinuousOn Ψ₄ (Ici 0) → (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₄ δ) → 1 ≤ c →
      (∀ δ ∈ Ici (0 : ℝ), u δ ≤ c + ∫ θ in (0 : ℝ)..δ,
        Ψ₃ θ * (u θ + ∫ ξ in (0 : ℝ)..θ, Ψ₄ ξ * u ξ)) →
      ∀ δ ∈ Ici (0 : ℝ), u δ ≤ c * Real.exp (∫ s in (0 : ℝ)..δ, (Ψ₃ s + Ψ₄ s))) := by
  have hid : ContDiffOn ℝ 1 (id : ℝ → ℝ) (Ici 0) := contDiffOn_id (𝕜 := ℝ) (E := ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u Ψ₁ Ψ₃ Ψ₄ a f γ₁ γ₂ κ hu_c hu₀ hΨ₁_c hΨ₁₀ hΨ₃_c hΨ₃₀ hΨ₄_c hΨ₄₀
      ha ha_m ha₁ hf hf_m hf₀ hf_le hγ₂ hγ₁₂ hκ hineq δ hδ
    simpa [add_assoc] using theorem_2_6_direct hu_c hu₀ hΨ₁_c hΨ₁₀ continuousOn_const
      (fun _ _ ↦ le_rfl) hΨ₃_c hΨ₃₀ hΨ₄_c hΨ₄₀ continuousOn_const (fun _ _ ↦ le_rfl)
      continuousOn_const (fun _ _ ↦ le_rfl) ha ha_m ha₁ hf hf_m hf₀ hf_le hγ₂ hγ₁₂ hκ
      (fun s hs ↦ by simpa using hineq s hs) δ hδ
  · intro u Ψ₁ c hu_c hu₀ hΨ₁_c hΨ₁₀ hc hineq δ hδ
    have h := theorem_2_6_direct hu_c hu₀ hΨ₁_c hΨ₁₀ continuousOn_const (fun _ _ ↦ le_rfl)
      continuousOn_const (fun _ _ ↦ le_rfl) continuousOn_const (fun _ _ ↦ le_rfl)
      continuousOn_const (fun _ _ ↦ le_rfl) continuousOn_const (fun _ _ ↦ le_rfl)
      contDiffOn_const monotoneOn_const (fun _ _ ↦ hc) hid monotoneOn_id
      (fun _ h ↦ h) (fun _ _ ↦ le_rfl) le_rfl le_rfl zero_lt_one
      (fun s hs ↦ by simpa [Real.rpow_one] using hineq s hs) δ hδ
    simp only [zeta1_one, zeta2_one, zeta3_one, zeta4_one, sub_self, zero_div,
      div_self one_ne_zero, zero_mul, add_zero, derivWithin_const_Ici, mul_zero,
      intervalIntegral.integral_zero, Real.rpow_one, id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ (fun d s ↦ d * (1 * Ψ₁ s))] at h
    simpa using h
  · intro u Ψ₃ Ψ₄ c γ₁ γ₂ hu_c hu₀ hΨ₃_c hΨ₃₀ hΨ₄_c hΨ₄₀ hc hγ₂ hγ₁₂ hineq δ hδ
    have h := theorem_2_6_direct hu_c hu₀ continuousOn_const (fun _ _ ↦ le_rfl)
      continuousOn_const (fun _ _ ↦ le_rfl) hΨ₃_c hΨ₃₀ hΨ₄_c hΨ₄₀
      continuousOn_const (fun _ _ ↦ le_rfl) continuousOn_const (fun _ _ ↦ le_rfl)
      contDiffOn_const monotoneOn_const (fun _ _ ↦ hc) hid monotoneOn_id
      (fun _ h ↦ h) (fun _ _ ↦ le_rfl) hγ₂ hγ₁₂ zero_lt_one
      (fun s hs ↦ by simpa using hineq s hs) δ hδ
    simp only [zeta1_one, zeta2_one, zeta3_one, zeta4_one, derivWithin_const_Ici,
      mul_zero, zero_add, add_zero, id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ (fun d s ↦ d * (1 / γ₁ * Ψ₃ s + γ₂ / γ₁ * Ψ₄ s))] at h
    refine h.trans_eq (congrArg (· ^ (1 / γ₁)) (congrArg₂ (· + ·) ?_ ?_))
    · exact congrArg (c * Real.exp ·) (intervalIntegral.integral_congr fun s _ ↦ by ring)
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hδ] at hs
      rw [derivWithin_id_Ici hs.1, integral_id_deriv_congr hs.1 hs.2
        (fun d τ ↦ d * (1 / γ₁ * Ψ₃ τ + γ₂ / γ₁ * Ψ₄ τ))]
      exact congrArg₂ (· * Real.exp ·) (by ring)
        (intervalIntegral.integral_congr fun τ _ ↦ by ring)
  · intro u Ψ₃ Ψ₄ c hu_c hu₀ hΨ₃_c hΨ₃₀ hΨ₄_c hΨ₄₀ hc hineq δ hδ
    have h := theorem_2_6_direct hu_c hu₀ continuousOn_const (fun _ _ ↦ le_rfl)
      continuousOn_const (fun _ _ ↦ le_rfl) hΨ₃_c hΨ₃₀ hΨ₄_c hΨ₄₀
      continuousOn_const (fun _ _ ↦ le_rfl) continuousOn_const (fun _ _ ↦ le_rfl)
      contDiffOn_const monotoneOn_const (fun _ _ ↦ hc) hid monotoneOn_id
      (fun _ h ↦ h) (fun _ _ ↦ le_rfl) le_rfl le_rfl zero_lt_one
      (fun s hs ↦ by simpa [Real.rpow_one] using hineq s hs) δ hδ
    simp only [zeta1_one, zeta2_one, zeta3_one, zeta4_one, sub_self, zero_div,
      div_self one_ne_zero, zero_mul, add_zero, derivWithin_const_Ici, mul_zero,
      intervalIntegral.integral_zero, Real.rpow_one, id_eq] at h
    rw [integral_id_deriv_congr le_rfl hδ (fun d s ↦ d * (0 + 1 * Ψ₃ s + 1 * Ψ₄ s))] at h
    simpa using h

end

end Papers.arxiv_2310_06053
