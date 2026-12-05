module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy1Core
public import Papers.arxiv_2309_13617.Cauchy3Alpha

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem 3b: Reversed Modal Profile, DAE Algebraic Identity, and Discrepancies (`2309.13617`)

Formalizes the reversed modal profile `revModeProfile`, its discrepancy `revModeProfileDiff`
against `exp (μ y)`, their `y`-derivatives, the exact algebraic Wronskian DAE identity
`wronskian_dae_identity_A`, and discrepancy witnesses for `fracCauchy.tex:1222–1258`:
1. `erratum_fracCauchy_1222_inv_ml`: the printed factor `(E_{α,1}(-√λ_i y^α))⁻¹` has right-hand
   slope tending to `+∞` at `y = 0` and is not differentiable there, unlike `revModeProfile`.
2. `erratum_fracCauchy_1225_omitted_uminus`: dropping `u_{-,j}` in `B_{ℓ, γ̃} u_j` shifts the
   graph impedance residual by `B_{ℓ, γ̃} u_{-,j}`.
3. `erratum_fracCauchy_1240_mixed_dae`: substituting `U^α` for `U^†` inside `d_j^α` violates
   the exact DAE identity.
4. `erratum_fracCauchy_1256_c0_insufficient`: `‖b_j^α‖_C` involves first-order derivatives and
   cannot be bounded by any multiple of `‖u_+^{α,†} - u_+^†‖_{C⁰}` alone (plus `Lemma 1.4` typo).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Reversed Fractional Modal Profile (`fracCauchy.tex:1221–1223`) -/

/-- Reversed fractional modal profile `E_{α,1}(-μ (lbar - y)^α) / E_{α,1}(-μ lbar^α)`. -/
def revModeProfile (α μ lbar y : ℝ) : ℝ :=
  Real.mittagLefflerOne α (-μ * (lbar - y) ^ α) / Real.mittagLefflerOne α (-μ * lbar ^ α)

theorem revModeProfile_def (α μ lbar y : ℝ) :
    revModeProfile α μ lbar y =
      Real.mittagLefflerOne α (-μ * (lbar - y) ^ α) /
        Real.mittagLefflerOne α (-μ * lbar ^ α) := by rfl

/-- Discrepancy `revModeProfile α μ lbar y - exp (μ y)` between the reversed fractional mode
and the classical exponential mode. -/
def revModeProfileDiff (α μ lbar y : ℝ) : ℝ :=
  revModeProfile α μ lbar y - Real.exp (μ * y)

theorem revModeProfileDiff_def (α μ lbar y : ℝ) :
    revModeProfileDiff α μ lbar y = revModeProfile α μ lbar y - Real.exp (μ * y) := by rfl

theorem mittagLefflerOne_neg_mul_rpow_pos {α μ t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    0 < Real.mittagLefflerOne α (-μ * t ^ α) := by
  have hx : 0 ≤ μ * t ^ α := mul_nonneg hμ (Real.rpow_nonneg ht α)
  rw [Real.mittagLefflerOne_def, show -μ * t ^ α = -(μ * t ^ α) by ring]
  exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 hx

/-- Exact discrepancy decomposition of `revModeProfileDiff` in terms of `mlExpDiff`. -/
theorem revModeProfileDiff_eq {α μ lbar : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 ≤ μ) (hl : 0 ≤ lbar) (y : ℝ) :
    revModeProfileDiff α μ lbar y =
      (mlExpDiff α μ (lbar - y) - Real.exp (μ * y) * mlExpDiff α μ lbar) /
        Real.mittagLefflerOne α (-μ * lbar ^ α) := by
  have hden : Real.mittagLefflerOne α (-μ * lbar ^ α) ≠ 0 :=
    (mittagLefflerOne_neg_mul_rpow_pos hα0 hα1 hμ hl).ne'
  have hexp : Real.exp (-μ * (lbar - y)) = Real.exp (μ * y) * Real.exp (-μ * lbar) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.mittagLefflerOne α (-μ * (lbar - y) ^ α) =
      Real.exp (-μ * (lbar - y)) + mlExpDiff α μ (lbar - y) := by
    rw [mlExpDiff_def]; ring
  have h2 : Real.mittagLefflerOne α (-μ * lbar ^ α) =
      Real.exp (-μ * lbar) + mlExpDiff α μ lbar := by
    rw [mlExpDiff_def]; ring
  rw [revModeProfileDiff_def, revModeProfile_def, h1, h2, hexp]
  have hden' : Real.exp (-μ * lbar) + mlExpDiff α μ lbar ≠ 0 := by rwa [← h2]
  rw [div_sub' hden']
  congr 1
  ring

/-- `y`-derivative of `revModeProfile` for `y < lbar`. -/
theorem hasDerivAt_revModeProfile {α μ lbar y : ℝ} (hα0 : 0 < α) (hy : y < lbar) :
    HasDerivAt (revModeProfile α μ lbar)
      ((μ * (lbar - y) ^ (α - 1) * Real.mittagLeffler α α (-μ * (lbar - y) ^ α)) /
        Real.mittagLefflerOne α (-μ * lbar ^ α)) y := by
  have hml := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-μ) (sub_pos.mpr hy)
  have hsub : HasDerivAt (fun τ : ℝ ↦ lbar - τ) (-1) y := (hasDerivAt_id y).const_sub lbar
  have hcomp := (hml.comp y hsub).div_const (Real.mittagLefflerOne α (-μ * lbar ^ α))
  refine hcomp.congr_deriv ?_
  ring

/-- `y`-derivative of `revModeProfileDiff` expressed via `deriv (mlExpDiff α μ) (lbar - y)` for
`y < lbar`. -/
theorem hasDerivAt_revModeProfileDiff {α μ lbar y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 ≤ μ) (hl : 0 ≤ lbar) (hy : y < lbar) :
    HasDerivAt (revModeProfileDiff α μ lbar)
      ((-deriv (mlExpDiff α μ) (lbar - y) - μ * Real.exp (μ * y) * mlExpDiff α μ lbar) /
        Real.mittagLefflerOne α (-μ * lbar ^ α)) y := by
  have hfn : revModeProfileDiff α μ lbar = fun τ ↦
      (mlExpDiff α μ (lbar - τ) - Real.exp (μ * τ) * mlExpDiff α μ lbar) /
        Real.mittagLefflerOne α (-μ * lbar ^ α) :=
    funext (revModeProfileDiff_eq hα0 hα1 hμ hl)
  rw [hfn]
  have hd1 : HasDerivAt (fun τ ↦ mlExpDiff α μ (lbar - τ))
      (-deriv (mlExpDiff α μ) (lbar - y)) y := by
    have hml := hasDerivAt_mlExpDiff (llam := μ) hα0 (sub_pos.mpr hy)
    have hcomp := hml.comp y ((hasDerivAt_id y).const_sub lbar)
    refine hcomp.congr_deriv ?_
    rw [hml.deriv]; ring
  have hd2 : HasDerivAt (fun τ ↦ Real.exp (μ * τ) * mlExpDiff α μ lbar)
      (μ * Real.exp (μ * y) * mlExpDiff α μ lbar) y := by
    have hexp_lin : HasDerivAt (fun τ : ℝ ↦ μ * τ) μ y :=
      ((hasDerivAt_id y).const_mul μ).congr_deriv (mul_one _)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (μ * τ)) (μ * Real.exp (μ * y)) y :=
      hexp_lin.exp.congr_deriv (by ring)
    exact hexp.mul_const _
  exact (hd1.sub hd2).div_const _

/-! ### 2. Discrepancies and Exact Wronskian DAE Identity (`fracCauchy.tex:1222–1258`) -/

/-- Discrepancy witness (`fracCauchy.tex:1222`): for `0 < α < 1` and `μ > 0`, the literal
printed factor `u_lit(y) = (E_{α,1}(-μ y^α))⁻¹` has right-hand slope tending to `+∞` as
`y → 0⁺` and is not differentiable at `y = 0`, whereas `revModeProfile α μ lbar` is differentiable
at `y = 0`, so the two profiles cannot agree on `[0, r)` for any `r > 0`. -/
theorem erratum_fracCauchy_1222_inv_ml {α μ lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (hl : 0 < lbar) :
    DifferentiableAt ℝ (revModeProfile α μ lbar) 0 ∧
      Tendsto (slope (fun y ↦ (Real.mittagLefflerOne α (-μ * y ^ α))⁻¹) 0)
        (nhdsWithin 0 (Ioi 0)) atTop ∧
      ¬ DifferentiableAt ℝ (fun y ↦ (Real.mittagLefflerOne α (-μ * y ^ α))⁻¹) 0 ∧
      ∀ r > 0, ¬ EqOn (fun y ↦ (Real.mittagLefflerOne α (-μ * y ^ α))⁻¹)
        (revModeProfile α μ lbar) (Ico 0 r) := by
  let u_lit : ℝ → ℝ := fun y ↦ (Real.mittagLefflerOne α (-μ * y ^ α))⁻¹
  have hrev_diff : DifferentiableAt ℝ (revModeProfile α μ lbar) 0 :=
    (hasDerivAt_revModeProfile hα0 hl).differentiableAt
  have hslope_top : Tendsto (slope u_lit 0) (nhdsWithin 0 (Ioi 0)) atTop := by
    have hrpow : Continuous fun y : ℝ ↦ y ^ α :=
      Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα0.le
    have hnum_lim : Tendsto
        (fun y : ℝ ↦ μ * Real.mittagLeffler α (α + 1) (-μ * y ^ α) /
          Real.mittagLefflerOne α (-μ * y ^ α))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (μ / Real.Gamma (α + 1))) := by
      have hc : ContinuousAt (fun y : ℝ ↦ μ * Real.mittagLeffler α (α + 1) (-μ * y ^ α) /
          Real.mittagLefflerOne α (-μ * y ^ α)) 0 := by
        have h1 : ContinuousAt
            (fun y : ℝ ↦ μ * Real.mittagLeffler α (α + 1) (-μ * y ^ α)) 0 :=
          (continuous_const.mul ((Real.contDiff_mittagLeffler hα0 (α + 1)).continuous.comp
            (continuous_const.mul hrpow))).continuousAt
        have h2 : ContinuousAt (fun y : ℝ ↦ Real.mittagLefflerOne α (-μ * y ^ α)) 0 :=
          ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
            (continuous_const.mul hrpow)).continuousAt
        have h20 : Real.mittagLefflerOne α (-μ * (0 : ℝ) ^ α) ≠ 0 := by
          rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero]; exact one_ne_zero
        exact h1.div h2 h20
      have heq0 : μ * Real.mittagLeffler α (α + 1) (-μ * (0 : ℝ) ^ α) /
          Real.mittagLefflerOne α (-μ * (0 : ℝ) ^ α) = μ / Real.Gamma (α + 1) := by
        rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLeffler_zero, Real.mittagLefflerOne_zero,
          div_one]
        ring
      rw [← heq0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpow_top : Tendsto (fun y : ℝ ↦ y ^ (α - 1)) (nhdsWithin 0 (Ioi 0)) atTop := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have hinv : Tendsto (fun y : ℝ ↦ (y ^ (1 - α))⁻¹) (nhdsWithin 0 (Ioi 0)) atTop := by
        refine Tendsto.inv_tendsto_nhdsGT_zero ?_
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun y hy ↦
          Real.rpow_pos_of_pos hy (1 - α)⟩
        have hc : ContinuousAt (fun y : ℝ ↦ y ^ (1 - α)) 0 :=
          (Continuous.rpow_const continuous_id fun _ ↦ Or.inr h1α.le).continuousAt
        simpa [Real.zero_rpow h1α.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [← Real.rpow_neg hy.le, neg_sub]
    have hprod_top : Tendsto (fun y : ℝ ↦
        (μ * Real.mittagLeffler α (α + 1) (-μ * y ^ α) /
          Real.mittagLefflerOne α (-μ * y ^ α)) * y ^ (α - 1))
        (nhdsWithin 0 (Ioi 0)) atTop := by
      have hcpos : 0 < μ / Real.Gamma (α + 1) :=
        div_pos hμ (Real.Gamma_pos_of_pos (by linarith))
      exact Tendsto.pos_mul_atTop hcpos hnum_lim hpow_top
    refine hprod_top.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hml_pos : 0 < Real.mittagLefflerOne α (-μ * y ^ α) :=
      mittagLefflerOne_neg_mul_rpow_pos hα0 hα1.le hμ.le hy.le
    have hshift := Real.mul_mittagLeffler_add_left hα0 1 (-μ * y ^ α)
    rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hshift
    have hsub1 : 1 - Real.mittagLefflerOne α (-μ * y ^ α) =
        μ * y ^ α * Real.mittagLeffler α (α + 1) (-μ * y ^ α) := by linarith
    have hy_rpow : y ^ α / y = y ^ (α - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_sub hy]
    dsimp only [u_lit]
    rw [slope_def_field, Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero, inv_one,
      sub_zero]
    calc (μ * Real.mittagLeffler α (α + 1) (-μ * y ^ α) /
            Real.mittagLefflerOne α (-μ * y ^ α)) * y ^ (α - 1)
        = (μ * Real.mittagLeffler α (α + 1) (-μ * y ^ α) /
            Real.mittagLefflerOne α (-μ * y ^ α)) * (y ^ α / y) := by rw [hy_rpow]
      _ = (μ * y ^ α * Real.mittagLeffler α (α + 1) (-μ * y ^ α)) /
            (Real.mittagLefflerOne α (-μ * y ^ α) * y) := by ring
      _ = (1 - Real.mittagLefflerOne α (-μ * y ^ α)) /
            (Real.mittagLefflerOne α (-μ * y ^ α) * y) := by rw [hsub1]
      _ = ((Real.mittagLefflerOne α (-μ * y ^ α))⁻¹ - 1) / y := by
            rw [div_mul_eq_div_div, sub_div, div_self hml_pos.ne', one_div]
  have hnot_diff : ¬ DifferentiableAt ℝ u_lit 0 := by
    intro hd
    have hlim : Tendsto (slope u_lit 0) (nhdsWithin 0 (Ioi 0)) (𝓝 (deriv u_lit 0)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivAt.hasDerivWithinAt).mono_left
        (nhdsWithin_mono 0 (s := Ioi 0) (t := univ \ {0}) fun y (hy : 0 < y) ↦
          ⟨mem_univ y, hy.ne'⟩)
    exact not_tendsto_nhds_of_tendsto_atTop hslope_top (deriv u_lit 0) hlim
  refine ⟨hrev_diff, hslope_top, hnot_diff, fun r hr heq ↦ hnot_diff ?_⟩
  have heq_nhds : u_lit =ᶠ[nhdsWithin 0 (Ioi 0)] revModeProfile α μ lbar := by
    change ∀ᶠ y in nhdsWithin 0 (Ioi 0), u_lit y = revModeProfile α μ lbar y
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun y hy_ball (hy_pos : 0 < y) ↦ heq ⟨hy_pos.le, ?_⟩⟩
    rwa [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hy_ball
  have hlim_rev : Tendsto (slope u_lit 0) (nhdsWithin 0 (Ioi 0))
      (𝓝 (deriv (revModeProfile α μ lbar) 0)) := by
    have hlim0 := (hasDerivWithinAt_iff_tendsto_slope.mp
      hrev_diff.hasDerivAt.hasDerivWithinAt).mono_left
        (nhdsWithin_mono 0 (s := Ioi 0) (t := univ \ {0}) fun y (hy : 0 < y) ↦
          ⟨mem_univ y, hy.ne'⟩)
    have h0 : u_lit 0 = revModeProfile α μ lbar 0 := heq ⟨le_rfl, hr⟩
    refine hlim0.congr' ?_
    filter_upwards [heq_nhds] with y hy
    simp only [slope_def_field, sub_zero, h0, hy]
  exact (not_tendsto_nhds_of_tendsto_atTop hslope_top _ hlim_rev).elim

/-- Discrepancy witness (`fracCauchy.tex:1225–1226`): because `B_{ℓ, γ̃}` acts on the total
solution `u_j = u_{+,j} + u_{-,j}`, dropping `u_{-,j}` shifts `impedanceGraphL2` by
`impedanceGraphL2 hL hs u_m ℓ gam`. -/
theorem erratum_fracCauchy_1225_omitted_uminus {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u_p u_m : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam : IntervalL2 L) :
    impedanceGraphL2 hL hs (u_p + u_m) ℓ gam =
      impedanceGraphL2 hL hs u_p ℓ gam + impedanceGraphL2 hL hs u_m ℓ gam ∧
    (impedanceGraphL2 hL hs u_m ℓ gam ≠ 0 →
      impedanceGraphL2 hL hs (u_p + u_m) ℓ gam ≠ impedanceGraphL2 hL hs u_p ℓ gam) := by
  have hadd : impedanceGraphL2 hL hs (u_p + u_m) ℓ gam =
      impedanceGraphL2 hL hs u_p ℓ gam + impedanceGraphL2 hL hs u_m ℓ gam := by
    simpa only [impedanceGraphLinU_apply] using
      (impedanceGraphLinU hL hs ℓ gam).map_add u_p u_m
  refine ⟨hadd, fun hne heq ↦ hne ?_⟩
  rw [hadd, add_eq_left] at heq
  exact heq

/-- Paper boundary impedance differential expression `I(u, ℓ, γ̃; x, y) = u_y - ℓ'(x) u_x + γ̃ u`
(`fracCauchy.tex:1243`). -/
def paperI (u uy ux : ℝ → ℝ → ℝ) (ℓ' gam : ℝ → ℝ) (x y : ℝ) : ℝ :=
  uy x y - ℓ' x * ux x y + gam x * u x y

theorem paperI_def (u uy ux : ℝ → ℝ → ℝ) (ℓ' gam : ℝ → ℝ) (x y : ℝ) :
    paperI u uy ux ℓ' gam x y = uy x y - ℓ' x * ux x y + gam x * u x y := by rfl

/-- Exact algebraic Wronskian DAE identity (Identity A, repairing `fracCauchy.tex:1230–1242`):
subtracting `I(U^α; ℓ'^α, γ̃^α, ℓ^α) = 0` and `I(U^†; ℓ'^†, γ̃^†, ℓ^†) = 0` yields the exact DAE
with `U^†` in both the leading terms and the path integral `d^α(x)`, and total field difference
`U^α - U^†` in the right-hand side `b^α(x)`. -/
theorem wronskian_dae_identity_A
    {U_a Uy_a Ux_a U_d Uy_d Uyy_d Ux_d Uxy_d : ℝ → ℝ → ℝ}
    {ℓ_a ℓ'_a gam_a ℓ_d ℓ'_d gam_d : ℝ → ℝ} (x : ℝ)
    (h_u : ∀ y, HasDerivAt (U_d x) (Uy_d x y) y)
    (h_uy : ∀ y, HasDerivAt (Uy_d x) (Uyy_d x y) y)
    (h_ux : ∀ y, HasDerivAt (Ux_d x) (Uxy_d x y) y)
    (hc_uyy : Continuous (Uyy_d x)) (hc_uxy : Continuous (Uxy_d x)) (hc_uy : Continuous (Uy_d x))
    (hBa : paperI U_a Uy_a Ux_a ℓ'_a gam_a x (ℓ_a x) = 0)
    (hBd : paperI U_d Uy_d Ux_d ℓ'_d gam_d x (ℓ_d x) = 0) :
    let dl := ℓ_a x - ℓ_d x;
    let dl' := ℓ'_a x - ℓ'_d x;
    let dgam := gam_a x - gam_d x;
    let d_coeff := ∫ θ in (0 : ℝ)..1,
      paperI Uy_d Uyy_d Uxy_d ℓ'_a gam_a x (ℓ_d x + θ * dl);
    let b_rhs := -paperI (fun s y ↦ U_a s y - U_d s y)
      (fun s y ↦ Uy_a s y - Uy_d s y) (fun s y ↦ Ux_a s y - Ux_d s y)
      ℓ'_a gam_a x (ℓ_a x);
    -(Ux_d x (ℓ_d x)) * dl' + d_coeff * dl + U_d x (ℓ_d x) * dgam = b_rhs := by
  intro dl dl' dgam d_coeff b_rhs
  let g : ℝ → ℝ := fun y ↦ paperI U_d Uy_d Ux_d ℓ'_a gam_a x y
  let g' : ℝ → ℝ := fun y ↦ paperI Uy_d Uyy_d Uxy_d ℓ'_a gam_a x y
  have hg_der : ∀ y, HasDerivAt g (g' y) y := fun y ↦
    ((h_uy y).sub ((h_ux y).const_mul (ℓ'_a x))).add ((h_u y).const_mul (gam_a x))
  have hg'_cont : Continuous g' :=
    (hc_uyy.sub (continuous_const.mul hc_uxy)).add (continuous_const.mul hc_uy)
  have hcomp_der : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ g (ℓ_d x + t * dl)) (g' (ℓ_d x + θ * dl) * dl) θ :=
    fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ ℓ_d x + t * dl) dl θ :=
        (((hasDerivAt_id' θ).mul_const dl).const_add (ℓ_d x)).congr_deriv (one_mul dl)
      exact (hg_der (ℓ_d x + θ * dl)).comp θ hlin
  have hint : IntervalIntegrable (fun θ : ℝ ↦ g' (ℓ_d x + θ * dl) * dl) volume 0 1 :=
    ((hg'_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_der hint
  rw [one_mul, zero_mul, add_zero, show ℓ_d x + dl = ℓ_a x by dsimp only [dl]; ring,
    intervalIntegral.integral_mul_const] at hftc
  have hd_eq : d_coeff * dl = g (ℓ_a x) - g (ℓ_d x) := by
    simpa only [d_coeff, g'] using hftc
  dsimp only [b_rhs, dl', dgam]
  rw [hd_eq]
  dsimp only [g, paperI] at hBa hBd ⊢
  linarith

/-- Discrepancy witness (`fracCauchy.tex:1240`): replacing `U^†` by `U^α` inside `d_j^α`
violates the exact DAE identity whenever `U_y^α ≠ U_y^†` and `dl ≠ 0`. -/
theorem erratum_fracCauchy_1240_mixed_dae :
    let U_a : ℝ → ℝ → ℝ := fun _ y ↦ y
    let Uy_a : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let Ux_a : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let U_d : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Uy_d : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Ux_d : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ℓ_a : ℝ → ℝ := fun _ ↦ 1
    let ℓ'_a : ℝ → ℝ := fun _ ↦ 0
    let gam_a : ℝ → ℝ := fun _ ↦ -1
    let ℓ_d : ℝ → ℝ := fun _ ↦ 0
    let ℓ'_d : ℝ → ℝ := fun _ ↦ 0
    let gam_d : ℝ → ℝ := fun _ ↦ 0
    paperI U_a Uy_a Ux_a ℓ'_a gam_a 0 (ℓ_a 0) = 0 ∧
      paperI U_d Uy_d Ux_d ℓ'_d gam_d 0 (ℓ_d 0) = 0 ∧
      (-(Ux_d 0 (ℓ_d 0)) * (ℓ'_a 0 - ℓ'_d 0) +
        (∫ θ in (0 : ℝ)..1,
          paperI Uy_a (fun _ _ ↦ 0) (fun _ _ ↦ 0) ℓ'_a gam_a 0
            (ℓ_d 0 + θ * (ℓ_a 0 - ℓ_d 0))) * (ℓ_a 0 - ℓ_d 0) +
        U_d 0 (ℓ_d 0) * (gam_a 0 - gam_d 0)) ≠
      -paperI (fun s y ↦ U_a s y - U_d s y) (fun s y ↦ Uy_a s y - Uy_d s y)
        (fun s y ↦ Ux_a s y - Ux_d s y) ℓ'_a gam_a 0 (ℓ_a 0) := by
  simp [paperI]

/-- Discrepancy witness (`fracCauchy.tex:1256–1258`): `‖b_j^α‖_C` depends on first-order
derivatives of `u_+^{α,†} - u_+^†` and cannot be bounded by any multiple of the `C⁰` norm alone;
here `v_k(x, y) = ε sin(k x)` satisfies `|v_k| ≤ ε` everywhere while `|I(v_k; 1, 0; 0, y)| = k ε`.
(Moreover, line 1258 cites `Lemma 1.4`, a numbering typo for `Lemma 1.3` / `lem:rateEbounds`.) -/
theorem erratum_fracCauchy_1256_c0_insufficient :
    ∀ C : ℝ, ∀ ε > 0, ∃ k : ℕ, ∃ y : ℝ,
      let v : ℝ → ℝ → ℝ := fun x _ ↦ ε * Real.sin ((k : ℝ) * x)
      let vy : ℝ → ℝ → ℝ := fun _ _ ↦ 0
      let vx : ℝ → ℝ → ℝ := fun x _ ↦ ε * (k : ℝ) * Real.cos ((k : ℝ) * x)
      (∀ x y', |v x y'| ≤ ε) ∧
        C * ε < |paperI v vy vx (fun _ ↦ 1) (fun _ ↦ 0) 0 y| := by
  intro C ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt C
  refine ⟨k, 0, ?_, ?_⟩
  · intro x _
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)
  · simp only [paperI, mul_zero, Real.cos_zero, mul_one, zero_sub, add_zero, zero_mul,
      abs_neg, abs_mul, abs_of_pos hε, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    rw [abs_one, one_mul]
    nlinarith

end Papers.arxiv_2309_13617
