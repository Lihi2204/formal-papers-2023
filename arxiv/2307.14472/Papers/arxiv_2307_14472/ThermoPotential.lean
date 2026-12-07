module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v3),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2307_14472.SaddleAlpha

import PaperLib.Analysis.SpecialFunctions.RealPolylog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Thermodynamic Potential `φ(β, r)`, Continuity of `r_c`, and Radial Regularity

Formalizes the thermodynamic potential `thermoPotential β r` (`φ(β, r)`) of *R\'enyi Entropy of
Zeta-Urns* (`arXiv:2307.14472v3`), its variational representation, monotonicity, and
convexity/concavity, continuity of the critical inverse-density curve `critR` on `ℝ`, and radial
regularity across both the condensed and fluid phases:

* `thermoPotential`: `saddleAlpha β r + r * generatingFun β (saddleAlpha β r)` in the fluid
  phase `critR β < r` and `r * log ζ(β)` in the condensed phase `r ≤ critR β`.
* `thermoPotential_zero_beta`: closed-form identity `φ(0, r) = Real.binEntropy r` (`Eq. (h0)`).
* `thermoPotential_le_add_mul_generatingFun`, `thermoPotential_antitone_beta`,
  `convexOn_thermoPotential_beta`, `concaveOn_thermoPotential_r`: variational bound `φ ≤ α + r K_β`,
  antitonicity in `β`, convexity in `β`, and concavity in `r`.
* `continuous_critR`, `tendsto_critR_atTop`: global continuity of `r_c(β)` on `ℝ` and limit
  `r_c(β) → 1` as `β → ∞`.
* `hasDerivAt_thermoPotential_r`, `contDiffAt_thermoPotential`,
  `hasDerivAt_deriv_thermoPotential_r_fluid`, `deriv_two_thermoPotential_r_fluid_eq_polylog`,
  `deriv_two_thermoPotential_r_fluid_neg`, `deriv_two_thermoPotential_r_cond`: `C^1` regularity on
  `(0, 1)`, joint `C^∞` smoothness in the fluid phase, and second radial derivative formulas.

## Main declarations

* `thermoPotential`, `thermoPotential_def`, `thermoPotential_of_gt`, `thermoPotential_of_le`,
  `thermoPotential_eq_sub_div_deriv`, `thermoPotential_pos`, `thermoPotential_zero_beta`.
* `thermoPotential_le_add_mul_generatingFun`, `thermoPotential_le_mul_log_zeta`,
  `thermoPotential_antitone_beta`, `convexOn_thermoPotential_beta`, `concaveOn_thermoPotential_r`.
* `tendsto_critR_nhdsGT_two`, `continuous_critR`, `tendsto_critR_atTop`.
* `hasDerivWithinAt_Ici_of_tendsto_deriv`, `hasDerivWithinAt_Iic_of_tendsto_deriv`,
  `hasDerivAt_thermoPotential_r`, `continuousOn_thermoPotential_r`,
  `continuousOn_deriv_thermoPotential_r`, `contDiffAt_thermoPotential`,
  `hasDerivAt_deriv_thermoPotential_r_fluid`, `deriv_two_thermoPotential_r_fluid_eq_polylog`,
  `deriv_two_thermoPotential_r_fluid_neg`, `deriv_two_thermoPotential_r_cond`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v3`):
  - Eq. `(\ref{h0})` (`L247`), Eqs. `(\ref{pr1})`--`(\ref{phi_cond})` (`L284-L308`):
    `thermoPotential`, `thermoPotential_zero_beta`, `thermoPotential_eq_sub_div_deriv`.
  - Appendix (`L564-L600`, `L703-L706`): `hasDerivAt_thermoPotential_r`,
    `deriv_two_thermoPotential_r_fluid_eq_polylog`, `deriv_two_thermoPotential_r_cond`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators Finset Topology ContDiff
open Filter

/-! ### Thermodynamic Potential and Variational Properties -/

/-- Thermodynamic potential `φ(β, r)` (`Eqs. (pr2), (phi_cond)`), given by the fluid-phase
saddle-point formula `α(β, r) + r K_β(α(β, r))` for `critR β < r` and the condensed-phase
linear formula `r log ζ(β)` for `r ≤ critR β`. -/
noncomputable def thermoPotential (β r : ℝ) : ℝ :=
  if critR β < r then saddleAlpha β r + r * generatingFun β (saddleAlpha β r)
  else r * Real.log (riemannZeta (β : ℂ)).re

/-- Definitional formula for `thermoPotential`. -/
theorem thermoPotential_def (β r : ℝ) :
    thermoPotential β r =
      if critR β < r then saddleAlpha β r + r * generatingFun β (saddleAlpha β r)
      else r * Real.log (riemannZeta (β : ℂ)).re := by
  dsimp only [thermoPotential]

/-- Fluid-phase evaluation of `thermoPotential β r` for `critR β < r`. -/
theorem thermoPotential_of_gt {β r : ℝ} (h : critR β < r) :
    thermoPotential β r = saddleAlpha β r + r * generatingFun β (saddleAlpha β r) := by
  simp only [thermoPotential_def, h, ↓reduceIte]

/-- Condensed-phase evaluation of `thermoPotential β r` for `r ≤ critR β`. -/
theorem thermoPotential_of_le {β r : ℝ} (h : r ≤ critR β) :
    thermoPotential β r = r * Real.log (riemannZeta (β : ℂ)).re := by
  simp only [thermoPotential_def, not_lt.mpr h, ↓reduceIte]

private lemma two_lt_of_le_critR {β r : ℝ} (hr : 0 < r) (h : r ≤ critR β) : 2 < β := by
  by_contra hle; push Not at hle; rw [critR_of_le_two hle] at h; linarith

/-- Saddle-point quotient formula `φ(β, r) = α - K_β(α) / K_β'(α)` (`Eq. (pr2)`). -/
theorem thermoPotential_eq_sub_div_deriv {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    thermoPotential β r =
      saddleAlpha β r -
        generatingFun β (saddleAlpha β r) / deriv (generatingFun β) (saddleAlpha β r) := by
  rw [thermoPotential_of_gt hr1]
  let α : ℝ := saddleAlpha β r
  have hα : 0 < α := saddleAlpha_pos hr1 hr2
  have hrm : r = -(deriv (generatingFun β) α)⁻¹ :=
    (rMap_saddleAlpha hr1 hr2).symm.trans (rMap_eq_neg_inv_deriv_generatingFun β hα)
  calc
    α + r * generatingFun β α
        = α + -(deriv (generatingFun β) α)⁻¹ * generatingFun β α := by rw [← hrm]
    _ = α - generatingFun β α / deriv (generatingFun β) α := by ring

/-- For every `β : ℝ` and `r ∈ (0, 1)`, `0 < thermoPotential β r`. -/
theorem thermoPotential_pos (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    0 < thermoPotential β r := by
  by_cases hgt : critR β < r
  · rw [thermoPotential_of_gt hgt]
    have hα : 0 < saddleAlpha β r := saddleAlpha_pos hgt hr.2
    have hz : |Real.exp (-saddleAlpha β r)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have hlt_poly : Real.exp (-saddleAlpha β r) < Real.polylog β (Real.exp (-saddleAlpha β r)) := by
      rw [Real.polylog_def]
      have h01 : ∑ n ∈ ({0, 1} : Finset ℕ),
          (Real.exp (-saddleAlpha β r)) ^ (n + 1) / ((n + 1 : ℝ) ^ β) ≤
          ∑' n : ℕ, (Real.exp (-saddleAlpha β r)) ^ (n + 1) / ((n + 1 : ℝ) ^ β) :=
        (Real.summable_polylog_term β hz).sum_le_tsum _ fun _ _ ↦ by positivity
      simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), Nat.cast_zero, zero_add,
        pow_one, Real.one_rpow, div_one] at h01
      have h1_pos : 0 < (Real.exp (-saddleAlpha β r)) ^ (1 + 1) / ((1 + 1 : ℝ) ^ β) := by
        positivity
      linarith
    have hlog_gt : -saddleAlpha β r < generatingFun β (saddleAlpha β r) := by
      rw [generatingFun_def]
      calc -saddleAlpha β r = Real.log (Real.exp (-saddleAlpha β r)) := (Real.log_exp _).symm
        _ < Real.log (Real.polylog β (Real.exp (-saddleAlpha β r))) :=
            Real.log_lt_log (Real.exp_pos _) hlt_poly
    nlinarith [hr.1, hr.2]
  · push Not at hgt
    have hβ2 : 2 < β := two_lt_of_le_critR hr.1 hgt
    rw [thermoPotential_of_le hgt]
    exact mul_pos hr.1 (Real.log_pos (re_riemannZeta_gt_one (by linarith)))

/-- Closed form at `β = 0`: `thermoPotential 0 r = Real.binEntropy r` (`Eq. (h0)`). -/
theorem thermoPotential_zero_beta {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    thermoPotential 0 r = Real.binEntropy r := by
  have hcr : critR 0 < r := by rw [critR_of_le_two (by norm_num)]; exact hr.1
  let α₀ : ℝ := -Real.log (1 - r)
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hα₀ : 0 < α₀ := neg_pos.mpr (Real.log_neg h1r (by linarith [hr.1]))
  have hexp : Real.exp (-α₀) = 1 - r := by dsimp only [α₀]; rw [neg_neg, Real.exp_log h1r]
  have habs : |Real.exp (-α₀)| < 1 := by rw [hexp, abs_of_pos h1r]; linarith [hr.1]
  have hrm : rMap 0 α₀ = r := by
    rw [rMap_def, zero_sub, Real.polylog_zero_weight_eq habs, Real.polylog_neg_one_eq habs, hexp]
    have hne : (1 : ℝ) - (1 - r) ≠ 0 := by linarith [hr.1]
    field_simp [hne, h1r.ne']; ring
  have hsa : saddleAlpha 0 r = α₀ := (saddleAlpha_eq_iff hcr hr.2 hα₀).mpr hrm
  rw [thermoPotential_of_gt hcr, hsa, generatingFun_def, Real.polylog_zero_weight_eq habs, hexp]
  have hdiv : (1 - r) / (1 - (1 - r)) = (1 - r) / r := by congr 1; ring
  rw [hdiv, Real.log_div h1r.ne' hr.1.ne', Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def]
  dsimp only [α₀]; ring

/-- Variational upper bound: `thermoPotential β r ≤ α + r * generatingFun β α` for every
`β : ℝ`, `r ∈ (0, 1)`, and `α > 0`. -/
theorem thermoPotential_le_add_mul_generatingFun (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {α : ℝ} (hα : 0 < α) :
    thermoPotential β r ≤ α + r * generatingFun β α := by
  let g : ℝ → ℝ := fun a ↦ a + r * generatingFun β a
  have hg_deriv : ∀ a : ℝ, 0 < a → HasDerivAt g (1 - r / rMap β a) a := by
    intro a ha
    have h2 : HasDerivAt (fun x ↦ x + r * generatingFun β x)
        (1 + r * (-Real.polylog (β - 1) (Real.exp (-a)) /
          Real.polylog β (Real.exp (-a)))) a :=
      (hasDerivAt_id a).add ((hasDerivAt_generatingFun_alpha β ha).const_mul r)
    refine h2.congr_deriv ?_
    rw [rMap_def]
    have hz : Real.exp (-a) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)⟩
    have hp1 : Real.polylog β (Real.exp (-a)) ≠ 0 := (Real.polylog_pos β hz).ne'
    have hp2 : Real.polylog (β - 1) (Real.exp (-a)) ≠ 0 := (Real.polylog_pos (β - 1) hz).ne'
    field_simp [hp1, hp2]; ring
  by_cases hgt : critR β < r
  · rw [thermoPotential_of_gt hgt]
    let α₀ : ℝ := saddleAlpha β r
    have hα₀ : 0 < α₀ := saddleAlpha_pos hgt hr.2
    change g α₀ ≤ g α
    rcases le_total α₀ α with hle | hge
    · refine monotoneOn_of_deriv_nonneg (convex_Ici α₀)
        (fun x hx ↦ (hg_deriv x (hα₀.trans_le hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x (hα₀.trans_le (interior_subset hx))
          ).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_) Set.self_mem_Ici hle hle
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hg_deriv x (hα₀.trans hx)).deriv, sub_nonneg, div_le_one (rMap_pos β (hα₀.trans hx))]
      have hmono := (strictMonoOn_rMap_alpha β).monotoneOn hα₀ (hα₀.trans hx) hx.le
      rwa [rMap_saddleAlpha hgt hr.2] at hmono
    · refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 α₀)
        (fun x hx ↦ (hg_deriv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x (interior_subset hx).1
          ).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_) ⟨hα, hge⟩ ⟨hα₀, le_rfl⟩ hge
      rw [interior_Ioc, Set.mem_Ioo] at hx
      rw [(hg_deriv x hx.1).deriv, sub_nonpos, one_le_div (rMap_pos β hx.1)]
      have hmono := (strictMonoOn_rMap_alpha β).monotoneOn hx.1 hα₀ hx.2.le
      rwa [rMap_saddleAlpha hgt hr.2] at hmono
  · push Not at hgt
    have hβ2 : 2 < β := two_lt_of_le_critR hr.1 hgt
    rw [thermoPotential_of_le hgt]
    have hlim : Tendsto g (nhdsWithin 0 (Set.Ioi 0))
        (nhds (r * Real.log (riemannZeta (β : ℂ)).re)) := by
      have hid : Tendsto (fun a : ℝ ↦ a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [g] using
        hid.add ((tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).const_mul r)
    have hmono : MonotoneOn g (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioi, Set.mem_Ioi] at hx
      rw [(hg_deriv x hx).deriv, sub_nonneg, div_le_one (rMap_pos β hx)]
      have him : rMap β x ∈ Set.Ioo (critR β) 1 := by
        rw [← image_rMap_Ioi]; exact ⟨x, hx, rfl⟩
      exact hgt.trans him.1.le
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hα] with x hx
    exact hmono hx.1 hα hx.2.le

/-- In the condensed parameter regime `2 < β`, `thermoPotential β r ≤ r * log ζ(β)` for all
`r ∈ (0, 1)`. -/
theorem thermoPotential_le_mul_log_zeta {β : ℝ} (hβ : 2 < β) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    thermoPotential β r ≤ r * Real.log (riemannZeta (β : ℂ)).re := by
  have hlim : Tendsto (fun a : ℝ ↦ a + r * generatingFun β a) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (r * Real.log (riemannZeta (β : ℂ)).re)) := by
    have hid : Tendsto (fun a : ℝ ↦ a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hid.add ((tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).const_mul r)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  exact thermoPotential_le_add_mul_generatingFun β hr ha

/-- For fixed `r ∈ (0, 1)`, `β ↦ thermoPotential β r` is antitone on `ℝ`. -/
theorem thermoPotential_antitone_beta {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Antitone (fun β ↦ thermoPotential β r) := by
  intro β₁ β₂ hβ
  dsimp only
  by_cases hgt : critR β₁ < r
  · have hα : 0 < saddleAlpha β₁ r := saddleAlpha_pos hgt hr.2
    have hup := thermoPotential_le_add_mul_generatingFun β₂ hr hα
    have hK : generatingFun β₂ (saddleAlpha β₁ r) ≤ generatingFun β₁ (saddleAlpha β₁ r) := by
      have hz : Real.exp (-saddleAlpha β₁ r) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
      rw [generatingFun_def, generatingFun_def]
      exact Real.log_le_log (Real.polylog_pos β₂ hz)
        ((Real.strictAnti_polylog_left hz).antitone hβ)
    rw [thermoPotential_of_gt hgt]
    nlinarith [hr.1]
  · push Not at hgt
    have hβ₁2 : 2 < β₁ := two_lt_of_le_critR hr.1 hgt
    have hβ₂2 : 2 < β₂ := hβ₁2.trans_le hβ
    have hcr2 : r ≤ critR β₂ := hgt.trans ((strictMonoOn_critR).monotoneOn hβ₁2 hβ₂2 hβ)
    rw [thermoPotential_of_le hgt, thermoPotential_of_le hcr2]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log
      (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))) ?_) hr.1.le
    rw [← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β₂),
      ← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β₁),
      Real.polylog_def, Real.polylog_def]
    refine ((Real.summable_polylog_term_one_iff β₂).mpr (by linarith)).tsum_le_tsum
      (fun n ↦ ?_) ((Real.summable_polylog_term_one_iff β₁).mpr (by linarith))
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    simp only [one_pow]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 hβ)

private lemma generatingFun_convex_joint {β₁ β₂ α₁ α₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    generatingFun ((1 - t) * β₁ + t * β₂) ((1 - t) * α₁ + t * α₂) ≤
      (1 - t) * generatingFun β₁ α₁ + t * generatingFun β₂ α₂ := by
  let α : ℝ := (1 - t) * α₁ + t * α₂
  let β : ℝ := (1 - t) * β₁ + t * β₂
  have hα : 0 < α := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa [α] using hα₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hα₁.le) (mul_pos ht_pos hα₂)
  have hz₁ : Real.exp (-α₁) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₁)⟩
  have hz₂ : Real.exp (-α₂) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₂)⟩
  have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  let A : ℝ := Real.polylog β₁ (Real.exp (-α₁))
  let B : ℝ := Real.polylog β₂ (Real.exp (-α₂))
  have hA : 0 < A := Real.polylog_pos β₁ hz₁
  have hB : 0 < B := Real.polylog_pos β₂ hz₂
  let u : ℕ → ℝ := fun n ↦ (Real.exp (-α₁)) ^ (n + 1) / ((n + 1 : ℝ) ^ β₁)
  let v : ℕ → ℝ := fun n ↦ (Real.exp (-α₂)) ^ (n + 1) / ((n + 1 : ℝ) ^ β₂)
  let w : ℕ → ℝ := fun n ↦ (Real.exp (-α)) ^ (n + 1) / ((n + 1 : ℝ) ^ β)
  have hu_sum : Summable u := Real.summable_polylog_term β₁ (by rw [abs_of_pos hz₁.1]; exact hz₁.2)
  have hv_sum : Summable v := Real.summable_polylog_term β₂ (by rw [abs_of_pos hz₂.1]; exact hz₂.2)
  have hw_sum : Summable w := Real.summable_polylog_term β (by rw [abs_of_pos hz.1]; exact hz.2)
  have hterm : ∀ n : ℕ, w n / (A ^ (1 - t) * B ^ t) ≤ (1 - t) * (u n / A) + t * (v n / B) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hu_nn : 0 ≤ u n := div_nonneg (pow_nonneg (Real.exp_pos _).le _) (by positivity)
    have hv_nn : 0 ≤ v n := div_nonneg (pow_nonneg (Real.exp_pos _).le _) (by positivity)
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - t) (w₂ := t)
      (p₁ := u n / A) (p₂ := v n / B) (sub_nonneg.mpr ht1) ht0
      (div_nonneg hu_nn hA.le) (div_nonneg hv_nn hB.le) (by ring)
    refine le_trans (le_of_eq ?_) hgm
    rw [Real.div_rpow hu_nn hA.le, Real.div_rpow hv_nn hB.le]
    have hnum : (u n) ^ (1 - t) * (v n) ^ t = w n := by
      have exp_term (a b : ℝ) :
          (Real.exp (-a)) ^ (n + 1) / ((n + 1 : ℝ) ^ b) =
            Real.exp (-((n + 1 : ℝ) * a + b * Real.log (n + 1 : ℝ))) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hn, ← Real.exp_sub]
        congr 1; push_cast; ring
      rw [show u n = _ from exp_term α₁ β₁, show v n = _ from exp_term α₂ β₂,
        show w n = _ from exp_term α β, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1; dsimp only [α, β]; ring
    rw [← hnum]; ring
  have hrhs_sum : Summable (fun n : ℕ ↦ (1 - t) * (u n / A) + t * (v n / B)) :=
    ((hu_sum.div_const A).mul_left (1 - t)).add ((hv_sum.div_const B).mul_left t)
  have htsum_le := (hw_sum.div_const (A ^ (1 - t) * B ^ t)).tsum_le_tsum hterm hrhs_sum
  rw [tsum_div_const, ← Real.polylog_def,
    ((hu_sum.div_const A).mul_left (1 - t)).tsum_add ((hv_sum.div_const B).mul_left t),
    tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const,
    ← Real.polylog_def, ← Real.polylog_def] at htsum_le
  have hAB : (1 - t) * (A / A) + t * (B / B) = 1 := by
    rw [div_self hA.ne', div_self hB.ne']; ring
  have hle1 : Real.polylog β (Real.exp (-α)) / (A ^ (1 - t) * B ^ t) ≤ 1 := htsum_le.trans_eq hAB
  rw [div_le_one (mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _))] at hle1
  have hlog := Real.log_le_log (Real.polylog_pos β hz) hle1
  rw [Real.log_mul (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hB _).ne',
    Real.log_rpow hA, Real.log_rpow hB] at hlog
  simpa only [generatingFun_def, A, B, α, β] using hlog

/-- For fixed `r ∈ (0, 1)`, `β ↦ thermoPotential β r` is convex on `ℝ`. -/
theorem convexOn_thermoPotential_beta {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ConvexOn ℝ Set.univ (fun β ↦ thermoPotential β r) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hbound : ∀ α₁ α₂ : ℝ, 0 < α₁ → 0 < α₂ →
      thermoPotential (a * β₁ + (1 - a) * β₂) r ≤
        a * (α₁ + r * generatingFun β₁ α₁) + (1 - a) * (α₂ + r * generatingFun β₂ α₂) := by
    intro α₁ α₂ hα₁ hα₂
    have hα : 0 < (1 - a) * α₂ + a * α₁ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simpa using hα₂
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hb hα₂.le) (mul_pos ha_pos hα₁)
    have hup := thermoPotential_le_add_mul_generatingFun (a * β₁ + (1 - a) * β₂) hr hα
    have hj := generatingFun_convex_joint (β₁ := β₂) (β₂ := β₁) ha (by linarith : a ≤ 1) hα₂ hα₁
    rw [show a * β₁ + (1 - a) * β₂ = (1 - a) * β₂ + a * β₁ by ring] at hup ⊢
    nlinarith [hr.1]
  have step : ∀ b0 : ℝ, ∀ ε > 0, ∃ α > 0,
      α + r * generatingFun b0 α < thermoPotential b0 r + ε := by
    intro b0 ε hε
    by_cases hgt : critR b0 < r
    · exact ⟨saddleAlpha b0 r, saddleAlpha_pos hgt hr.2,
        by rw [thermoPotential_of_gt hgt]; linarith⟩
    · push Not at hgt
      have hb2 : 2 < b0 := two_lt_of_le_critR hr.1 hgt
      have hlim : Tendsto (fun α : ℝ ↦ α + r * generatingFun b0 α)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (thermoPotential b0 r)) := by
        rw [thermoPotential_of_le hgt]
        have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hid.add
          ((tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).const_mul r)
      exact Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin
        (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨α₁, hα₁, hlt₁⟩ := step β₁ (ε / 2) (half_pos hε)
  obtain ⟨α₂, hα₂, hlt₂⟩ := step β₂ (ε / 2) (half_pos hε)
  dsimp only [smul_eq_mul]
  calc thermoPotential (a * β₁ + (1 - a) * β₂) r
      ≤ a * (α₁ + r * generatingFun β₁ α₁) + (1 - a) * (α₂ + r * generatingFun β₂ α₂) :=
        hbound α₁ α₂ hα₁ hα₂
    _ ≤ a * (thermoPotential β₁ r + ε / 2) + (1 - a) * (thermoPotential β₂ r + ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hlt₁.le ha) (mul_le_mul_of_nonneg_left hlt₂.le hb)
    _ = a * thermoPotential β₁ r + (1 - a) * thermoPotential β₂ r + ε / 2 := by ring
    _ ≤ a * thermoPotential β₁ r + (1 - a) * thermoPotential β₂ r + ε := by linarith

/-- For fixed `β : ℝ`, `r ↦ thermoPotential β r` is concave on `(0, 1)`. -/
theorem concaveOn_thermoPotential_r (β : ℝ) :
    ConcaveOn ℝ (Set.Ioo 0 1) (thermoPotential β) := by
  refine ⟨convex_Ioo 0 1, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  let r : ℝ := a • r₁ + b • r₂
  have hr : r ∈ Set.Ioo 0 1 := (convex_Ioo 0 1) hr₁ hr₂ ha hb hab
  change a * thermoPotential β r₁ + b * thermoPotential β r₂ ≤ thermoPotential β r
  by_cases hgt : critR β < r
  · have hα : 0 < saddleAlpha β r := saddleAlpha_pos hgt hr.2
    have h1 := thermoPotential_le_add_mul_generatingFun β hr₁ hα
    have h2 := thermoPotential_le_add_mul_generatingFun β hr₂ hα
    rw [thermoPotential_of_gt hgt]
    change a * thermoPotential β r₁ + b * thermoPotential β r₂ ≤
      saddleAlpha β r + (a * r₁ + b * r₂) * generatingFun β (saddleAlpha β r)
    nlinarith
  · push Not at hgt
    have hβ2 : 2 < β := two_lt_of_le_critR hr.1 hgt
    have h1 := thermoPotential_le_mul_log_zeta hβ2 hr₁
    have h2 := thermoPotential_le_mul_log_zeta hβ2 hr₂
    rw [thermoPotential_of_le hgt]
    change a * thermoPotential β r₁ + b * thermoPotential β r₂ ≤
      (a * r₁ + b * r₂) * Real.log (riemannZeta (β : ℂ)).re
    nlinarith

/-! ### Global Continuity and Large-`β` Limit of `r_c(β)` -/

private lemma tendsto_re_riemannZeta_nhdsGT_one :
    Tendsto (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  rw [tendsto_atTop]
  intro K
  have hnot : ¬Summable (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) := fun hs ↦
    Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
      simpa [Nat.cast_add, Nat.cast_one] using hs))
  have hunb : ∃ M : ℕ, K < ∑ n ∈ Finset.range M, (n + 1 : ℝ)⁻¹ := by
    by_contra hle; push Not at hle
    exact hnot (summable_of_sum_range_le (fun _ ↦ by positivity) hle)
  obtain ⟨M, hM⟩ := hunb
  have hcont : ContinuousAt (fun s : ℝ ↦ ∑ n ∈ Finset.range M, (n + 1 : ℝ) ^ (-s)) 1 := by
    fun_prop (disch := intro; positivity)
  have hval1 : (∑ n ∈ Finset.range M, (n + 1 : ℝ) ^ (-(1 : ℝ))) =
      ∑ n ∈ Finset.range M, (n + 1 : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun n _ ↦ Real.rpow_neg_one _
  have hmem := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))).eventually
    (Ioi_mem_nhds (hval1 ▸ hM))
  filter_upwards [self_mem_nhdsWithin, hmem] with s hs hs_gt
  have hs1 : 1 < s := hs
  rw [← Real.polylog_one_right_eq_re_riemannZeta hs1, Real.polylog_def]
  have hsum := (Real.summable_polylog_term_one_iff s).mpr hs1
  have hsum_le : (∑ n ∈ Finset.range M, (n + 1 : ℝ) ^ (-s)) ≤
      ∑' n : ℕ, (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s) := by
    have heq : (∑ n ∈ Finset.range M, (n + 1 : ℝ) ^ (-s)) =
        ∑ n ∈ Finset.range M, (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [one_pow, one_div, Real.rpow_neg (by positivity)]
    rw [heq]
    exact hsum.sum_le_tsum _ fun _ _ ↦ by positivity
  exact (hs_gt.trans_le hsum_le).le

/-- Right-hand limit `r_c(β) → 0` as `β → 2⁺`. -/
theorem tendsto_critR_nhdsGT_two :
    Tendsto critR (nhdsWithin 2 (Set.Ioi 2)) (nhds 0) := by
  have hz_shift : Tendsto (fun b : ℝ ↦ b - 1) (nhdsWithin (2 : ℝ) (Set.Ioi 2))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun b : ℝ ↦ b - 1) (nhds (2 : ℝ)) (nhds (1 : ℝ)) := by
        convert (continuous_sub_right (1 : ℝ)).tendsto (2 : ℝ) using 2
        norm_num
      exact hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (2 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with b hb
      change 1 < b - 1; linarith [Set.mem_Ioi.mp hb]
  have hden := tendsto_re_riemannZeta_nhdsGT_one.comp hz_shift
  have hnum_bdd : ∀ᶠ b : ℝ in nhdsWithin 2 (Set.Ioi 2),
      0 ≤ (riemannZeta (b : ℂ)).re ∧
        (riemannZeta (b : ℂ)).re ≤ (riemannZeta ((2 : ℝ) : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb2 : 2 < b := hb
    refine ⟨(zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).le, ?_⟩
    rw [← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < b),
      ← Real.polylog_one_right_eq_re_riemannZeta (by norm_num : (1 : ℝ) < 2),
      Real.polylog_def, Real.polylog_def]
    refine ((Real.summable_polylog_term_one_iff b).mpr (by linarith)).tsum_le_tsum
      (fun n ↦ ?_) ((Real.summable_polylog_term_one_iff 2).mpr one_lt_two)
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    simp only [one_pow]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  have hlim_zero : Tendsto (fun b : ℝ ↦
      (riemannZeta ((2 : ℝ) : ℂ)).re / (riemannZeta ((b - 1 : ℝ) : ℂ)).re)
      (nhdsWithin 2 (Set.Ioi 2)) (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b _; exact critR_nonneg b
  · filter_upwards [self_mem_nhdsWithin, hnum_bdd] with b hb hb_bdd
    rw [critR_of_gt_two hb]
    have hden_pos : 0 < (riemannZeta ((b - 1 : ℝ) : ℂ)).re :=
      zero_lt_one.trans (re_riemannZeta_gt_one (by linarith [Set.mem_Ioi.mp hb]))
    exact div_le_div_of_nonneg_right hb_bdd.2 hden_pos.le

/-- Global continuity of `critR` on `ℝ`. -/
theorem continuous_critR : Continuous critR := by
  rw [continuous_iff_continuousAt]
  intro β
  rcases lt_trichotomy β 2 with hlt | rfl | hgt
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Eventually.mono (Iio_mem_nhds hlt) fun b hb ↦ (critR_of_le_two hb.le).symm)
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun b hb ↦ critR_of_le_two (le_of_lt hb)) (critR_of_le_two le_rfl)
    · rw [ContinuousWithinAt, critR_of_le_two le_rfl]
      exact tendsto_critR_nhdsGT_two
  · exact (continuousOn_critR.continuousAt (Ioi_mem_nhds hgt))

/-- As `β → +∞`, `critR β → 1`. -/
theorem tendsto_critR_atTop : Tendsto critR atTop (nhds 1) := by
  have hz : Tendsto (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) atTop (nhds 1) := by
    refine (Real.tendsto_polylog_atTop ⟨zero_le_one, le_rfl⟩).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact Real.polylog_one_right_eq_re_riemannZeta hs
  have hsub : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1) tendsto_id).congr fun s ↦ by dsimp; ring
  have hz1 : Tendsto (fun s : ℝ ↦ (riemannZeta ((s - 1 : ℝ) : ℂ)).re) atTop (nhds 1) :=
    hz.comp hsub
  have hdiv : Tendsto (fun b : ℝ ↦
      (riemannZeta (b : ℂ)).re / (riemannZeta ((b - 1 : ℝ) : ℂ)).re) atTop (nhds (1 / 1)) :=
    hz.div hz1 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with b hb
  exact (critR_of_gt_two hb).symm

/-! ### Radial Regularity, Joint Smoothness, and Second Radial Derivative -/

/-- Radial derivative of `thermoPotential β` in the fluid phase `critR β < r < 1`. -/
theorem hasDerivAt_thermoPotential_r_fluid {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    HasDerivAt (thermoPotential β) (generatingFun β (saddleAlpha β r)) r := by
  let α : ℝ := saddleAlpha β r
  have hα : 0 < α := saddleAlpha_pos hr1 hr2
  have hcd_α : ContDiffAt ℝ ∞ (saddleAlpha β) r :=
    (contDiffAt_saddleAlpha hr1 hr2).comp r (contDiff_const.prodMk contDiff_id).contDiffAt
  have hd_α : HasDerivAt (saddleAlpha β) (deriv (saddleAlpha β) r) r :=
    (hcd_α.differentiableAt (by simp)).hasDerivAt
  have hd_K : HasDerivAt (fun x ↦ generatingFun β (saddleAlpha β x))
      (deriv (generatingFun β) α * deriv (saddleAlpha β) r) r := by
    have hg := hasDerivAt_generatingFun_alpha β hα
    exact (by simpa [hg.deriv] using hg : HasDerivAt (generatingFun β)
      (deriv (generatingFun β) α) α).comp r hd_α
  have hval : thermoPotential β =ᶠ[nhds r]
      (fun x ↦ saddleAlpha β x + x * generatingFun β (saddleAlpha β x)) := by
    filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx
    exact thermoPotential_of_gt hx.1
  refine ((hd_α.add ((hasDerivAt_id r).mul hd_K)).congr_of_eventuallyEq hval).congr_deriv ?_
  have hr_eq : r = -(deriv (generatingFun β) α)⁻¹ :=
    (rMap_saddleAlpha hr1 hr2).symm.trans (rMap_eq_neg_inv_deriv_generatingFun β hα)
  have hdK_ne : deriv (generatingFun β) α ≠ 0 := by
    rw [(hasDerivAt_generatingFun_alpha β hα).deriv]
    have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
    exact div_ne_zero (neg_ne_zero.mpr (Real.polylog_pos (β - 1) hz).ne')
      (Real.polylog_pos β hz).ne'
  have hcancel : 1 + r * deriv (generatingFun β) α = 0 := by
    rw [hr_eq, neg_mul, inv_mul_cancel₀ hdK_ne, add_neg_cancel]
  calc deriv (saddleAlpha β) r + (1 * generatingFun β α +
        r * (deriv (generatingFun β) α * deriv (saddleAlpha β) r))
      = generatingFun β α +
          deriv (saddleAlpha β) r * (1 + r * deriv (generatingFun β) α) := by ring
    _ = generatingFun β α := by rw [hcancel, mul_zero, add_zero]

/-- Radial derivative of `thermoPotential β` in the condensed interior `0 < r < critR β`. -/
theorem hasDerivAt_thermoPotential_r_cond {β r : ℝ} (hr1 : r < critR β) :
    HasDerivAt (thermoPotential β) (Real.log (riemannZeta (β : ℂ)).re) r := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x * Real.log (riemannZeta (β : ℂ)).re)
      (1 * Real.log (riemannZeta (β : ℂ)).re) r :=
    (hasDerivAt_id r).mul_const _
  rw [one_mul] at hlin
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hr1] with x hx
  exact thermoPotential_of_le (le_of_lt hx)

/-- Right-hand derivative extension to `[a, ∞)` from interior derivative limits `g x → L`
as `x → a⁺`. -/
theorem hasDerivWithinAt_Ici_of_tendsto_deriv {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt f (Set.Ici a) a)
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x)
    (hlim : Tendsto g (nhdsWithin a (Set.Ioi a)) (nhds L)) :
    HasDerivWithinAt f L (Set.Ici a) a := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  have hmem : Set.Ioo a (a + min δ (b - a)) ∈ nhdsWithin a (Set.Ioi a \ {a}) := by
    refine nhdsWithin_mono a Set.sdiff_subset ?_
    exact Ioo_mem_nhdsGT (lt_add_of_pos_right a (lt_min hδ0 (sub_pos.mpr hab)))
  filter_upwards [hmem] with x hx
  have hcont_seg : ContinuousOn f (Set.Icc a x) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · exact hcont.mono Set.Icc_subset_Ici_self
    · exact (hderiv y ⟨hy_gt, hy.2.trans_lt (hx.2.trans_le (by linarith [min_le_right δ (b - a)]))⟩
        ).continuousAt.continuousWithinAt
  have hdiff_seg : ∀ y ∈ Set.Ioo a x, HasDerivAt f (g y) y := fun y hy ↦
    hderiv y ⟨hy.1, hy.2.trans (hx.2.trans_le (by linarith [min_le_right δ (b - a)]))⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f g hx.1 hcont_seg hdiff_seg
  have hξ_dist : dist ξ a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
    linarith [hξ_mem.2, hx.2, min_le_left δ (b - a)]
  rw [dist_eq_norm, Real.norm_eq_abs, slope_def_field, ← hξ_eq]
  exact hδ hξ_mem.1 hξ_dist

/-- Left-hand derivative extension to `(-∞, b]` from interior derivative limits `g x → L`
as `x → b⁻`. -/
theorem hasDerivWithinAt_Iic_of_tendsto_deriv {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt f (Set.Iic b) b)
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x)
    (hlim : Tendsto g (nhdsWithin b (Set.Iio b)) (nhds L)) :
    HasDerivWithinAt f L (Set.Iic b) b := by
  let F : ℝ → ℝ := fun y ↦ f (-y)
  let G : ℝ → ℝ := fun y ↦ -g (-y)
  have hneg_map : Set.MapsTo (fun y : ℝ ↦ -y) (Set.Ici (-b)) (Set.Iic b) := fun y hy ↦ by
    simp only [Set.mem_Ici, Set.mem_Iic] at hy ⊢; linarith
  have hF_cont : ContinuousWithinAt F (Set.Ici (-b)) (-b) := by
    have hcont' : ContinuousWithinAt f (Set.Iic b) (-(-b)) := by simpa only [neg_neg] using hcont
    exact ContinuousWithinAt.comp hcont' continuous_neg.continuousWithinAt hneg_map
  have hF_deriv : ∀ y ∈ Set.Ioo (-b) (-a), HasDerivAt F (G y) y := fun y hy ↦ by
    have hy' : -y ∈ Set.Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hd := (hderiv (-y) hy').comp y (hasDerivAt_neg y)
    simpa [F, G, Function.comp_def, mul_neg_one] using hd
  have hF_lim : Tendsto G (nhdsWithin (-b) (Set.Ioi (-b))) (nhds (-L)) := by
    have hmap : Tendsto (fun y : ℝ ↦ -y) (nhdsWithin (-b) (Set.Ioi (-b)))
        (nhdsWithin b (Set.Iio b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun y : ℝ ↦ -y) (nhds (-b)) (nhds b) := by
          simpa using continuous_neg.continuousAt.tendsto (x := -b)
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : -b < y)
        change -y < b; linarith
    exact (hlim.neg).comp hmap
  have hR := hasDerivWithinAt_Ici_of_tendsto_deriv (neg_lt_neg hab) hF_cont hF_deriv hF_lim
  have hback : Set.MapsTo (fun x : ℝ ↦ -x) (Set.Iic b) (Set.Ici (-b)) := fun x hx ↦ by
    simp only [Set.mem_Iic, Set.mem_Ici] at hx ⊢; linarith
  have hc2 := (by simpa using hR : HasDerivWithinAt F (-L) (Set.Ici (-b)) (-b)).comp b
    (hasDerivAt_neg b).hasDerivWithinAt hback
  have heq : F ∘ Neg.neg = f := funext fun x ↦ by dsimp [F]; rw [neg_neg]
  rw [heq, mul_neg_one, neg_neg] at hc2
  exact hc2

/-- Full `C^1` radial differentiability of `thermoPotential β` on `(0, 1)`, including the phase
boundary `r = critR β`. -/
theorem hasDerivAt_thermoPotential_r (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (thermoPotential β)
      (if critR β < r then generatingFun β (saddleAlpha β r)
       else Real.log (riemannZeta (β : ℂ)).re) r := by
  rcases lt_trichotomy (critR β) r with hgt | heq | hlt
  · simp only [hgt, ↓reduceIte]; exact hasDerivAt_thermoPotential_r_fluid hgt hr.2
  · have hcr : r = critR β := heq.symm
    have hβ2 : 2 < β := two_lt_of_le_critR hr.1 (le_of_eq hcr)
    simp only [lt_irrefl, hcr, ↓reduceIte]
    have hleft : HasDerivWithinAt (thermoPotential β) (Real.log (riemannZeta (β : ℂ)).re)
        (Set.Iic (critR β)) (critR β) := by
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ x * Real.log (riemannZeta (β : ℂ)).re)
          (1 * Real.log (riemannZeta (β : ℂ)).re) (Set.Iic (critR β)) (critR β) :=
        (hasDerivAt_id (critR β)).mul_const _ |>.hasDerivWithinAt
      rw [one_mul] at hlin
      exact hlin.congr (fun x hx ↦ thermoPotential_of_le hx) (thermoPotential_of_le le_rfl)
    have hlimK : Tendsto (fun x ↦ generatingFun β (saddleAlpha β x))
        (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds (Real.log (riemannZeta (β : ℂ)).re)) :=
      (tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).comp
        (tendsto_saddleAlpha_nhdsGT_critR β)
    have hlim_val : Tendsto (thermoPotential β)
        (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds (thermoPotential β (critR β))) := by
      rw [thermoPotential_of_le le_rfl]
      have hα_lim : Tendsto (saddleAlpha β) (nhdsWithin (critR β) (Set.Ioi (critR β)))
          (nhds 0) := (tendsto_saddleAlpha_nhdsGT_critR β).mono_right nhdsWithin_le_nhds
      have hid : Tendsto (fun x : ℝ ↦ x) (nhdsWithin (critR β) (Set.Ioi (critR β)))
          (nhds (critR β)) := continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsum := hα_lim.add (hid.mul hlimK)
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : critR β < x)
      exact (thermoPotential_of_gt hx).symm
    have hcont : ContinuousWithinAt (thermoPotential β) (Set.Ici (critR β)) (critR β) := by
      rw [← Set.insert_Ioi, continuousWithinAt_insert_self]
      exact hlim_val
    have hright : HasDerivWithinAt (thermoPotential β) (Real.log (riemannZeta (β : ℂ)).re)
        (Set.Ici (critR β)) (critR β) :=
      hasDerivWithinAt_Ici_of_tendsto_deriv (critR_lt_one β) hcont
        (fun x hx ↦ hasDerivAt_thermoPotential_r_fluid hx.1 hx.2) hlimK
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]; exact hasDerivAt_thermoPotential_r_cond hlt

/-- Continuity of `thermoPotential β` on `(0, 1)`. -/
theorem continuousOn_thermoPotential_r (β : ℝ) : ContinuousOn (thermoPotential β) (Set.Ioo 0 1) :=
  fun _ hr ↦ (hasDerivAt_thermoPotential_r β hr).continuousAt.continuousWithinAt

/-- Continuity of the radial derivative `∂_r thermoPotential β` on `(0, 1)`. -/
theorem continuousOn_deriv_thermoPotential_r (β : ℝ) :
    ContinuousOn (fun r ↦ deriv (thermoPotential β) r) (Set.Ioo 0 1) := by
  have heq : Set.EqOn (fun r ↦ deriv (thermoPotential β) r)
      (fun r ↦ if critR β < r then generatingFun β (saddleAlpha β r)
        else Real.log (riemannZeta (β : ℂ)).re) (Set.Ioo 0 1) :=
    fun r hr ↦ (hasDerivAt_thermoPotential_r β hr).deriv
  refine ContinuousOn.congr ?_ heq
  intro r hr
  rcases lt_trichotomy (critR β) r with hgt | hcr | hlt
  · have hα : 0 < saddleAlpha β r := saddleAlpha_pos hgt hr.2
    have hcd_α : ContDiffAt ℝ ∞ (saddleAlpha β) r :=
      (contDiffAt_saddleAlpha hgt hr.2).comp r (contDiff_const.prodMk contDiff_id).contDiffAt
    have hcd_K : ContDiffAt ℝ ∞ (fun x ↦ generatingFun β (saddleAlpha β x)) r := by
      have hg_cd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ generatingFun q.1 q.2) (β, saddleAlpha β r) :=
        contDiffAt_generatingFun hα
      have hf_cd : ContDiffAt ℝ ∞ (fun x : ℝ ↦ (β, saddleAlpha β x)) r :=
        (contDiffAt_const (c := β)).prodMk hcd_α
      have hres := hg_cd.comp r hf_cd
      exact hres
    refine hcd_K.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [hgt])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x (hx : critR β < x)
    simp [hx]
  · have hβ2 : 2 < β := two_lt_of_le_critR hr.1 (le_of_eq hcr.symm)
    have hc_le : ContinuousWithinAt
        (fun x ↦ if critR β < x then generatingFun β (saddleAlpha β x)
          else Real.log (riemannZeta (β : ℂ)).re) (Set.Iic r) r := by
      refine (continuousWithinAt_const (b := Real.log (riemannZeta (β : ℂ)).re)).congr
        (fun x hx ↦ ?_) (by simp [hcr])
      have hle : x ≤ critR β := by simpa [hcr] using hx
      simp [not_lt.mpr hle]
    have hc_gt : ContinuousWithinAt
        (fun x ↦ if critR β < x then generatingFun β (saddleAlpha β x)
          else Real.log (riemannZeta (β : ℂ)).re) (Set.Ioi r) r := by
      have hlim := (tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).comp
        (tendsto_saddleAlpha_nhdsGT_critR β)
      change Tendsto _ (nhdsWithin r (Set.Ioi r)) (nhds _)
      rw [← hcr]
      simp only [lt_irrefl, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : critR β < x)
      simp [hx]
    have hc : ContinuousAt
        (fun x ↦ if critR β < x then generatingFun β (saddleAlpha β x)
          else Real.log (riemannZeta (β : ℂ)).re) r := by
      rw [← continuousWithinAt_univ, ← Set.Iic_union_Ioi (a := r)]
      exact hc_le.union hc_gt
    exact hc.continuousWithinAt
  · refine (continuousWithinAt_const (b := Real.log (riemannZeta (β : ℂ)).re)).congr_of_eventuallyEq
        ?_ (by simp [not_lt.mpr hlt.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x (hx : x < critR β)
    simp [not_lt.mpr hx.le]

/-- Joint `C^∞` smoothness of `(β, r) ↦ thermoPotential β r` on the fluid region
`{ (β, r) | critR β < r < 1 }`. -/
theorem contDiffAt_thermoPotential {β₀ r₀ : ℝ} (hr1 : critR β₀ < r₀) (hr2 : r₀ < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ thermoPotential p.1 p.2) (β₀, r₀) := by
  have hα₀ : 0 < saddleAlpha β₀ r₀ := saddleAlpha_pos hr1 hr2
  have hcd_α := contDiffAt_saddleAlpha hr1 hr2
  have hcd_K :
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ generatingFun p.1 (saddleAlpha p.1 p.2)) (β₀, r₀) :=
    ContDiffAt.comp (g := fun q : ℝ × ℝ ↦ generatingFun q.1 q.2) (β₀, r₀)
      (contDiffAt_generatingFun hα₀) (contDiffAt_fst.prodMk hcd_α)
  have hcd_tot := hcd_α.add (contDiff_snd.contDiffAt.mul hcd_K)
  have hopen : IsOpen {p : ℝ × ℝ | critR p.1 < p.2} :=
    isOpen_lt (continuous_critR.comp continuous_fst) continuous_snd
  refine hcd_tot.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hr1] with p (hp : critR p.1 < p.2)
  exact thermoPotential_of_gt hp

/-- Radial `C^∞` smoothness of `thermoPotential β` in the condensed interior `0 < r < critR β`. -/
theorem contDiffAt_thermoPotential_r_cond {β r₀ : ℝ} (hr1 : r₀ < critR β) :
    ContDiffAt ℝ ∞ (thermoPotential β) r₀ := by
  have hlin : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x * Real.log (riemannZeta (β : ℂ)).re) r₀ :=
    (contDiff_id.mul contDiff_const).contDiffAt
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hr1] with x hx
  exact thermoPotential_of_le (le_of_lt hx)

/-- Second radial derivative of `thermoPotential β` in the fluid phase `critR β < r < 1`:
`∂_r^2 φ(β, r) = -(r * ∂_α rMap(β, α(β, r)))⁻¹`. -/
theorem hasDerivAt_deriv_thermoPotential_r_fluid {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    HasDerivAt (fun x ↦ deriv (thermoPotential β) x)
      (-(r * deriv (rMap β) (saddleAlpha β r))⁻¹) r := by
  let α : ℝ := saddleAlpha β r
  have hα : 0 < α := saddleAlpha_pos hr1 hr2
  have hd_α := hasDerivAt_saddleAlpha_r hr1 hr2
  have hd_K := hasDerivAt_generatingFun_alpha β hα
  have hd_comp : HasDerivAt (fun x ↦ generatingFun β (saddleAlpha β x))
      (deriv (generatingFun β) α * (deriv (rMap β) α)⁻¹) r := by
    exact (by simpa [hd_K.deriv] using hd_K : HasDerivAt (generatingFun β)
      (deriv (generatingFun β) α) α).comp r hd_α
  have heq : (fun x ↦ deriv (thermoPotential β) x) =ᶠ[nhds r]
      (fun x ↦ generatingFun β (saddleAlpha β x)) := by
    filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx
    exact (hasDerivAt_thermoPotential_r_fluid hx.1 hx.2).deriv
  refine (hd_comp.congr_of_eventuallyEq heq).congr_deriv ?_
  have hr_eq : deriv (generatingFun β) α = -r⁻¹ := by
    have h1 : r = -(deriv (generatingFun β) α)⁻¹ :=
      (rMap_saddleAlpha hr1 hr2).symm.trans (rMap_eq_neg_inv_deriv_generatingFun β hα)
    have hdne : deriv (generatingFun β) α ≠ 0 := by
      intro h0; rw [h0, inv_zero, neg_zero] at h1; linarith [critR_nonneg β]
    calc deriv (generatingFun β) α
        = ((-(deriv (generatingFun β) α)⁻¹)⁻¹) * (-1) := by rw [inv_neg, inv_inv]; ring
      _ = -(r⁻¹) := by rw [← h1]; ring
  rw [hr_eq, mul_inv_rev]
  ring

/-- Closed polylogarithm formula for `∂_r^2 φ(β, r)` in the fluid phase `critR β < r < 1`:
`∂_r^2 φ(β, r) = -Li_{β-1}^3 / (Li_β (Li_β Li_{β-2} - Li_{β-1}^2))`. -/
theorem deriv_two_thermoPotential_r_fluid_eq_polylog {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    deriv (fun x ↦ deriv (thermoPotential β) x) r =
      -(Real.polylog (β - 1) (Real.exp (-saddleAlpha β r))) ^ 3 /
        (Real.polylog β (Real.exp (-saddleAlpha β r)) *
          (Real.polylog β (Real.exp (-saddleAlpha β r)) *
              Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
            Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) ^ 2)) := by
  set α : ℝ := saddleAlpha β r
  have hα : 0 < α := saddleAlpha_pos hr1 hr2
  have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  have hb0 : Real.polylog β (Real.exp (-α)) ≠ 0 := (Real.polylog_pos β hz).ne'
  have hb1 : Real.polylog (β - 1) (Real.exp (-α)) ≠ 0 := (Real.polylog_pos (β - 1) hz).ne'
  have hd_rm_pos : 0 < deriv (rMap β) α := deriv_rMap_alpha_pos β hα
  have hr_eq : r = Real.polylog β (Real.exp (-α)) / Real.polylog (β - 1) (Real.exp (-α)) :=
    (rMap_saddleAlpha hr1 hr2).symm.trans (rMap_def β α)
  rw [(hasDerivAt_deriv_thermoPotential_r_fluid hr1 hr2).deriv,
    (hasDerivAt_rMap_alpha β hα).deriv]
  change -(r * ((Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
      Real.polylog (β - 1) (Real.exp (-α)) ^ 2) /
    Real.polylog (β - 1) (Real.exp (-α)) ^ 2))⁻¹ = _
  rw [hr_eq]
  have hden : Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
      Real.polylog (β - 1) (Real.exp (-α)) ^ 2 ≠ 0 := by
    have hd' := hd_rm_pos
    rw [(hasDerivAt_rMap_alpha β hα).deriv] at hd'
    exact (div_pos_iff.mp hd' |>.elim (fun h ↦ h.1.ne') (fun h ↦ h.1.ne))
  field_simp [hb0, hb1, hden]

/-- In the fluid phase `critR β < r < 1`, `∂_r^2 φ(β, r) < 0`. -/
theorem deriv_two_thermoPotential_r_fluid_neg {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    deriv (fun x ↦ deriv (thermoPotential β) x) r < 0 := by
  rw [(hasDerivAt_deriv_thermoPotential_r_fluid hr1 hr2).deriv]
  exact neg_lt_zero.mpr (inv_pos.mpr (mul_pos ((critR_nonneg β).trans_lt hr1)
    (deriv_rMap_alpha_pos β (saddleAlpha_pos hr1 hr2))))

/-- In the condensed interior `r < critR β`, `∂_r^2 φ(β, r) = 0`. -/
theorem deriv_two_thermoPotential_r_cond {β r : ℝ} (hr1 : r < critR β) :
    deriv (fun x ↦ deriv (thermoPotential β) x) r = 0 := by
  have heq : (fun x ↦ deriv (thermoPotential β) x) =ᶠ[nhds r]
      fun _ ↦ Real.log (riemannZeta (β : ℂ)).re := by
    filter_upwards [Iio_mem_nhds hr1] with x hx
    exact (hasDerivAt_thermoPotential_r_cond hx).deriv
  rw [heq.deriv_eq, deriv_const]

end Papers.arxiv_2307_14472
