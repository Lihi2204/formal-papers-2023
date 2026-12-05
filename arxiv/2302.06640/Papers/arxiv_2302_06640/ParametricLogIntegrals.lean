module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06640.CyclotomicBeta

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Parametric Logarithmic Integral Families on `[0, 1]` and `(0, ∞)`

This module formalizes under standard Lean axioms the general parametric logarithmic integral
identity on `[0, 1]` and `(0, ∞)` and its `m = 1, 2, 3` specializations from Section 2 of
Necdet Batir, *Logarithmic integrals with applications to BBP and Euler-type sums*
(`arXiv:2302.06640v1`), together with all `Summable`, `IntervalIntegrable`, and `IntegrableOn`
convergence guards.

## Main declarations

* `batirCompKernel`, `batirCompKernel_def`,
  `intervalIntegrable_rpow_sub_two_add_one_mul_log_div`,
  `integrableOn_and_integral_batirCompKernel`.
* `summable_batirGammaSeries`,
  `integrableOn_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one`,
  `intervalIntegrable_batir_main`,
  `integral_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one`,
  `integral_unit_batir_main`, `integral_unit_batir_main_of_even`,
  `integral_unit_batir_main_of_odd`.
* `integral_unit_batir_cor_one`, `summable_batir_cor_two`, `integral_unit_batir_cor_two`,
  `summable_batir_cor_three`, `integral_unit_batir_cor_three`.

## Source correspondence

* `\label{e:16}`, `\label{e:22}`: `batirCompKernel`, `batirCompKernel_def`,
  `integrableOn_and_integral_batirCompKernel`, `summable_batirGammaSeries`,
  `integrableOn_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one`,
  `integral_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one`.
* `\label{Theorem1}`, `\label{e:15}`: `intervalIntegrable_batir_main`,
  `integral_unit_batir_main`, `integral_unit_batir_main_of_even`,
  `integral_unit_batir_main_of_odd`.
* `\label{Corollary1}`, `\label{Corollary3}`:
  `integral_unit_batir_cor_one`, `summable_batir_cor_two`, `integral_unit_batir_cor_two`,
  `summable_batir_cor_three`, `integral_unit_batir_cor_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Shared interval-integrability and half-line inversion decomposition -/

/-- Continuity of `log (x ^ α + 1) / (x ^ β + 1)` on `[0, 1]` for `0 ≤ α` and `0 ≤ β`. -/
theorem continuousOn_log_rpow_add_one_div {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ContinuousOn (fun x : ℝ ↦ log (x ^ α + 1) / (x ^ β + 1)) (uIcc 0 1) := by
  have hcont_α : ContinuousOn (fun x : ℝ ↦ x ^ α + 1) (uIcc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα).add continuousOn_const
  have hcont_β : ContinuousOn (fun x : ℝ ↦ x ^ β + 1) (uIcc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ).add continuousOn_const
  have hpos_α : ∀ x ∈ uIcc (0 : ℝ) 1, x ^ α + 1 ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx; linarith [rpow_nonneg hx.1 α]
  have hpos_β : ∀ x ∈ uIcc (0 : ℝ) 1, x ^ β + 1 ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx; linarith [rpow_nonneg hx.1 β]
  exact (hcont_α.log hpos_α).div hcont_β hpos_β

/-- Interval integrability of `(x ^ (β - 2) + 1) * log (x ^ α + 1) / (x ^ β + 1)` on `[0, 1]`
for `0 ≤ α` and `1 < β`. -/
theorem intervalIntegrable_rpow_sub_two_add_one_mul_log_div {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 1 < β) :
    IntervalIntegrable
      (fun x : ℝ ↦ (x ^ (β - 2) + 1) * log (x ^ α + 1) / (x ^ β + 1)) volume 0 1 := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (β - 2) + 1) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).add intervalIntegrable_const
  exact (hint.mul_continuousOn (continuousOn_log_rpow_add_one_div hα (by linarith))).congr
    fun _ _ ↦ (mul_div_assoc _ _ _).symm

/-- The half-line inversion kernel `u ^ (β - 2) * (log (u ^ α + 1) - α * log u) / (u ^ β + 1)`
arising from the `x = 1 / u` decomposition on `[0, 1]` and `(0, ∞)`. -/
noncomputable def batirCompKernel (α β u : ℝ) : ℝ :=
  u ^ (β - 2) * (log (u ^ α + 1) - α * log u) / (u ^ β + 1)

/-- Definitional unfolding of `batirCompKernel`. -/
theorem batirCompKernel_def (α β u : ℝ) :
    batirCompKernel α β u = u ^ (β - 2) * (log (u ^ α + 1) - α * log u) / (u ^ β + 1) := by
  rfl

private lemma image_inv_Ioi_one : (·⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
  refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ⟨x⁻¹, (one_lt_inv₀ hx0).mpr hx1, inv_inv x⟩⟩
  rintro ⟨u, hu1, rfl⟩
  exact ⟨inv_pos.mpr (zero_lt_one.trans hu1), inv_lt_one_of_one_lt₀ hu1⟩

private lemma inv_pullback_eq_batirCompKernel {α β u : ℝ} (hu : 0 < u) :
    |-(u ^ 2)⁻¹| • (log ((u⁻¹) ^ α + 1) / ((u⁻¹) ^ β + 1)) = batirCompKernel α β u := by
  have huα : 0 < u ^ α := rpow_pos_of_pos hu α
  have huβ : 0 < u ^ β := rpow_pos_of_pos hu β
  have h1α : (u⁻¹) ^ α + 1 = (u ^ α + 1) / u ^ α := by
    rw [inv_rpow hu.le]; field_simp [huα.ne']; ring
  have h1β : (u⁻¹) ^ β + 1 = (u ^ β + 1) / u ^ β := by
    rw [inv_rpow hu.le]; field_simp [huβ.ne']; ring
  have hlog : log ((u⁻¹) ^ α + 1) = log (u ^ α + 1) - α * log u := by
    rw [h1α, log_div (by positivity) huα.ne', log_rpow hu]
  have hpow : (u ^ 2)⁻¹ * u ^ β = u ^ (β - 2) := by
    rw [← rpow_natCast u 2, Nat.cast_ofNat, ← rpow_neg hu.le, ← rpow_add hu]
    congr 1; ring
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), hlog, h1β, batirCompKernel]
  calc (u ^ 2)⁻¹ * ((log (u ^ α + 1) - α * log u) / ((u ^ β + 1) / u ^ β))
      = ((u ^ 2)⁻¹ * u ^ β) * (log (u ^ α + 1) - α * log u) / (u ^ β + 1) := by
          field_simp [huβ.ne', show u ^ β + 1 ≠ 0 by positivity]
    _ = u ^ (β - 2) * (log (u ^ α + 1) - α * log u) / (u ^ β + 1) := by rw [hpow]

/-- Half-line integrability of `batirCompKernel α β` and unit-interval inversion decomposition
for `0 ≤ α` and `1 < β`. -/
theorem integrableOn_and_integral_batirCompKernel {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 < β) :
    IntegrableOn (batirCompKernel α β) (Ioi 0) ∧
      (∫ x in (0 : ℝ)..1, (x ^ (β - 2) + 1) * log (x ^ α + 1) / (x ^ β + 1)) =
        (∫ u in Ioi (0 : ℝ), batirCompKernel α β u) +
          α * ((polygamma 1 ((2 * β - 1) / (2 * β)) - polygamma 1 ((β - 1) / (2 * β))) /
            (4 * β ^ 2)) := by
  have hint_main := intervalIntegrable_rpow_sub_two_add_one_mul_log_div hα hβ
  have hint_cont : IntervalIntegrable (fun x : ℝ ↦ log (x ^ α + 1) / (x ^ β + 1)) volume 0 1 :=
    (continuousOn_log_rpow_add_one_div hα (by linarith)).intervalIntegrable
  have hint_rpow : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (β - 2) * log (x ^ α + 1) / (x ^ β + 1)) volume 0 1 :=
    (hint_main.sub hint_cont).congr fun x _ ↦ by ring
  have hint_log := intervalIntegrable_rpow_mul_log_div_rpow_add_one hβ
  have hint_K_Ioc : IntegrableOn (batirCompKernel α β) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hint_rpow.sub (hint_log.const_mul α))).congr_fun
      (fun u _ ↦ by dsimp only [batirCompKernel]; ring) measurableSet_Ioc
  have hint_cont_Ioo : IntegrableOn (fun x : ℝ ↦ log (x ^ α + 1) / (x ^ β + 1)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_cont
  have hderiv_inv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt (·⁻¹) (-(u ^ 2)⁻¹) (Ioi 1) u :=
    fun u hu ↦ (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt
  have hint_K_Ioi1 : IntegrableOn (batirCompKernel α β) (Ioi 1) := by
    rw [← image_inv_Ioi_one, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv_inv inv_injective.injOn] at hint_cont_Ioo
    exact hint_cont_Ioo.congr_fun
      (fun u hu ↦ inv_pullback_eq_batirCompKernel (zero_lt_one.trans hu)) measurableSet_Ioi
  have hint_K : IntegrableOn (batirCompKernel α β) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_K_Ioc.union hint_K_Ioi1
  refine ⟨hint_K, ?_⟩
  have hsplit_main : (∫ x in (0 : ℝ)..1, (x ^ (β - 2) + 1) * log (x ^ α + 1) / (x ^ β + 1)) =
      (∫ x in (0 : ℝ)..1, x ^ (β - 2) * log (x ^ α + 1) / (x ^ β + 1)) +
        ∫ x in (0 : ℝ)..1, log (x ^ α + 1) / (x ^ β + 1) := by
    rw [← intervalIntegral.integral_add hint_rpow hint_cont]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hpart1 : (∫ x in (0 : ℝ)..1, x ^ (β - 2) * log (x ^ α + 1) / (x ^ β + 1)) =
      (∫ u in Ioc (0 : ℝ) 1, batirCompKernel α β u) +
        α * ∫ u in (0 : ℝ)..1, u ^ (β - 2) * log u / (u ^ β + 1) := by
    have hint_log_Ioc : IntegrableOn (fun u : ℝ ↦ α * (u ^ (β - 2) * log u / (u ^ β + 1)))
        (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hint_log.const_mul α)
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul, ← integral_add hint_K_Ioc hint_log_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by dsimp only [batirCompKernel]; ring
  have hpart2 : (∫ x in (0 : ℝ)..1, log (x ^ α + 1) / (x ^ β + 1)) =
      ∫ u in Ioi (1 : ℝ), batirCompKernel α β u := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← image_inv_Ioi_one, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hderiv_inv inv_injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      inv_pullback_eq_batirCompKernel (zero_lt_one.trans hu)
  have hunion : (∫ u in Ioc (0 : ℝ) 1, batirCompKernel α β u) +
      (∫ u in Ioi (1 : ℝ), batirCompKernel α β u) = ∫ u in Ioi (0 : ℝ), batirCompKernel α β u := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_K_Ioc hint_K_Ioi1,
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hsplit_main, hpart1, hpart2, integral_unit_rpow_mul_log_div_rpow_add_one hβ]
  linarith [hunion]

/-! ### Half-line evaluation and main parametric unit-interval family -/

private lemma mul_one_sub_le_quarter (s : ℝ) : s * (1 - s) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (s - 1 / 2)]

private lemma summable_and_integral_log_batirCosNode {q : ℝ} (hq : 1 < q) {m k : ℕ}
    (hk : k < m / 2) :
    Summable (fun p : ℕ ↦
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (p + 1)).factorial : ℝ))) ∧
      (∫ s in Ioo (0 : ℝ) 1,
        s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) *
          log (1 - 2 * s * (1 - s) * (batirCosNode m k + 1))) =
        -∑' p : ℕ,
          (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
            (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
              ((2 * (p + 1)).factorial : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have ha0 : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hb0 : 0 < 1 / q := by positivity
  set c : ℝ := 2 * (batirCosNode m k + 1)
  have hc_pos : 0 < c := by dsimp [c]; linarith [batirCosNode_add_one_pos hk]
  have hc_lt : c < 4 := by dsimp [c]; linarith [batirCosNode_add_one_lt_two hk]
  let F : ℕ → ℝ → ℝ := fun p s ↦
    ((2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
      (s ^ (((p + 1 : ℝ) + 1 - 1 / q) - 1) * (1 - s) ^ (((p + 1 : ℝ) + 1 / q) - 1))
  have hF_int : ∀ p : ℕ, Integrable (F p) (volume.restrict (Ioo (0 : ℝ) 1)) := fun p ↦
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) p], by linarith [Nat.cast_nonneg (α := ℝ) p]⟩)
      |>.const_mul _
  have hF_val : ∀ p : ℕ, (∫ s in Ioo (0 : ℝ) 1, F p s) =
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (p + 1)).factorial : ℝ)) := fun p ↦ by
    have hap : 0 < (p + 1 : ℝ) + 1 - 1 / q := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hbp : 0 < (p + 1 : ℝ) + 1 / q := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hsum_ab : ((p + 1 : ℝ) + 1 - 1 / q) + ((p + 1 : ℝ) + 1 / q) =
        (((2 * (p + 1) : ℕ) : ℝ) + 1) := by push_cast; ring
    dsimp only [F]
    rw [integral_const_mul, betaIntegral_eq_gamma_div hap hbp, hsum_ab, Gamma_nat_eq_factorial,
      mul_comm (Gamma ((p + 1 : ℝ) + 1 - 1 / q))]
  have hF_nn : ∀ p : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F p s := fun p s hs ↦ by
    dsimp [F]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (batirCosNode_add_one_pos hk).le _)) (by positivity))
      (mul_nonneg (rpow_nonneg hs.1.le _) (rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
  have hF_norm : ∀ p : ℕ, (∫ s in Ioo (0 : ℝ) 1, ‖F p s‖) = ∫ s in Ioo (0 : ℝ) 1, F p s :=
    fun p ↦ setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ Real.norm_of_nonneg (hF_nn p s hs)
  have hF_pt : ∀ p : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1,
      F p s = (c * (s * (1 - s))) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1)) := fun p s hs ↦ by
    have hs_pow : s ^ (((p + 1 : ℝ) + 1 - 1 / q) - 1) = s ^ (p + 1) * s ^ (-(1 / q)) := by
      rw [← rpow_natCast, ← rpow_add hs.1]; congr 1; push_cast; ring
    have h1s_pow : (1 - s) ^ (((p + 1 : ℝ) + 1 / q) - 1) =
        (1 - s) ^ (p + 1) * (1 - s) ^ (1 / q - 1) := by
      rw [← rpow_natCast, ← rpow_add (sub_pos.mpr hs.2)]; congr 1; push_cast; ring
    dsimp [F, c]
    rw [hs_pow, h1s_pow, mul_pow, mul_pow, mul_pow]; ring
  have hbase_int : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1)) (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha0, hb0⟩).congr_fun
      (fun s _ ↦ by dsimp only; rw [show (1 - 1 / q) - 1 = -(1 / q) by ring]) measurableSet_Ioo
  have hsum_norm : Summable fun p : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, ‖F p s‖ := by
    set B₀ : ℝ := ∫ s in Ioo (0 : ℝ) 1, s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1)
    have hg : Summable fun p : ℕ ↦ (c / 4) ^ (p + 1) * B₀ := by
      simpa only [pow_succ', mul_assoc] using
        ((summable_geometric_of_lt_one (div_nonneg hc_pos.le (by norm_num))
          (by linarith)).mul_right B₀).mul_left (c / 4)
    refine hg.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [hF_norm, ← integral_const_mul]
    refine setIntegral_mono_on (hF_int p) (hbase_int.const_mul _) measurableSet_Ioo fun s hs ↦ ?_
    rw [hF_pt p s hs]
    have hcs_nn : 0 ≤ c * (s * (1 - s)) :=
      mul_nonneg hc_pos.le (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
    have hcs_le : c * (s * (1 - s)) ≤ c / 4 := by
      nlinarith [mul_one_sub_le_quarter s, hc_pos]
    have hpow_le : (c * (s * (1 - s))) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) ≤ (c / 4) ^ (p + 1) := by
      calc (c * (s * (1 - s))) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)
          ≤ (c * (s * (1 - s))) ^ (p + 1) / 1 :=
            div_le_div_of_nonneg_left (pow_nonneg hcs_nn _) zero_lt_one
              (by exact_mod_cast Nat.succ_pos p)
        _ ≤ (c / 4) ^ (p + 1) := by rw [div_one]; exact pow_le_pow_left₀ hcs_nn hcs_le _
    exact mul_le_mul_of_nonneg_right hpow_le
      (mul_nonneg (rpow_nonneg hs.1.le _) (rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
  have hsum_series : Summable fun p : ℕ ↦
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (p + 1)).factorial : ℝ)) :=
    hsum_norm.congr fun p ↦ by rw [hF_norm, hF_val]
  refine ⟨hsum_series, ?_⟩
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have htsum_eq := hhas.tsum_eq
  simp_rw [hF_val] at htsum_eq
  rw [htsum_eq, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have habs_lt : |c * (s * (1 - s))| < 1 := by
    rw [abs_of_pos (mul_pos hc_pos (mul_pos hs.1 (sub_pos.mpr hs.2)))]
    nlinarith [mul_one_sub_le_quarter s, hc_pos, hc_lt]
  have hlog_sum := ((hasSum_pow_div_log_of_abs_lt_one habs_lt).mul_right
    (s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1))).congr_fun (g := fun p ↦ F p s)
    fun p ↦ (hF_pt p s hs).trans (by push_cast; rfl)
  rw [hlog_sum.tsum_eq,
    show 2 * s * (1 - s) * (batirCosNode m k + 1) = c * (s * (1 - s)) by dsimp [c]; ring]
  ring

/-- Summability of the Gamma-series summand associated with `batirCosNode m k` for `1 < q`
and `k < m / 2`. -/
theorem summable_batirGammaSeries {q : ℝ} (hq : 1 < q) {m k : ℕ} (hk : k < m / 2) :
    Summable fun p : ℕ ↦
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (p + 1)).factorial : ℝ)) :=
  (summable_and_integral_log_batirCosNode hq hk).1

/-- Integrability of `u ^ (q - 2) * log (u ^ (m * q) + 1) / (u ^ q + 1)` on `(0, ∞)` for `1 < q`
and `1 ≤ m`. -/
theorem integrableOn_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one {q : ℝ} (hq : 1 < q)
    {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ u ^ (q - 2) * log (u ^ ((m : ℝ) * q) + 1) / (u ^ q + 1)) (Set.Ioi 0) := by
  have hmq : 0 < (m : ℝ) * q := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hK := (integrableOn_and_integral_batirCompKernel hmq.le hq).1
  have hB := (integrableOn_Ioi_rpow_mul_log_div_rpow_add_one hq).const_mul ((m : ℝ) * q)
  exact (hK.add hB).congr_fun
    (fun u _ ↦ by simp only [Pi.add_apply, batirCompKernel]; ring) measurableSet_Ioi

/-- Interval integrability of `(x ^ (q - 2) + 1) * log (x ^ (m * q) + 1) / (x ^ q + 1)` on
`[0, 1]` for `1 < q` and every `m : ℕ`. -/
theorem intervalIntegrable_batir_main {q : ℝ} (hq : 1 < q) (m : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ (x ^ (q - 2) + 1) * log (x ^ ((m : ℝ) * q) + 1) / (x ^ q + 1))
      MeasureTheory.volume 0 1 :=
  intervalIntegrable_rpow_sub_two_add_one_mul_log_div (by positivity) hq

/-- Evaluation of the improper logarithmic integral
`∫ u in (0, ∞), u ^ (q - 2) * log (u ^ (m * q) + 1) / (u ^ q + 1)` for `1 < q` and `1 ≤ m` in
terms of the cyclotomic Gamma series and `digamma (1 / q) - digamma 1`. -/
theorem integral_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one {q : ℝ} (hq : 1 < q)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (q - 2) * log (u ^ ((m : ℝ) * q) + 1) / (u ^ q + 1)) =
      -(1 / q) *
        (∑ k ∈ Finset.range (m / 2),
          ∑' p : ℕ,
            (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
              (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
                ((2 * (p + 1)).factorial : ℝ))) -
        (m : ℝ) * π / (q * sin (π / q)) * (digamma (1 / q) - digamma 1) := by
  have hq0 : 0 < q := by linarith
  have ha0 : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hb0 : 0 < 1 / q := by positivity
  have hrpow : (∫ u in Ioi (0 : ℝ), u ^ (q - 2) * log (u ^ ((m : ℝ) * q) + 1) / (u ^ q + 1)) =
      (1 / q) * ∫ y in Ioi (0 : ℝ), y ^ (-(1 / q)) * log (y ^ m + 1) / (1 + y) := by
    rw [← integral_comp_rpow_Ioi_of_pos
      (g := fun y : ℝ ↦ y ^ (-(1 / q)) * log (y ^ m + 1) / (1 + y)) hq0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hu_pow : u ^ (q - 1) * (u ^ q) ^ (-(1 / q)) = u ^ (q - 2) := by
      rw [← rpow_mul hu.le, show q * -(1 / q) = -1 by field_simp [hq0.ne'], ← rpow_add hu]
      congr 1; ring
    have hu_mq : (u ^ q) ^ m = u ^ ((m : ℝ) * q) := by
      rw [← rpow_natCast, ← rpow_mul hu.le, mul_comm]
    rw [smul_eq_mul, hu_mq, add_comm 1 (u ^ q)]
    calc u ^ (q - 2) * log (u ^ ((m : ℝ) * q) + 1) / (u ^ q + 1)
        = (1 / q) * (q * (u ^ (q - 1) * (u ^ q) ^ (-(1 / q))) *
            log (u ^ ((m : ℝ) * q) + 1) / (u ^ q + 1)) := by
              rw [hu_pow]; field_simp [hq0.ne']
      _ = 1 / q * (q * u ^ (q - 1) *
            ((u ^ q) ^ (-(1 / q)) * log (u ^ ((m : ℝ) * q) + 1) / (u ^ q + 1))) := by ring
  have hchart : (fun s : ℝ ↦ s / (1 - s)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
  have hpull : (∫ y in Ioi (0 : ℝ), y ^ (-(1 / q)) * log (y ^ m + 1) / (1 + y)) =
      ∫ s in Ioo (0 : ℝ) 1,
        s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) * log ((s / (1 - s)) ^ m + 1) := by
    rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s hs ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hs.2)).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hjac := TauCeti.abs_deriv_smul_one_add_rpow (1 - 1 / q) (1 / q) hs.2
    rw [show (1 - 1 / q) - 1 = -(1 / q) by ring,
      show -(1 - 1 / q + 1 / q) = (-1 : ℝ) by ring, rpow_neg_one, smul_eq_mul] at hjac
    rw [smul_eq_mul, show (s / (1 - s)) ^ (-(1 / q)) * log ((s / (1 - s)) ^ m + 1) /
        (1 + s / (1 - s)) = ((s / (1 - s)) ^ (-(1 / q)) * (1 + s / (1 - s))⁻¹) *
        log ((s / (1 - s)) ^ m + 1) by ring, ← mul_assoc, hjac]
  have hint_k : ∀ k ∈ Finset.range (m / 2), IntegrableOn
      (fun s : ℝ ↦ s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) *
        log (1 - 2 * s * (1 - s) * (batirCosNode m k + 1))) (Ioo 0 1) := fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk
    have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha0 hb0
      (u := 0) (v := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hcont : ContinuousOn
        (fun s : ℝ ↦ log (1 - 2 * s * (1 - s) * (batirCosNode m k + 1))) (uIcc 0 1) :=
      ContinuousOn.log (by fun_prop) fun s _ ↦ (one_sub_two_mul_batirCosNode_pos hk' s).ne'
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (hbeta.mul_continuousOn hcont)).congr_fun
      (fun s _ ↦ by dsimp only; rw [show (1 - 1 / q) - 1 = -(1 / q) by ring]) measurableSet_Ioo
  have hint_log1s : IntegrableOn
      (fun s : ℝ ↦ s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) * log (1 - s)) (Ioo 0 1) := by
    have hcomp := (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log hb0 ha0)).comp_sub_left 1).symm
    simp only [sub_self, sub_zero] at hcomp
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hcomp).congr_fun
      (fun s _ ↦ by dsimp only; simp only [sub_sub_cancel, show (1 - 1 / q) - 1 = -(1 / q) by ring]
                    ring)
      measurableSet_Ioo
  have hval_log1s : (∫ s in Ioo (0 : ℝ) 1,
      s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) * log (1 - s)) =
      π / sin (π / q) * (digamma (1 / q) - digamma 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ (1 - t) ^ (-(1 / q)) * t ^ (1 / q - 1) * log t) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [(intervalIntegral.integral_congr fun s _ ↦ by simp only [sub_sub_cancel]).trans hsub,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioo_one_sub_rpow_neg_inv_mul_rpow_mul_log hq]
  have hfac_int : (∫ s in Ioo (0 : ℝ) 1,
      s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) * log ((s / (1 - s)) ^ m + 1)) =
      (∑ k ∈ Finset.range (m / 2), ∫ s in Ioo (0 : ℝ) 1,
        s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) *
          log (1 - 2 * s * (1 - s) * (batirCosNode m k + 1))) -
        (m : ℝ) * ∫ s in Ioo (0 : ℝ) 1,
          s ^ (-(1 / q)) * (1 - s) ^ (1 / q - 1) * log (1 - s) := by
    rw [← integral_finsetSum _ hint_k, ← integral_const_mul,
      ← integral_sub (integrable_finsetSum _ hint_k) (hint_log1s.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hfac := log_one_sub_div_pow_add_one hm (sub_pos.mpr hs.2)
    simp only [sub_sub_cancel] at hfac
    have h2 : ∀ k, 1 - 2 * (1 - s) * s * (batirCosNode m k + 1) =
        1 - 2 * s * (1 - s) * (batirCosNode m k + 1) := fun _ ↦ by ring
    simp_rw [h2] at hfac
    rw [hfac, mul_sub, Finset.mul_sum]; ring
  rw [hrpow, hpull, hfac_int, hval_log1s,
    Finset.sum_congr rfl fun k hk ↦
      (summable_and_integral_log_batirCosNode hq (Finset.mem_range.mp hk)).2,
    Finset.sum_neg_distrib]
  ring

/-- Unified evaluation of `∫ x in 0..1, (x ^ (q - 2) + 1) * log (x ^ (m * q) + 1) / (x ^ q + 1)`
for all `1 < q` and `1 ≤ m`. -/
theorem integral_unit_batir_main {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, (x ^ (q - 2) + 1) * log (x ^ ((m : ℝ) * q) + 1) / (x ^ q + 1)) =
      (m : ℝ) / (4 * q) * (polygamma 1 ((2 * q - 1) / (2 * q)) -
          polygamma 1 ((q - 1) / (2 * q))) -
        1 / q *
          (∑ k ∈ Finset.range (m / 2),
            ∑' p : ℕ,
              (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
                (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
                  ((2 * (p + 1)).factorial : ℝ))) -
        (m : ℝ) * π / (q * sin (π / q)) * (digamma (1 - 1 / q) - digamma 1) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨_, hmain⟩ := integrableOn_and_integral_batirCompKernel
    (α := (m : ℝ) * q) (by positivity) hq
  have hA_int := integrableOn_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one hq hm
  have hB_int := integrableOn_Ioi_rpow_mul_log_div_rpow_add_one hq
  have hK_eq : (∫ u in Ioi (0 : ℝ), batirCompKernel ((m : ℝ) * q) q u) =
      (∫ u in Ioi (0 : ℝ), u ^ (q - 2) * log (u ^ ((m : ℝ) * q) + 1) / (u ^ q + 1)) -
        ((m : ℝ) * q) * ∫ u in Ioi (0 : ℝ), u ^ (q - 2) * log u / (u ^ q + 1) := by
    rw [← integral_const_mul, ← integral_sub hA_int (hB_int.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [batirCompKernel]; ring
  rw [hmain, hK_eq, integral_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one hq hm,
    integral_Ioi_rpow_mul_log_div_rpow_add_one hq]
  have hsin_ne : sin (π / q) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (div_pos pi_pos hq0)
      ((div_lt_iff₀ hq0).mpr (by nlinarith [pi_pos]))).ne'
  set S : ℝ := ∑ k ∈ Finset.range (m / 2), ∑' p : ℕ,
    (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
      (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
        ((2 * (p + 1)).factorial : ℝ))
  set P : ℝ := polygamma 1 ((2 * q - 1) / (2 * q)) - polygamma 1 ((q - 1) / (2 * q))
  set d1 : ℝ := digamma (1 / q)
  set d2 : ℝ := digamma (1 - 1 / q)
  field_simp [hq0.ne', hsin_ne]; ring

/-- Parametric unit-interval logarithmic integral evaluation for even `m ≥ 2` and `1 < q`. -/
theorem integral_unit_batir_main_of_even {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 2 ≤ m)
    (heven : Even m) :
    (∫ x in (0 : ℝ)..1, (x ^ (q - 2) + 1) * log (x ^ ((m : ℝ) * q) + 1) / (x ^ q + 1)) =
      (m : ℝ) / (4 * q) * (polygamma 1 ((2 * q - 1) / (2 * q)) -
          polygamma 1 ((q - 1) / (2 * q))) -
        1 / q *
          (∑ k ∈ Finset.range (m / 2),
            ∑' p : ℕ,
              (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
                (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
                  ((2 * (p + 1)).factorial : ℝ))) -
        (m : ℝ) * π / (q * sin (π / q)) * (digamma (1 - 1 / q) - digamma 1) := by
  obtain ⟨_, _⟩ := heven
  exact integral_unit_batir_main hq (by omega)

/-- Parametric unit-interval logarithmic integral evaluation for odd `m ≥ 1` and `1 < q`. -/
theorem integral_unit_batir_main_of_odd {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m)
    (hodd : Odd m) :
    (∫ x in (0 : ℝ)..1, (x ^ (q - 2) + 1) * log (x ^ ((m : ℝ) * q) + 1) / (x ^ q + 1)) =
      (m : ℝ) / (4 * q) * (polygamma 1 ((2 * q - 1) / (2 * q)) -
          polygamma 1 ((q - 1) / (2 * q))) -
        1 / q *
          (∑ k ∈ Finset.range ((m - 1) / 2),
            ∑' p : ℕ,
              (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
                (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
                  ((2 * (p + 1)).factorial : ℝ))) -
        (m : ℝ) * π / (q * sin (π / q)) * (digamma (1 - 1 / q) - digamma 1) := by
  obtain ⟨n, hn⟩ := hodd
  rw [show (m - 1) / 2 = m / 2 by omega]
  exact integral_unit_batir_main hq hm

/-! ### Specializations at `m = 1, 2, 3` -/

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ (q - 2) + 1) * log (x ^ q + 1) / (x ^ q + 1)`
for `1 < q` in terms of `polygamma 1` and `digamma`. -/
theorem integral_unit_batir_cor_one {q : ℝ} (hq : 1 < q) :
    (∫ x in (0 : ℝ)..1, (x ^ (q - 2) + 1) * log (x ^ q + 1) / (x ^ q + 1)) =
      1 / (4 * q) * (polygamma 1 ((2 * q - 1) / (2 * q)) -
          polygamma 1 ((q - 1) / (2 * q))) -
        π / (q * sin (π / q)) * (digamma (1 - 1 / q) - digamma 1) := by
  simpa using integral_unit_batir_main_of_odd hq (m := 1) le_rfl odd_one

/-- Summability of the Gamma series appearing in the `m = 2` specialization for `1 < q`. -/
theorem summable_batir_cor_two {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℕ ↦
      (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
        (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (k + 1)).factorial : ℝ)) := by
  refine (summable_batirGammaSeries hq (m := 2) (k := 0) (by omega)).congr fun k ↦ ?_
  rw [batirCosNode_two_zero, zero_add, one_pow, mul_one]

/-- Evaluation of `∫ x in 0..1, (x ^ (q - 2) + 1) * log (x ^ (2 * q) + 1) / (x ^ q + 1)`
for `1 < q`. -/
theorem integral_unit_batir_cor_two {q : ℝ} (hq : 1 < q) :
    (∫ x in (0 : ℝ)..1, (x ^ (q - 2) + 1) * log (x ^ (2 * q) + 1) / (x ^ q + 1)) =
      -(2 * π) / (q * sin (π / q)) * (digamma (1 - 1 / q) - digamma 1) +
        1 / (2 * q) * (polygamma 1 ((2 * q - 1) / (2 * q)) -
          polygamma 1 ((q - 1) / (2 * q))) -
        1 / q *
          ∑' k : ℕ,
            (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
              (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
                ((2 * (k + 1)).factorial : ℝ)) := by
  have h := integral_unit_batir_main_of_even hq (m := 2) le_rfl even_two
  simp only [Nat.cast_ofNat, show (2 : ℕ) / 2 = 1 by rfl, Finset.sum_range_one,
    batirCosNode_two_zero, zero_add, one_pow, mul_one] at h
  rw [h]; ring

/-- Summability of the Gamma series appearing in the `m = 3` specialization for `1 < q`. -/
theorem summable_batir_cor_three {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℕ ↦
      (3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
        (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (k + 1)).factorial : ℝ)) := by
  refine (summable_batirGammaSeries hq (m := 3) (k := 0) (by omega)).congr fun k ↦ ?_
  rw [batirCosNode_three_zero, ← mul_pow, show (2 : ℝ) * (1 / 2 + 1) = 3 by norm_num]

/-- Evaluation of `∫ x in 0..1, (x ^ (q - 2) + 1) * log (x ^ (3 * q) + 1) / (x ^ q + 1)`
for `1 < q`. -/
theorem integral_unit_batir_cor_three {q : ℝ} (hq : 1 < q) :
    (∫ x in (0 : ℝ)..1, (x ^ (q - 2) + 1) * log (x ^ (3 * q) + 1) / (x ^ q + 1)) =
      3 / (4 * q) * (polygamma 1 ((2 * q - 1) / (2 * q)) -
          polygamma 1 ((q - 1) / (2 * q))) -
        1 / q *
          (∑' k : ℕ,
            (3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
              (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
                ((2 * (k + 1)).factorial : ℝ))) -
        3 * π / (q * sin (π / q)) * (digamma (1 - 1 / q) - digamma 1) := by
  have h := integral_unit_batir_main_of_odd hq (m := 3) (by omega) (by decide)
  simp only [Nat.cast_ofNat, show (3 - 1) / 2 = 1 by rfl, Finset.sum_range_one,
    batirCosNode_three_zero] at h
  have htsum : (∑' p : ℕ,
      (2 : ℝ) ^ (p + 1) * (1 / 2 + 1 : ℝ) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / q) * Gamma ((p + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (p + 1)).factorial : ℝ))) =
      ∑' k : ℕ,
        (3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
            ((2 * (k + 1)).factorial : ℝ)) :=
    tsum_congr fun k ↦ by rw [← mul_pow, show (2 : ℝ) * (1 / 2 + 1) = 3 by norm_num]
  rw [h, htsum]


end Papers.arxiv_2302_06640
