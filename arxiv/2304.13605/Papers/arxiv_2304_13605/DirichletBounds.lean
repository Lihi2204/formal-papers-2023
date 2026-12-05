module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import Papers.arxiv_2304_13605.DirichletUncompleted
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros

/-!
# Quantitative Strip Bounds and Jensen Zero Counts for Primitive Dirichlet $L$-Functions

Internal analytic helper module for Section 4.2 (`QuadraticDensity.lean`) establishing uniform
strip bounds, zero multiplicity, finite zero finsets, and Jensen unit-band zero counts for
nonprincipal primitive complex Dirichlet characters.
-/

public section

open Complex ComplexConjugate Real Filter Set Finset Metric
open scoped Topology

namespace Papers.arxiv_2304_13605

open DirichletCharacter

/-! ### Section 1: Level lower bound and right-half-plane lower bounds -/

/-- Any nonprincipal Dirichlet character has level at least `3` (since levels `1` and `2` have
trivial unit groups). -/
theorem three_le_level_of_ne_one_dirichlet_bounds {R : Type*} [CommRing R] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter R q} (hne : χ ≠ 1) : 3 ≤ q := by
  have hq0 : q ≠ 0 := NeZero.ne q
  by_contra hlt
  have hq12 : q = 1 ∨ q = 2 := by omega
  rcases hq12 with rfl | rfl
  · exact hne (level_one χ)
  · apply hne
    ext u
    have hu : (u : ZMod 2) = 1 := by
      have h0 : (u : ZMod 2) ≠ 0 := u.ne_zero
      fin_cases u
      rfl
    rw [hu, map_one, map_one]

/-- On `Re s ≥ 2`, the continued $L$-function of any Dirichlet character satisfies
`1 / 4 ≤ ‖χ.LFunction s‖`. -/
theorem one_fourth_le_norm_LFunction_of_two_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 4 : ℝ) ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hLsum : LSeriesSummable (fun n : ℕ ↦ χ n) s := χ.LSeriesSummable_of_one_lt_re hs1
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) := hLsum
  have hsum_shift : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hnorm_le : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ ↦ χ k) s (n + 2)‖ ≤
      ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ := fun n ↦ by
    rw [LSeries.term_of_ne_zero (by omega), norm_div, norm_div, norm_one]
    have hcast : ((n + 2 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [hcast]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
  have hzeta_sum : Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) := by
    refine ((summable_nat_add_iff 2).mpr (Real.summable_nat_rpow_inv.mpr hs1)).congr fun n ↦ ?_
    have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hcast : (((n + 1 : ℕ) : ℂ) + 1) = (((n + 2 : ℕ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn]
  have htail_le : ‖∑' n : ℕ, LSeries.term (fun k : ℕ ↦ χ k) s (n + 2)‖ ≤ 3 / 4 := by
    have hsum2 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 2)) :=
      (summable_nat_add_iff 1).mpr hsum_shift
    refine (norm_tsum_le_tsum_norm hsum2.norm).trans ?_
    refine (hsum2.norm.tsum_le_tsum hnorm_le hzeta_sum).trans ?_
    rw [hzeta_sum.tsum_eq_zero_add]
    have h0 : ‖(1 : ℂ) / (((0 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 4 := by
      have h2 : (((0 + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le one_le_two hs
    have hshift2 :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff 1).mpr hzeta_sum
    have hrest : ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 2 := by
      have htele : HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) (1 / 2) := by
        have h1 : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
            1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := fun n ↦ by
          have ha : (n : ℝ) + 2 ≠ 0 := by positivity
          have hb : (n : ℝ) + 3 ≠ 0 := by positivity
          field_simp; ring
        simp_rw [h1]
        refine (hasSum_iff_tendsto_nat_of_nonneg
          (fun n ↦ by rw [← h1 n]; positivity) (1 / 2)).mpr ?_
        have hpar : ∀ N : ℕ, ∑ n ∈ range N, (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) =
            1 / 2 - 1 / ((N : ℝ) + 2) := fun N ↦ by
          induction N with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
        simp_rw [hpar]
        have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
          have h :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h.congr fun N ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa using tendsto_const_nhds.sub hlim
      rw [← htele.tsum_eq]
      refine hshift2.tsum_le_tsum (fun n ↦ ?_) htele.summable
      have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hcast : (((n + 1 + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ ((n : ℝ) + 3) ^ s.re :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
    linarith
  rw [χ.LFunction_eq_LSeries hs1, LSeries, hsum.tsum_eq_zero_add, hsum_shift.tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add, LSeries.term_of_ne_zero one_ne_zero, Nat.cast_one,
    map_one, Complex.one_cpow, div_one]
  have htri := norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, LSeries.term (fun k : ℕ ↦ χ k) s (n + 2))
  rw [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

/-- On `Re s ≥ 3`, the continued $L$-function of any Dirichlet character satisfies
`1 / 2 ≤ ‖χ.LFunction s‖`. -/
theorem half_le_norm_LFunction_of_three_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 3 ≤ s.re) :
    (1 / 2 : ℝ) ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs1
  have hsum_shift : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 2)) :=
    (summable_nat_add_iff 1).mpr hsum_shift
  have htele : HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
    have h1 : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦ by
      have ha : (n : ℝ) + 1 ≠ 0 := by positivity
      have hb : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    simp_rw [h1]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by rw [← h1 n]; positivity) 1).mpr ?_
    have hpar : ∀ N : ℕ, ∑ n ∈ range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hpar]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htail_le : ‖∑' n : ℕ, LSeries.term (fun k : ℕ ↦ χ k) s (n + 2)‖ ≤ 1 / 2 := by
    refine (norm_tsum_le_tsum_norm hsum2.norm).trans ?_
    have hhalf := htele.mul_left (1 / 2 : ℝ)
    rw [mul_one] at hhalf
    rw [← hhalf.tsum_eq]
    refine hsum2.norm.tsum_le_tsum (fun n ↦ ?_) hhalf.summable
    rw [LSeries.term_of_ne_zero (by omega), norm_div,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 2)]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : (2 : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ ((n : ℝ) + 2) ^ s.re := by
      calc (2 : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2))
          ≤ ((n : ℝ) + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 2)) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ = ((n : ℝ) + 2) ^ (3 : ℝ) := by
              rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ ((n : ℝ) + 2) ^ s.re :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    calc ‖χ (n + 2 : ℕ)‖ / ((n : ℝ) + 2) ^ s.re
        ≤ 1 / ((n : ℝ) + 2) ^ s.re := div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
      _ ≤ 1 / ((2 : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) h1
      _ = 1 / 2 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by field_simp
  rw [χ.LFunction_eq_LSeries hs1, LSeries, hsum.tsum_eq_zero_add, hsum_shift.tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add, LSeries.term_of_ne_zero one_ne_zero, Nat.cast_one,
    map_one, Complex.one_cpow, div_one]
  have htri := norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, LSeries.term (fun k : ℕ ↦ χ k) s (n + 2))
  rw [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

/-! ### Section 2: Asymmetric functional equation and strip growth -/

/-- **Asymmetric functional equation for even primitive nonprincipal Dirichlet $L$-functions**:
for even primitive `χ ≠ 1` and `Re s > 0`,
`χ.LFunction (1 - s) = χ.rootNumber * q ^ (s - 1/2) * Γ_ℂ(s) * cos (π s / 2) * χ⁻¹.LFunction s`. -/
theorem LFunction_one_sub_eq_of_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction (1 - s) =
      χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s * Complex.cos (π * s / 2) *
        χ⁻¹.LFunction s := by
  have hnot_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (TauCeti.LFunctions.dirichletData χ hχ).polarOrder (1 - s) = 0 := by
    rw [TauCeti.LFunctions.dirichletData_polarOrder_eq_zero χ hχ hne]; rfl
  have hγ : (TauCeti.LFunctions.dirichletData χ hχ).dual.gammaFactor (1 - (1 - s)) ≠ 0 := by
    rw [sub_sub_cancel, TauCeti.LFunctions.dirichletData_dual,
      TauCeti.LFunctions.dirichletData_gammaFactor]
    exact χ⁻¹.gammaFactor_ne_zero_of_re_pos hs
  have hfe :=
    uncompletedLFunction_eq_mul_dual_one_sub
      (TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ)
      (TauCeti.LFunctions.dirichletData_hasMeromorphicContinuation χ hχ) (s := 1 - s) hp hγ
  rw [sub_sub_cancel, TauCeti.LFunctions.dirichletData_dual,
    dirichletData_uncompletedLFunction_eq χ hχ hne,
    dirichletData_uncompletedLFunction_eq χ⁻¹ hχ.inv (inv_ne_one.mpr hne),
    TauCeti.LFunctions.dirichletData_rootNumber, TauCeti.LFunctions.dirichletData_conductor,
    PNat.mk_coe, TauCeti.LFunctions.AnalyticLFunctionData.invGammaFactor_def,
    TauCeti.LFunctions.dirichletData_gammaFactor,
    TauCeti.LFunctions.dirichletData_gammaFactor] at hfe
  have hexp : (1 : ℂ) / 2 - (1 - s) = s - 1 / 2 := by ring
  rw [hexp] at hfe
  rw [hfe]
  have hinv_even : χ⁻¹.Even := (even_inv_iff χ).mpr he
  rw [he.gammaFactor_def, hinv_even.gammaFactor_def, Complex.inv_Gammaℝ_one_sub hnot_neg]
  have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  calc χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) *
        (Complex.Gammaℂ s * Complex.cos (π * s / 2) * (Complex.Gammaℝ s)⁻¹) *
        Complex.Gammaℝ s * χ⁻¹.LFunction s
      = χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s * Complex.cos (π * s / 2) *
        ((Complex.Gammaℝ s)⁻¹ * Complex.Gammaℝ s) * χ⁻¹.LFunction s := by ring
    _ = χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s * Complex.cos (π * s / 2) *
        χ⁻¹.LFunction s := by rw [inv_mul_cancel₀ hGne, mul_one]

/-- **Asymmetric functional equation for odd primitive nonprincipal Dirichlet $L$-functions**:
for odd primitive `χ ≠ 1` and `Re s > 0`,
`χ.LFunction (1 - s) = χ.rootNumber * q ^ (s - 1/2) * Γ_ℂ(s) * sin (π s / 2) * χ⁻¹.LFunction s`. -/
theorem LFunction_one_sub_eq_of_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction (1 - s) =
      χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s * Complex.sin (π * s / 2) *
        χ⁻¹.LFunction s := by
  have hnot_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (TauCeti.LFunctions.dirichletData χ hχ).polarOrder (1 - s) = 0 := by
    rw [TauCeti.LFunctions.dirichletData_polarOrder_eq_zero χ hχ hne]; rfl
  have hγ : (TauCeti.LFunctions.dirichletData χ hχ).dual.gammaFactor (1 - (1 - s)) ≠ 0 := by
    rw [sub_sub_cancel, TauCeti.LFunctions.dirichletData_dual,
      TauCeti.LFunctions.dirichletData_gammaFactor]
    exact χ⁻¹.gammaFactor_ne_zero_of_re_pos hs
  have hfe :=
    uncompletedLFunction_eq_mul_dual_one_sub
      (TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ)
      (TauCeti.LFunctions.dirichletData_hasMeromorphicContinuation χ hχ) (s := 1 - s) hp hγ
  rw [sub_sub_cancel, TauCeti.LFunctions.dirichletData_dual,
    dirichletData_uncompletedLFunction_eq χ hχ hne,
    dirichletData_uncompletedLFunction_eq χ⁻¹ hχ.inv (inv_ne_one.mpr hne),
    TauCeti.LFunctions.dirichletData_rootNumber, TauCeti.LFunctions.dirichletData_conductor,
    PNat.mk_coe, TauCeti.LFunctions.AnalyticLFunctionData.invGammaFactor_def,
    TauCeti.LFunctions.dirichletData_gammaFactor,
    TauCeti.LFunctions.dirichletData_gammaFactor] at hfe
  have hexp : (1 : ℂ) / 2 - (1 - s) = s - 1 / 2 := by ring
  rw [hexp] at hfe
  rw [hfe]
  have hinv_odd : χ⁻¹.Odd :=
    χ⁻¹.even_or_odd.resolve_left fun h ↦ Odd.not_even χ ho ((even_inv_iff χ).mp h)
  rw [ho.gammaFactor_def, hinv_odd.gammaFactor_def]
  have h2sub : 1 - s + 1 = 2 - s := by ring
  rw [h2sub, Complex.inv_Gammaℝ_two_sub hnot_neg]
  have hGne : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  calc χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) *
        (Complex.Gammaℂ s * Complex.sin (π * s / 2) * (Complex.Gammaℝ (s + 1))⁻¹) *
        Complex.Gammaℝ (s + 1) * χ⁻¹.LFunction s
      = χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s * Complex.sin (π * s / 2) *
        ((Complex.Gammaℝ (s + 1))⁻¹ * Complex.Gammaℝ (s + 1)) * χ⁻¹.LFunction s := by ring
    _ = χ.rootNumber * (q : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s * Complex.sin (π * s / 2) *
        χ⁻¹.LFunction s := by rw [inv_mul_cancel₀ hGne, mul_one]

/-- Exponential growth bound on `Complex.sin (π * s / 2)` matching `Complex.cos (π * s / 2)`. -/
private lemma norm_sin_pi_mul_div_two_le (s : ℂ) :
    ‖Complex.sin (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
  rw [Complex.sin]
  have him1 : (-(π * s / 2) * I).re = π * s.im / 2 := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  have him2 : (π * s / 2 * I).re = -(π * s.im / 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  calc ‖((Complex.exp (-(π * s / 2) * I) - Complex.exp (π * s / 2 * I)) * I) / 2‖
      = ‖Complex.exp (-(π * s / 2) * I) - Complex.exp (π * s / 2 * I)‖ / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-(π * s / 2) * I)‖ + ‖Complex.exp (π * s / 2 * I)‖) / 2 := by
          gcongr; exact norm_sub_le _ _
    _ = (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by
          rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
    _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
          gcongr
          · have : s.im ≤ |s.im| := le_abs_self s.im
            nlinarith [Real.pi_pos]
          · have : -s.im ≤ |s.im| := neg_le_abs s.im
            nlinarith [Real.pi_pos]
    _ = Real.exp (π * |s.im| / 2) := by ring

/-- Exponential growth bound on `Complex.cos (π * s / 2)`. -/
private lemma norm_cos_pi_mul_div_two_le (s : ℂ) :
    ‖Complex.cos (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
  rw [Complex.cos]
  have him1 : (π * s / 2 * I).re = -(π * s.im / 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  have him2 : (-(π * s / 2) * I).re = π * s.im / 2 := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  calc ‖(Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)) / 2‖
      = ‖Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (π * s / 2 * I)‖ + ‖Complex.exp (-(π * s / 2) * I)‖) / 2 := by
          gcongr; exact norm_add_le _ _
    _ = (Real.exp (-(π * s.im / 2)) + Real.exp (π * s.im / 2)) / 2 := by
          rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
    _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
          gcongr
          · have : -s.im ≤ |s.im| := neg_le_abs s.im
            nlinarith [Real.pi_pos]
          · have : s.im ≤ |s.im| := le_abs_self s.im
            nlinarith [Real.pi_pos]
    _ = Real.exp (π * |s.im| / 2) := by ring

/-- Uniform Stirling upper bound for `‖Complex.Gamma s‖` on `1 / 2 ≤ Re s ≤ B`. -/
private lemma exists_stirling_upper_bound_on_strip (B : ℝ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gamma s‖ ≤ c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
  obtain ⟨C, T₀, hst⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le (1 / 2) B
  set T : ℝ := max T₀ 1
  have hT1 : (1 : ℝ) ≤ T := le_max_right _ _
  have hK_comp : IsCompact ((Icc (1 / 2 : ℝ) B) ×ℂ (Icc (-T) T)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_cont : ContinuousOn (fun s : ℂ ↦ ‖Complex.Gamma s‖)
      ((Icc (1 / 2 : ℝ) B) ×ℂ (Icc (-T) T)) := by
    intro s hs
    have hs_re : (1 / 2 : ℝ) ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
    have hdiff : DifferentiableAt ℂ Complex.Gamma s :=
      Complex.differentiableAt_Gamma s fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hdiff.continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  set c₂ : ℝ := max (Real.exp (Real.log (2 * π) / 2 + |C|))
    ((max M 0 + 1) * Real.exp (π * T / 2))
  refine ⟨c₂, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), fun s hs_lo hs_hi ↦ ?_⟩
  by_cases hbig : T ≤ |s.im|
  · have him1 : (1 : ℝ) ≤ |s.im| := hT1.trans hbig
    have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hGpos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hGne
    have hbd := (abs_le.mp (hst s ⟨hs_lo, hs_hi⟩ ((le_max_left T₀ 1).trans hbig))).2
    have hCdiv : C / |s.im| ≤ |C| := by
      calc C / |s.im| ≤ |C| / |s.im| :=
            div_le_div_of_nonneg_right (le_abs_self C) (by linarith)
        _ ≤ |C| / 1 := div_le_div_of_nonneg_left (abs_nonneg C) zero_lt_one him1
        _ = |C| := div_one |C|
    have hlog_im : (s.re - 1 / 2) * Real.log |s.im| ≤ (s.re - 1 / 2) * Real.log (1 + |s.im|) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
    have hlog_le : Real.log ‖Complex.Gamma s‖ ≤
        (Real.log (2 * π) / 2 + |C|) + (s.re - 1 / 2) * Real.log (1 + |s.im|) +
          (-π * |s.im| / 2) := by
      linarith
    calc ‖Complex.Gamma s‖ = Real.exp (Real.log ‖Complex.Gamma s‖) := (Real.exp_log hGpos).symm
      _ ≤ Real.exp ((Real.log (2 * π) / 2 + |C|) + (s.re - 1 / 2) * Real.log (1 + |s.im|) +
            (-π * |s.im| / 2)) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp (Real.log (2 * π) / 2 + |C|) *
            Real.exp ((s.re - 1 / 2) * Real.log (1 + |s.im|)) *
            Real.exp (-π * |s.im| / 2) := by rw [Real.exp_add, Real.exp_add]
      _ = Real.exp (Real.log (2 * π) / 2 + |C|) *
            (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
            rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + |s.im|), mul_comm (Real.log _)]
      _ ≤ c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
            gcongr; exact le_max_left _ _
  · push Not at hbig
    have hsK : s ∈ (Icc (1 / 2 : ℝ) B) ×ℂ (Icc (-T) T) :=
      Complex.mem_reProdIm.mpr ⟨⟨hs_lo, hs_hi⟩, abs_le.mp hbig.le⟩
    have hnorm_le : ‖Complex.Gamma s‖ ≤ max M 0 + 1 := by
      have h1 := hM s hsK
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      linarith [le_max_left M 0]
    have hpow_ge1 : (1 : ℝ) ≤ (1 + |s.im|) ^ (s.re - 1 / 2) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by linarith)
    have hexp_ge : Real.exp (-π * T / 2) ≤ Real.exp (-π * |s.im| / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have hprod_ge : Real.exp (-π * T / 2) ≤
        (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
      calc Real.exp (-π * T / 2) = 1 * Real.exp (-π * T / 2) := (one_mul _).symm
        _ ≤ (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) :=
            mul_le_mul hpow_ge1 hexp_ge (Real.exp_pos _).le (by positivity)
    calc ‖Complex.Gamma s‖ ≤ max M 0 + 1 := hnorm_le
      _ = ((max M 0 + 1) * Real.exp (π * T / 2)) * Real.exp (-π * T / 2) := by
          rw [mul_assoc, ← Real.exp_add, show π * T / 2 + -π * T / 2 = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ c₂ * ((1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) :=
          mul_le_mul (le_max_right _ _) hprod_ge (Real.exp_pos _).le (by positivity)
      _ = c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by ring

/-- Upper bound for the even functional-equation factor `2 * (2π)^{-s} * Γ(s) * cos(π s / 2)`
on `1 / 2 ≤ Re s ≤ B`. -/
private lemma exists_norm_even_chi_factor_le (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gammaℂ s * Complex.cos (π * s / 2)‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨c₂, hc₂, hst⟩ := exists_stirling_upper_bound_on_strip B
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := hst s hs_lo hs_hi
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.cos (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) *
          Real.exp (π * |s.im| / 2) := by
            gcongr
            exact norm_cos_pi_mul_div_two_le s
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (Real.exp (-π * |s.im| / 2) * Real.exp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

/-- Upper bound for the odd functional-equation factor `2 * (2π)^{-s} * Γ(s) * sin(π s / 2)`
on `1 / 2 ≤ Re s ≤ B`. -/
private lemma exists_norm_odd_chi_factor_le (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gammaℂ s * Complex.sin (π * s / 2)‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨c₂, hc₂, hst⟩ := exists_stirling_upper_bound_on_strip B
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := hst s hs_lo hs_hi
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.sin (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) *
          Real.exp (π * |s.im| / 2) := by
            gcongr
            exact norm_sin_pi_mul_div_two_le s
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (Real.exp (-π * |s.im| / 2) * Real.exp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

/-- **Uniform polynomial vertical-strip bound for primitive Dirichlet $L$-functions**:
for every strip `[a, b]`, there exist absolute constants `C > 0`, `A ≥ 1`, `B ≥ 1` (independent
of `q` and `χ`) such that for every primitive nonprincipal character `χ : DirichletCharacter ℂ q`
and every `s : ℂ` with `a ≤ s.re ≤ b`,
`‖χ.LFunction s‖ ≤ C * (q : ℝ) ^ A * (|s.im| + 4) ^ B`. -/
theorem exists_norm_LFunction_le_on_strip (a b : ℝ) :
    ∃ C A B : ℝ, 0 < C ∧ 1 ≤ A ∧ 1 ≤ B ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 →
        ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
          ‖χ.LFunction s‖ ≤ C * (q : ℝ) ^ A * (|s.im| + 4) ^ B := by
  set M_re : ℝ := max (1 / 2) (max b (1 - a))
  have hM_1a : 1 - a ≤ M_re := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C_even, hC_even, hfe_even⟩ := exists_norm_even_chi_factor_le M_re
  obtain ⟨C_odd, hC_odd, hfe_odd⟩ := exists_norm_odd_chi_factor_le M_re
  set C_chi : ℝ := max C_even C_odd
  set K_re : ℝ := max 1 (max (|a|) (|b|)) + 1
  set A₀ : ℝ := max 1 (M_re + 1 / 2)
  set B₀ : ℝ := max 1 (M_re + 1 / 2)
  set C₀ : ℝ := 2 * max 1 C_chi * (K_re + 1)
  refine ⟨C₀, A₀, B₀, by positivity, le_max_left _ _, le_max_left _ _,
    fun {q} _ χ hχ hne s hsa hsb ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hbase : (1 : ℝ) ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
  have hre_abs : |s.re| ≤ K_re - 1 := by
    rw [abs_le]
    have h1 : |a| ≤ max (|a|) (|b|) := le_max_left _ _
    have h2 : |b| ≤ max (|a|) (|b|) := le_max_right _ _
    have h3 : max (|a|) (|b|) ≤ max 1 (max (|a|) (|b|)) := le_max_right _ _
    dsimp only [K_re]
    constructor <;> linarith [neg_abs_le a, le_abs_self b]
  have hK1 : (1 : ℝ) ≤ K_re := by
    dsimp only [K_re]; linarith [le_max_left (1 : ℝ) (max (|a|) (|b|))]
  rcases le_or_gt (1 / 2 : ℝ) s.re with hge | hlt
  · have hbd := χ.norm_LFunction_le_level_mul_norm_div_re hne (by linarith)
    have hs_norm : ‖s‖ ≤ (K_re + 1) * (|s.im| + 4) := by
      have htri := Complex.norm_le_abs_re_add_abs_im s
      nlinarith [abs_nonneg s.im]
    calc ‖χ.LFunction s‖ ≤ (q : ℝ) * ‖s‖ / s.re := hbd
      _ ≤ (q : ℝ) * ((K_re + 1) * (|s.im| + 4)) / (1 / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) hge
      _ = 2 * 1 * (K_re + 1) * (q : ℝ) ^ (1 : ℝ) * (|s.im| + 4) ^ (1 : ℝ) := by
            rw [Real.rpow_one, Real.rpow_one]; ring
      _ ≤ C₀ * (q : ℝ) ^ A₀ * (|s.im| + 4) ^ B₀ := by
            gcongr
            · dsimp only [C₀]; gcongr; exact le_max_left _ _
            · exact le_max_left _ _
            · exact le_max_left _ _
  · set w : ℂ := 1 - s
    have hw_lo : (1 / 2 : ℝ) ≤ w.re := by simp only [w, sub_re, one_re]; linarith
    have hw_hi : w.re ≤ M_re := by simp only [w, sub_re, one_re]; linarith
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hroot : ‖χ.rootNumber‖ = 1 := DirichletCharacter.norm_rootNumber hχ
    have hqpow : ‖(q : ℂ) ^ (w - 1 / 2)‖ ≤ (q : ℝ) ^ (M_re - 1 / 2) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre : (w - 1 / 2).re = w.re - 1 / 2 := by simp
      rw [hre]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hLw_bd : ‖χ⁻¹.LFunction w‖ ≤ 2 * (K_re + 1) * (q : ℝ) * (|s.im| + 4) := by
      have hbd := χ⁻¹.norm_LFunction_le_level_mul_norm_div_re (inv_ne_one.mpr hne) (by linarith)
      have hw_norm : ‖w‖ ≤ (K_re + 1) * (|s.im| + 4) := by
        have htri := Complex.norm_le_abs_re_add_abs_im w
        have hwre : |w.re| ≤ K_re := by
          simp only [w, sub_re, one_re]
          have htri' : |1 - s.re| ≤ 1 + |s.re| := by
            calc |1 - s.re| = |1 + (-s.re)| := by ring_nf
              _ ≤ |1| + |-s.re| := abs_add_le _ _
              _ = 1 + |s.re| := by rw [abs_one, abs_neg]
          linarith
        rw [hw_im] at htri
        nlinarith [abs_nonneg s.im]
      calc ‖χ⁻¹.LFunction w‖ ≤ (q : ℝ) * ‖w‖ / w.re := hbd
        _ ≤ (q : ℝ) * ((K_re + 1) * (|s.im| + 4)) / (1 / 2) :=
              div_le_div₀ (by positivity) (by gcongr) (by norm_num) hw_lo
        _ = 2 * (K_re + 1) * (q : ℝ) * (|s.im| + 4) := by ring
    have hq_prod : (q : ℝ) ^ (M_re - 1 / 2) * (q : ℝ) = (q : ℝ) ^ (M_re + 1 / 2) := by
      rw [show (M_re + 1 / 2 : ℝ) = (M_re - 1 / 2) + 1 by ring,
        Real.rpow_add (by linarith), Real.rpow_one]
    have ht_prod : (|s.im| + 4) ^ (w.re - 1 / 2) * (|s.im| + 4) =
        (|s.im| + 4) ^ (w.re + 1 / 2) := by
      rw [show (w.re + 1 / 2 : ℝ) = (w.re - 1 / 2) + 1 by ring,
        Real.rpow_add (by positivity), Real.rpow_one]
    have h14 : 1 + |w.im| ≤ |s.im| + 4 := by rw [hw_im]; linarith
    have hpow_le : (1 + |w.im|) ^ (w.re - 1 / 2) ≤ (|s.im| + 4) ^ (w.re - 1 / 2) :=
      Real.rpow_le_rpow (by positivity) h14 (by linarith)
    have hprod_bd : ∀ F : ℂ, ‖F‖ ≤ C_chi * (|s.im| + 4) ^ (w.re - 1 / 2) →
        ‖χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * F * χ⁻¹.LFunction w‖ ≤
          C₀ * (q : ℝ) ^ A₀ * (|s.im| + 4) ^ B₀ := by
      intro F hF
      rw [norm_mul, norm_mul, norm_mul, hroot, one_mul]
      calc ‖(q : ℂ) ^ (w - 1 / 2)‖ * ‖F‖ * ‖χ⁻¹.LFunction w‖
          ≤ (q : ℝ) ^ (M_re - 1 / 2) * (C_chi * (|s.im| + 4) ^ (w.re - 1 / 2)) *
              (2 * (K_re + 1) * (q : ℝ) * (|s.im| + 4)) := by gcongr
        _ = (2 * C_chi * (K_re + 1)) * ((q : ℝ) ^ (M_re - 1 / 2) * (q : ℝ)) *
              ((|s.im| + 4) ^ (w.re - 1 / 2) * (|s.im| + 4)) := by ring
        _ = (2 * C_chi * (K_re + 1)) * (q : ℝ) ^ (M_re + 1 / 2) *
              (|s.im| + 4) ^ (w.re + 1 / 2) := by rw [hq_prod, ht_prod]
        _ ≤ C₀ * (q : ℝ) ^ A₀ * (|s.im| + 4) ^ B₀ := by
              gcongr
              · dsimp only [C₀]; gcongr; exact le_max_right _ _
              · exact le_max_right _ _
              · exact (by linarith : w.re + 1 / 2 ≤ M_re + 1 / 2).trans (le_max_right _ _)
    rcases χ.even_or_odd with he | ho
    · have hfe := LFunction_one_sub_eq_of_even hχ hne he (s := w) (by linarith)
      rw [show 1 - w = s by simp [w]] at hfe
      rw [hfe, show χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * Complex.Gammaℂ w *
          Complex.cos (π * w / 2) * χ⁻¹.LFunction w =
          χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * (Complex.Gammaℂ w * Complex.cos (π * w / 2)) *
          χ⁻¹.LFunction w by ring]
      refine hprod_bd _ ?_
      calc ‖Complex.Gammaℂ w * Complex.cos (π * w / 2)‖
          ≤ C_even * (1 + |w.im|) ^ (w.re - 1 / 2) := hfe_even w hw_lo hw_hi
        _ ≤ C_chi * (|s.im| + 4) ^ (w.re - 1 / 2) := by gcongr; exact le_max_left _ _
    · have hfe := LFunction_one_sub_eq_of_odd hχ hne ho (s := w) (by linarith)
      rw [show 1 - w = s by simp [w]] at hfe
      rw [hfe, show χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * Complex.Gammaℂ w *
          Complex.sin (π * w / 2) * χ⁻¹.LFunction w =
          χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * (Complex.Gammaℂ w * Complex.sin (π * w / 2)) *
          χ⁻¹.LFunction w by ring]
      refine hprod_bd _ ?_
      calc ‖Complex.Gammaℂ w * Complex.sin (π * w / 2)‖
          ≤ C_odd * (1 + |w.im|) ^ (w.re - 1 / 2) := hfe_odd w hw_lo hw_hi
        _ ≤ C_chi * (|s.im| + 4) ^ (w.re - 1 / 2) := by gcongr; exact le_max_right _ _

/-! ### Section 3: Zero multiplicity, critical-strip location, and symmetry -/

/-- Analytic multiplicity of `ρ` as a zero of `χ.LFunction`. -/
@[expose] noncomputable def dirichletZeroOrder {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt χ.LFunction ρ

/-- `χ.LFunction` is analytic at every complex point when `χ ≠ 1`. -/
theorem analyticAt_LFunction_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (s : ℂ) : AnalyticAt ℂ χ.LFunction s :=
  (differentiable_LFunction hne).analyticAt s

/-- For `χ ≠ 1`, `χ.LFunction` is not identically zero near any point (finite analytic order
everywhere). -/
theorem analyticOrderAt_LFunction_ne_top {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (s : ℂ) : analyticOrderAt χ.LFunction s ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ z in 𝓝 s, χ.LFunction z = 0 := analyticOrderAt_eq_top.mp htop
  have han : AnalyticOnNhd ℂ χ.LFunction univ := fun z _ ↦ analyticAt_LFunction_of_ne_one hne z
  have h1 : χ.LFunction 1 = 0 :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ s) hev
      (mem_univ (1 : ℂ))
  exact LFunction_apply_one_ne_zero hne h1

/-- For `χ ≠ 1`, `dirichletZeroOrder χ ρ = 0` iff `χ.LFunction ρ ≠ 0`. -/
theorem dirichletZeroOrder_eq_zero_iff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {ρ : ℂ} :
    dirichletZeroOrder χ ρ = 0 ↔ χ.LFunction ρ ≠ 0 := by
  rw [dirichletZeroOrder, analyticOrderNatAt]
  have hne_top := analyticOrderAt_LFunction_ne_top hne ρ
  have hiff := (analyticAt_LFunction_of_ne_one hne ρ).analyticOrderAt_eq_zero
  constructor
  · intro h0
    have hord : analyticOrderAt χ.LFunction ρ = 0 := by
      have hcast := ENat.natCast_toNat hne_top
      rw [h0, Nat.cast_zero] at hcast
      exact hcast.symm
    exact hiff.mp hord
  · intro hnz
    have hord : analyticOrderAt χ.LFunction ρ = 0 := hiff.mpr hnz
    rw [hord]
    rfl

/-- At any zero `ρ` of `χ.LFunction` (`χ ≠ 1`), `dirichletZeroOrder χ ρ` is positive. -/
theorem dirichletZeroOrder_pos_of_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) :
    0 < dirichletZeroOrder χ ρ :=
  Nat.pos_of_ne_zero fun h0 ↦ (dirichletZeroOrder_eq_zero_iff hne).mp h0 hρ

/-- The meromorphic order of `χ.LFunction` at `ρ` equals `dirichletZeroOrder χ ρ`. -/
theorem meromorphicOrderAt_LFunction_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (ρ : ℂ) :
    meromorphicOrderAt χ.LFunction ρ = ((dirichletZeroOrder χ ρ : ℤ) : WithTop ℤ) := by
  rw [(analyticAt_LFunction_of_ne_one hne ρ).meromorphicOrderAt_eq, dirichletZeroOrder,
    analyticOrderNatAt]
  have hcast := ENat.natCast_toNat (analyticOrderAt_LFunction_ne_top hne ρ)
  rw [← hcast]
  simp

/-- For a primitive nonprincipal character `χ`, every zero `ρ` of `χ.LFunction` with `-2 < ρ.re`,
`ρ ≠ 0`, and `ρ ≠ -1` lies strictly in the open critical strip `0 < ρ.re ∧ ρ.re < 1`. -/
theorem re_mem_Ioo_of_LFunction_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0)
    (hlo : (-2 : ℝ) < ρ.re) (h0 : ρ ≠ 0) (hm1 : ρ ≠ -1) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hlt1 : ρ.re < 1 := by
    by_contra h
    push Not at h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h hρ
  have hgt0 : 0 < ρ.re := by
    by_contra h
    push Not at h
    have hlat := (dirichlet_LFunction_eq_zero_iff_exists_of_re_nonpos hχ hne h).mp hρ
    rcases hlat with ⟨_, n, hn⟩ | ⟨_, n, hn⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact h0 (by simpa using hn)
      · have hre := congrArg Complex.re hn
        simp only [neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
          sub_zero] at hre
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        linarith
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact hm1 (by linear_combination hn)
      · have hre := congrArg Complex.re hn
        simp only [add_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
          mul_zero, sub_zero] at hre
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        linarith
  exact ⟨hgt0, hlt1⟩

/-- Every zero of `χ.LFunction` (for `χ` primitive and `χ ≠ 1`) has either `0 < ρ.re < 1` or
`ρ.im = 0 ∧ ρ.re ≤ 0` (the trivial zeros on the nonpositive real axis). -/
theorem re_mem_Ioo_or_im_eq_zero_of_LFunction_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) :
    (0 < ρ.re ∧ ρ.re < 1) ∨ (ρ.im = 0 ∧ ρ.re ≤ 0) := by
  by_cases hpos : 0 < ρ.re
  · left
    refine ⟨hpos, ?_⟩
    by_contra h
    push Not at h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h hρ
  · push Not at hpos
    right
    refine ⟨?_, hpos⟩
    rcases (dirichlet_LFunction_eq_zero_iff_exists_of_re_nonpos hχ hne hpos).mp hρ with
      ⟨_, n, hn⟩ | ⟨_, n, hn⟩
    · have him := congrArg Complex.im hn
      simpa using him
    · have him := congrArg Complex.im hn
      simpa using him

/-- For a primitive nonprincipal character `χ` and any point `ρ` in the open critical strip
`0 < ρ.re < 1`, the reflected point `1 - conj ρ` has the same zero multiplicity
`dirichletZeroOrder χ (1 - conj ρ) = dirichletZeroOrder χ ρ`. -/
theorem dirichletZeroOrder_one_sub_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {ρ : ℂ} (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    dirichletZeroOrder χ (1 - conj ρ) = dirichletZeroOrder χ ρ := by
  have h1re : 0 < (1 - conj ρ).re := by simp; linarith
  rw [dirichletZeroOrder, dirichletZeroOrder, analyticOrderNatAt, analyticOrderNatAt,
    ← TauCeti.LFunctions.analyticOrderAt_dirichletData_entireCompletion_eq_LFunction χ hχ hne h1re,
    ← TauCeti.LFunctions.analyticOrderAt_dirichletData_entireCompletion_eq_LFunction χ hχ hne hlo,
    TauCeti.LFunctions.analyticOrderAt_dirichletData_entireCompletion_one_sub_conj χ hχ]

/-- For a primitive nonprincipal character `χ`, if `ρ` is a nontrivial zero (`0 < ρ.re < 1`),
then `1 - conj ρ` is also a nontrivial zero with `0 < (1 - conj ρ).re < 1`. -/
theorem LFunction_one_sub_conj_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0)
    (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    χ.LFunction (1 - conj ρ) = 0 := by
  have hord := dirichletZeroOrder_one_sub_conj hχ hne hlo hhi
  by_contra hne0
  have h0 := (dirichletZeroOrder_eq_zero_iff hne).mpr hne0
  rw [hord] at h0
  exact (dirichletZeroOrder_eq_zero_iff hne).mp h0 hρ

/-- At the simple trivial zero `s = -1` of an odd primitive nonprincipal character,
`dirichletZeroOrder χ (-1) = 1`. -/
theorem dirichletZeroOrder_neg_one_of_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) :
    dirichletZeroOrder χ (-1) = 1 := by
  have hord := dirichlet_analyticOrderAt_LFunction_of_odd_of_re_nonpos hχ hne ho (s := -1) (by simp)
  have hsub : Subsingleton {n : ℕ // (-1 : ℂ) + 1 = -(2 * (n : ℂ))} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      have hre := congrArg Complex.re (ha.symm.trans hb)
      simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
        sub_zero] at hre
      exact_mod_cast (by linarith : (a : ℝ) = b)⟩
  have hne_sub : Nonempty {n : ℕ // (-1 : ℂ) + 1 = -(2 * (n : ℂ))} := ⟨⟨0, by simp⟩⟩
  rw [@Nat.card_unique _ hne_sub hsub, Nat.cast_one] at hord
  rw [dirichletZeroOrder, analyticOrderNatAt, hord, ENat.toNat_one]

/-- At the simple trivial zero `s = 0` of an even primitive nonprincipal character,
`dirichletZeroOrder χ 0 = 1`. -/
theorem dirichletZeroOrder_zero_of_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    dirichletZeroOrder χ 0 = 1 := by
  rw [dirichletZeroOrder, analyticOrderNatAt,
    dirichlet_analyticOrderAt_LFunction_zero_of_even hχ hne he, ENat.toNat_one]

/-! ### Section 4: Finite zero finsets, zero counting, and Jensen bounds -/

/-- The zero set of `χ.LFunction` (`χ ≠ 1`) has finite intersection with every compact set. -/
theorem finite_inter_LFunction_zeros {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {ρ : ℂ | χ.LFunction ρ = 0}).Finite := by
  have han : AnalyticOnNhd ℂ χ.LFunction univ := fun z _ ↦ analyticAt_LFunction_of_ne_one hne z
  have hdiv : (K ∩ Function.support (MeromorphicOn.divisor χ.LFunction univ)).Finite :=
    MeromorphicOn.divisor_finite_inter_support hK.isBounded (subset_univ _)
  refine hdiv.subset fun z hz ↦ ⟨hz.1, ?_⟩
  rw [Function.mem_support, han.meromorphicOn.divisor_apply (mem_univ z),
    meromorphicOrderAt_LFunction_eq hne z]
  have hpos := dirichletZeroOrder_pos_of_eq_zero hne hz.2
  simp [Nat.ne_of_gt hpos]

/-- Finite set of zeros of `χ.LFunction` in `closedBall c r` (empty when `χ = 1`). -/
@[expose] noncomputable def dirichletZerosInClosedBall {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (c : ℂ) (r : ℝ) : Finset ℂ :=
  let _ : Decidable (χ ≠ 1) := Classical.propDecidable _
  if hne : χ ≠ 1 then
    (finite_inter_LFunction_zeros hne (isCompact_closedBall c r)).toFinset
  else ∅

/-- Membership characterization of `dirichletZerosInClosedBall` for `χ ≠ 1`. -/
theorem mem_dirichletZerosInClosedBall {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {c : ℂ} {r : ℝ} {ρ : ℂ} :
    ρ ∈ dirichletZerosInClosedBall χ c r ↔ ρ ∈ closedBall c r ∧ χ.LFunction ρ = 0 := by
  simp [dirichletZerosInClosedBall, hne]

/-- Finite set of nontrivial zeros of `χ.LFunction` in the horizontal band
`(0, 1) × [T₁, T₂]` (empty when `χ = 1`). -/
@[expose] noncomputable def dirichletZeroFinset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T₁ T₂ : ℝ) : Finset ℂ :=
  let _ : Decidable (χ ≠ 1) := Classical.propDecidable _
  if hne : χ ≠ 1 then
    ((finite_inter_LFunction_zeros hne
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
        (isCompact_Icc (a := T₁) (b := T₂)))).subset
      (t := {ρ : ℂ | χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ ≤ ρ.im ∧ ρ.im ≤ T₂})
      fun ρ hρ ↦ ⟨by rw [Complex.mem_reProdIm]; exact ⟨⟨hρ.2.1.le, hρ.2.2.1.le⟩, hρ.2.2.2⟩,
        hρ.1⟩).toFinset
  else ∅

/-- Membership characterization of `dirichletZeroFinset` for `χ ≠ 1`. -/
theorem mem_dirichletZeroFinset {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {T₁ T₂ : ℝ} {ρ : ℂ} :
    ρ ∈ dirichletZeroFinset χ T₁ T₂ ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ ≤ ρ.im ∧ ρ.im ≤ T₂ := by
  simp [dirichletZeroFinset, hne]

/-- Multiplicity-weighted count of nontrivial zeros of `χ.LFunction` with `T₁ ≤ Im ρ ≤ T₂`. -/
@[expose] noncomputable def dirichletZeroCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T₁ T₂ : ℝ) : ℕ :=
  ∑ ρ ∈ dirichletZeroFinset χ T₁ T₂, dirichletZeroOrder χ ρ

/-- `dirichletZeroCount χ` is monotone with respect to enlarging `[T₁, T₂]`. -/
theorem dirichletZeroCount_mono {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {T₁ T₂ S₁ S₂ : ℝ} (h₁ : S₁ ≤ T₁) (h₂ : T₂ ≤ S₂) :
    dirichletZeroCount χ T₁ T₂ ≤ dirichletZeroCount χ S₁ S₂ := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hL, h0, h1, him1, him2⟩ := (mem_dirichletZeroFinset hne).mp hρ
  refine mem_dirichletZeroFinset hne |>.mpr
    ⟨hL, h0, h1, h₁.trans him1, him2.trans h₂⟩

/-- Real-cast multiplicity sum formula for `dirichletZeroCount`. -/
theorem dirichletZeroCount_cast_eq_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T₁ T₂ : ℝ) :
    (dirichletZeroCount χ T₁ T₂ : ℝ) =
      ∑ ρ ∈ dirichletZeroFinset χ T₁ T₂, (dirichletZeroOrder χ ρ : ℝ) := by
  rw [dirichletZeroCount, Nat.cast_sum]

/-- The number of distinct nontrivial zeros in `[T₁, T₂]` is at most `dirichletZeroCount`. -/
theorem card_dirichletZeroFinset_le_dirichletZeroCount {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (T₁ T₂ : ℝ) :
    (dirichletZeroFinset χ T₁ T₂).card ≤ dirichletZeroCount χ T₁ T₂ := by
  rw [dirichletZeroCount, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun ρ hρ ↦
    dirichletZeroOrder_pos_of_eq_zero hne ((mem_dirichletZeroFinset hne).mp hρ).1

/-- The multiplicity sum over the union of two horizontal bands is at most the sum of their
`dirichletZeroCount`s. -/
theorem sum_union_dirichletZeroOrder_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T₁ T₂ S₁ S₂ : ℝ) :
    ∑ ρ ∈ dirichletZeroFinset χ T₁ T₂ ∪ dirichletZeroFinset χ S₁ S₂,
        dirichletZeroOrder χ ρ ≤
      dirichletZeroCount χ T₁ T₂ + dirichletZeroCount χ S₁ S₂ := by
  have := Finset.sum_union_inter (s₁ := dirichletZeroFinset χ T₁ T₂)
    (s₂ := dirichletZeroFinset χ S₁ S₂) (f := dirichletZeroOrder χ)
  rw [dirichletZeroCount, dirichletZeroCount]
  omega

/-- The multiplicity sum over `dirichletZerosInClosedBall χ c r` equals the finsum of the
analytic divisor of `χ.LFunction` on `closedBall c r`. -/
private lemma sum_dirichletZeroOrder_closedBall_eq_finsum_divisor {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (c : ℂ) (r : ℝ) :
    ((∑ ρ ∈ dirichletZerosInClosedBall χ c r, dirichletZeroOrder χ ρ : ℕ) : ℝ) =
      ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall c r) u : ℤ) : ℝ) := by
  have han : AnalyticOnNhd ℂ χ.LFunction (closedBall c r) :=
    fun z _ ↦ analyticAt_LFunction_of_ne_one hne z
  have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor χ.LFunction (closedBall c r) u =
      if u ∈ dirichletZerosInClosedBall χ c r then (dirichletZeroOrder χ u : ℤ) else 0 := by
    intro u
    by_cases hu : u ∈ closedBall c r
    · rw [han.meromorphicOn.divisor_apply hu, meromorphicOrderAt_LFunction_eq hne u]
      have huntop : (((dirichletZeroOrder χ u : ℤ) : WithTop ℤ).untop₀) =
          (dirichletZeroOrder χ u : ℤ) := rfl
      rw [huntop]
      by_cases hz : χ.LFunction u = 0
      · have hmem : u ∈ dirichletZerosInClosedBall χ c r :=
          (mem_dirichletZerosInClosedBall hne).mpr ⟨hu, hz⟩
        simp only [hmem, ↓reduceIte]
      · have hmem : u ∉ dirichletZerosInClosedBall χ c r :=
          fun h ↦ hz ((mem_dirichletZerosInClosedBall hne).mp h).2
        simp only [hmem, ↓reduceIte]
        have h0 : dirichletZeroOrder χ u = 0 := (dirichletZeroOrder_eq_zero_iff hne).mpr hz
        simp [h0]
    · have hmem : u ∉ dirichletZerosInClosedBall χ c r :=
        fun h ↦ hu ((mem_dirichletZerosInClosedBall hne).mp h).1
      simp only [hmem, ↓reduceIte]
      exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  have hfinsum : ∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall c r) u =
      ∑ ρ ∈ dirichletZerosInClosedBall χ c r, (dirichletZeroOrder χ ρ : ℤ) := by
    simp_rw [hdiv_eq]
    rw [finsum_eq_sum_of_support_subset _ (s := dirichletZerosInClosedBall χ c r) (fun u hu ↦ by
      rw [Function.mem_support] at hu
      by_contra h
      exact hu (by simp [Finset.mem_coe.not.mp h]))]
    refine Finset.sum_congr rfl fun u hu ↦ by simp only [hu, ↓reduceIte]
  rw [hfinsum]
  push_cast
  rfl

/-- Logarithmic comparison for strip bounds: for `3 ≤ q`, `t : ℝ`, `C₁ ≥ 1`, `A₁ ≥ 1`, `B₁ ≥ 1`,
`Real.log (2 * C₁ * q ^ A₁ * (|t| + 10) ^ B₁) ≤ K * Real.log (q * (|t| + 4))`. -/
theorem exists_log_strip_bound_le (C₁ A₁ B₁ : ℝ) (hC₁ : 1 ≤ C₁) (hA₁ : 1 ≤ A₁) (hB₁ : 1 ≤ B₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ}, 3 ≤ q → ∀ t : ℝ,
      Real.log (2 * C₁ * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁) ≤
        K * Real.log ((q : ℝ) * (|t| + 4)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := (Real.log (2 * C₁) + B₁ * Real.log 3) / Real.log 2 + max A₁ B₁ + 1
  have hlogC : 0 ≤ Real.log (2 * C₁) := Real.log_nonneg (by linarith)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨K, by positivity, fun {q} hq t ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have htpos : (0 : ℝ) < |t| + 4 := by linarith [abs_nonneg t]
  have h10 : |t| + 10 ≤ 3 * (|t| + 4) := by linarith [abs_nonneg t]
  have hlog_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (|t| + 4)) :=
    Real.log_le_log zero_lt_two (by nlinarith [abs_nonneg t])
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (|t| + 4)) := by linarith
  have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hlog_t_nn : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by linarith [abs_nonneg t])
  have h1 : Real.log (2 * C₁ * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁) ≤
      Real.log (2 * C₁ * (q : ℝ) ^ A₁ * (3 * (|t| + 4)) ^ B₁) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have h2 : Real.log (2 * C₁ * (q : ℝ) ^ A₁ * (3 * (|t| + 4)) ^ B₁) =
      Real.log (2 * C₁) + A₁ * Real.log (q : ℝ) +
        B₁ * (Real.log 3 + Real.log (|t| + 4)) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hqpos, Real.log_rpow (by positivity),
      Real.log_mul (by norm_num) htpos.ne']
  have hAB : A₁ * Real.log (q : ℝ) + B₁ * Real.log (|t| + 4) ≤
      max A₁ B₁ * Real.log ((q : ℝ) * (|t| + 4)) := by
    rw [Real.log_mul hqpos.ne' htpos.ne', mul_add]
    have hA : A₁ * Real.log (q : ℝ) ≤ max A₁ B₁ * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_q_nn
    have hB : B₁ * Real.log (|t| + 4) ≤ max A₁ B₁ * Real.log (|t| + 4) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_t_nn
    linarith
  have hconst : Real.log (2 * C₁) + B₁ * Real.log 3 ≤
      (Real.log (2 * C₁) + B₁ * Real.log 3) / Real.log 2 * Real.log ((q : ℝ) * (|t| + 4)) := by
    have hrat : (1 : ℝ) ≤ Real.log ((q : ℝ) * (|t| + 4)) / Real.log 2 :=
      (one_le_div hlog2).mpr hlog_ge
    have hmul := mul_le_mul_of_nonneg_left hrat
      (by positivity : 0 ≤ Real.log (2 * C₁) + B₁ * Real.log 3)
    have heq : (Real.log (2 * C₁) + B₁ * Real.log 3) / Real.log 2 *
        Real.log ((q : ℝ) * (|t| + 4)) =
        (Real.log (2 * C₁) + B₁ * Real.log 3) * (Real.log ((q : ℝ) * (|t| + 4)) / Real.log 2) := by
      ring
    linarith
  calc Real.log (2 * C₁ * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁)
      ≤ Real.log (2 * C₁) + A₁ * Real.log (q : ℝ) +
          B₁ * (Real.log 3 + Real.log (|t| + 4)) := h1.trans_eq h2
    _ = (Real.log (2 * C₁) + B₁ * Real.log 3) +
          (A₁ * Real.log (q : ℝ) + B₁ * Real.log (|t| + 4)) := by ring
    _ ≤ (Real.log (2 * C₁) + B₁ * Real.log 3) / Real.log 2 * Real.log ((q : ℝ) * (|t| + 4)) +
          max A₁ B₁ * Real.log ((q : ℝ) * (|t| + 4)) + Real.log ((q : ℝ) * (|t| + 4)) := by
          linarith
    _ = K * Real.log ((q : ℝ) * (|t| + 4)) := by dsimp only [K]; ring

/-- **Jensen zero-count bound in `closedBall (3 + t * I) 5`**: the total multiplicity of zeros of
`χ.LFunction` in `closedBall (3 + t * I) 5` is bounded by `C * log (q * (|t| + 4))`, uniformly in
the conductor `q`, primitive nonprincipal character `χ`, and height `t`. -/
theorem exists_sum_dirichletZeroOrder_closedBall_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
        ((∑ ρ ∈ dirichletZerosInClosedBall χ ((3 : ℂ) + (t : ℂ) * I) 5,
            dirichletZeroOrder χ ρ : ℕ) : ℝ) ≤
          C * Real.log ((q : ℝ) * (|t| + 4)) := by
  obtain ⟨C₁, A₁, B₁, hC₁, hA₁, hB₁, hstrip⟩ := exists_norm_LFunction_le_on_strip (-3) 9
  set C₁' : ℝ := max 1 C₁
  obtain ⟨K, hK, hlogK⟩ := exists_log_strip_bound_le C₁' A₁ B₁ (le_max_left _ _) hA₁ hB₁
  have hlog65 : 0 < Real.log ((6 : ℝ) / 5) := Real.log_pos (by norm_num)
  refine ⟨K / Real.log ((6 : ℝ) / 5), by positivity, fun {q} _ χ hχ hne t ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  set c : ℂ := (3 : ℂ) + (t : ℂ) * I
  have han : AnalyticOnNhd ℂ χ.LFunction (closedBall c |(6 : ℝ)|) :=
    fun z _ ↦ analyticAt_LFunction_of_ne_one hne z
  set M : ℝ := C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ C₁' := le_max_left _ _
    have h2 : 1 ≤ (q : ℝ) ^ A₁ := Real.one_le_rpow hq1 (by linarith)
    have h3 : 1 ≤ (|t| + 10) ^ B₁ := Real.one_le_rpow (by linarith [abs_nonneg t]) (by linarith)
    have h12 : 1 ≤ C₁' * (q : ℝ) ^ A₁ := one_le_mul_of_one_le_of_one_le h1 h2
    exact one_le_mul_of_one_le_of_one_le h12 h3
  have hMbd : ∀ z ∈ sphere c |(6 : ℝ)|, ‖χ.LFunction z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hz
    have hdist : ‖z - c‖ = 6 := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hre_diff : |z.re - 3| ≤ 6 := by
      have h := Complex.abs_re_le_norm (z - c)
      simpa only [c, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, hdist] using h
    have him_diff : |z.im - t| ≤ 6 := by
      have h := Complex.abs_im_le_norm (z - c)
      simpa only [c, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero, hdist] using h
    have hzim : |z.im| ≤ |t| + 6 := by linarith [abs_sub_abs_le_abs_sub z.im t]
    have h1 := hstrip χ hχ hne z (by linarith [(abs_le.mp hre_diff).1])
      (by linarith [(abs_le.mp hre_diff).2])
    have hrp : (|z.im| + 4) ^ B₁ ≤ (|t| + 10) ^ B₁ :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hC₁ : C₁ ≤ C₁' := le_max_right _ _
    have hqA_nn : 0 ≤ (q : ℝ) ^ A₁ := by positivity
    calc ‖χ.LFunction z‖ ≤ C₁ * (q : ℝ) ^ A₁ * (|z.im| + 4) ^ B₁ := h1
      _ ≤ C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC₁ hqA_nn) hrp (by positivity) (by positivity)
  have hc_ge : (1 / 2 : ℝ) ≤ ‖χ.LFunction c‖ :=
    half_le_norm_LFunction_of_three_le_re χ (by simp [c])
  have hc_ne : χ.LFunction c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
  have hjen := han.sum_divisor_le (r := 5) (R := 6) (M := M)
    (by norm_num) (by norm_num) hM1 hc_ne hMbd
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 5),
    ← sum_dirichletZeroOrder_closedBall_eq_finsum_divisor hne c 5] at hjen
  have hMdiv : M / ‖χ.LFunction c‖ ≤ 2 * C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁ := by
    calc M / ‖χ.LFunction c‖ ≤ M / (1 / 2) := by gcongr
      _ = 2 * C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁ := by dsimp only [M]; ring
  have hlog_le : Real.log (M / ‖χ.LFunction c‖) ≤ K * Real.log ((q : ℝ) * (|t| + 4)) :=
    (Real.log_le_log (div_pos (by linarith) (by linarith)) hMdiv).trans (hlogK hq3 t)
  calc ((∑ ρ ∈ dirichletZerosInClosedBall χ c 5, dirichletZeroOrder χ ρ : ℕ) : ℝ)
      ≤ Real.log (M / ‖χ.LFunction c‖) / Real.log ((6 : ℝ) / 5) := hjen
    _ ≤ (K * Real.log ((q : ℝ) * (|t| + 4))) / Real.log ((6 : ℝ) / 5) := by gcongr
    _ = K / Real.log ((6 : ℝ) / 5) * Real.log ((q : ℝ) * (|t| + 4)) := by ring

/-- **Unit-band zero count**: the total multiplicity of nontrivial zeros of `χ.LFunction` with
`T - 1 ≤ Im ρ ≤ T + 1` is bounded by `C * log (q * (|T| + 4))`, uniformly in `q`, primitive
`χ ≠ 1`, and `T : ℝ`. -/
theorem exists_dirichletZeroCount_unit_band_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ,
        (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) ≤
          C * Real.log ((q : ℝ) * (|T| + 4)) := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_sum_dirichletZeroOrder_closedBall_le
  refine ⟨C₀, hC₀, fun {q} _ χ hχ hne T ↦ ?_⟩
  have hsub : dirichletZeroFinset χ (T - 1) (T + 1) ⊆
      dirichletZerosInClosedBall χ ((3 : ℂ) + (T : ℂ) * I) 5 := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
    refine (mem_dirichletZerosInClosedBall hne).mpr ⟨?_, hL⟩
    rw [mem_closedBall, dist_eq_norm]
    have hre : |(ρ - ((3 : ℂ) + (T : ℂ) * I)).re| ≤ 3 := by
      simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      rw [abs_le]; constructor <;> linarith
    have him : |(ρ - ((3 : ℂ) + (T : ℂ) * I)).im| ≤ 1 := by
      simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero]
      rw [abs_le]; constructor <;> linarith
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hsum : dirichletZeroCount χ (T - 1) (T + 1) ≤
      ∑ ρ ∈ dirichletZerosInClosedBall χ ((3 : ℂ) + (T : ℂ) * I) 5, dirichletZeroOrder χ ρ :=
    Finset.sum_le_sum_of_subset hsub
  exact (Nat.cast_le.mpr hsum).trans (hball χ hχ hne T)

end Papers.arxiv_2304_13605
