module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Eliyahu, "On non-parallel cylinder
   packings", arXiv:2310.06943, https://arxiv.org/abs/2310.06943. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06943.Defs
public import Papers.arxiv_2310_06943.DualDensity
public import Papers.arxiv_2310_06943.Section2Geometry

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Section 2 Main Lower-Density Theorem and 3D Upper-Density Refutation (`arXiv:2310.06943`)

This module proves the main lower-density result of Section 2 (Theorem 2.2) and refutes the
literal 3D upper-density claim of Theorem 2.4 for the Section 2 non-parallel cylinder packing,
using only standard Lean axioms:

1. `sec2Packing_lowerDensity3_ge`: the Section 2 non-parallel cylinder packing satisfies
   `π / (6 * (1 + ε)) ≤ lowerDensity3 (sec2Packing ε hε)`.
2. `first_result_strict` and `first_result`: for every `ε > 0`, there exists a non-parallel
   cylinder packing with lower asymptotic density exceeding `π / 6 - ε`.
3. `calc_upper_density_refuted`: the 3D upper asymptotic density of `sec2Packing ε hε` is
   strictly less than `3 * π / (16 * (1 + ε))`, showing that the 3D spherical slice average
   strictly dampens the log-periodic peaks of the 2D dual circle packing.

## Main declarations

* `Papers.arxiv_2310_06943.sec2Packing_lowerDensity3_ge`
* `Papers.arxiv_2310_06943.first_result_strict`
* `Papers.arxiv_2310_06943.first_result`
* `Papers.arxiv_2310_06943.calc_upper_density_refuted`
-/

public section

namespace Papers.arxiv_2310_06943

open MeasureTheory Metric Filter Real

/-! ### Lower-Density Bounds and Existence Theorem -/

/-- The Section 2 non-parallel cylinder packing has 3D lower asymptotic density at least
`π / (6 * (1 + ε))`. -/
theorem sec2Packing_lowerDensity3_ge (ε : ℝ) (hε : 0 < ε) :
    Real.pi / (6 * (1 + ε)) ≤ lowerDensity3 (sec2Packing ε hε) := by
  have h := (dual_density_bounds (sec2Packing ε hε) (sec2Centers ε hε)
    (sec2Packing_axisPerpOA ε hε)).1
  rwa [← sec2DualPacking_eq ε hε, sec2DualPacking_lowerDensity2 ε hε] at h

/-- For every `ε > 0`, there exists a non-parallel cylinder packing in `ℝ³` whose lower
asymptotic density is strictly greater than `π / 6 - ε`. -/
theorem first_result_strict {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CylinderPacking, P.IsNonParallel ∧ Real.pi / 6 - ε < lowerDensity3 P := by
  refine ⟨sec2Packing ε hε, sec2Packing_isNonParallel ε hε, ?_⟩
  have hlt : Real.pi / 6 - ε < Real.pi / (6 * (1 + ε)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  exact lt_of_lt_of_le hlt (sec2Packing_lowerDensity3_ge ε hε)

/-- For every `ε > 0`, there exists a non-parallel cylinder packing in `ℝ³` whose lower
asymptotic density is at least `π / 6 - ε`. -/
theorem first_result {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CylinderPacking, P.IsNonParallel ∧ Real.pi / 6 - ε ≤ lowerDensity3 P := by
  obtain ⟨P, hnp, hlt⟩ := first_result_strict hε
  exact ⟨P, hnp, hlt.le⟩

/-! ### Refutation of the Literal 3D Upper-Density Formula -/

private lemma sec2LimitProfile_le_upper {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    sec2LimitProfile ε s ≤ 3 * Real.pi / (16 * (1 + ε)) := by
  rw [sec2LimitProfile_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg (3 * s - 4), show 0 ≤ Real.pi * (1 + ε) by positivity]

private lemma sec2LimitProfile_drop {ε s : ℝ} (hε : 0 < ε)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hsep : s ≤ 6 / 5 ∨ 29 / 20 ≤ s) :
    sec2LimitProfile ε s ≤
      3 * Real.pi / (16 * (1 + ε)) - 2 * (Real.pi / (4000 * (1 + ε))) := by
  have hrewrite :
      3 * Real.pi / (16 * (1 + ε)) - 2 * (Real.pi / (4000 * (1 + ε))) =
        187 * Real.pi / (1000 * (1 + ε)) := by
    field_simp [show (1 + ε) ≠ 0 by linarith]
    ring
  rw [hrewrite, sec2LimitProfile_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (49 / 400 : ℝ) ≤ (3 * s - 4) ^ 2 := by
    rcases hsep with hlo | hhi
    · nlinarith only [hlo]
    · nlinarith only [hhi]
  have hpoly : (0 : ℝ) ≤ 1122 * s ^ 2 - 3000 * s + 2000 := by
    have h4 : s ^ 2 ≤ 4 := by nlinarith only [hs1, hs2]
    nlinarith only [hsq, h4]
  nlinarith only [hpoly, show 0 ≤ Real.pi * (1 + ε) by positivity]

private lemma log_floor_eq_of_bounds {s : ℝ} {j : ℕ}
    (hlo : (2 : ℝ) ^ j ≤ s) (hhi : s < (2 : ℝ) ^ (j + 1)) :
    Nat.log 2 (Nat.floor s) = j := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hlo
  have hge : 2 ^ j ≤ Nat.floor s := (Nat.le_floor_iff hs0).mpr (by exact_mod_cast hlo)
  have hlt : Nat.floor s < 2 ^ (j + 1) := (Nat.floor_lt hs0).mpr (by exact_mod_cast hhi)
  have hne : Nat.floor s ≠ 0 := by have := Nat.one_le_two_pow (n := j); omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) hne).mpr hlt))
    ((Nat.le_log_iff_pow_le (by norm_num) hne).mpr hge)

private lemma sec2_drop_subinterval (ε : ℝ) (hε : 0 < ε) {r : ℝ} (hr : 4 ≤ r) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 7 / 10 ∧ 1 / 20 ≤ b - a ∧
      ∀ u ∈ Set.Icc a b,
        let s := r * Real.sqrt (1 - u ^ 2)
        let k := Nat.log 2 (Nat.floor s)
        sec2LimitProfile ε (s / (2 : ℝ) ^ k) ≤
          3 * Real.pi / (16 * (1 + ε)) - 2 * (Real.pi / (4000 * (1 + ε))) := by
  set m : ℕ := Nat.log 2 (Nat.floor r)
  set ρ : ℝ := r / (2 : ℝ) ^ m
  have hr0 : 0 ≤ r := by linarith
  have hfl_ge4 : 4 ≤ Nat.floor r := (Nat.le_floor_iff hr0).mpr (by norm_num; exact hr)
  have hfl_ne : Nat.floor r ≠ 0 := by omega
  have hm_ge2 : 2 ≤ m :=
    (Nat.le_log_iff_pow_le (by norm_num) hfl_ne).mpr (by norm_num; exact hfl_ge4)
  have hm_ge1 : 1 ≤ m := by omega
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_sub : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  have h2m_le_r : (2 : ℝ) ^ m ≤ r :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne) (Nat.floor_le hr0)
  have hr_lt_2m1 : r < (2 : ℝ) ^ (m + 1) := by
    have hlt : Nat.floor r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hle : (Nat.floor r : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hlt
    linarith [Nat.lt_floor_add_one r]
  have hρ_lo : 1 ≤ ρ := (one_le_div h2m_pos).mpr h2m_le_r
  have hρ_hi : ρ < 2 := by
    rw [div_lt_iff₀ h2m_pos]
    rw [pow_succ] at hr_lt_2m1
    linarith
  have hs_ratio : ∀ u : ℝ,
      r * Real.sqrt (1 - u ^ 2) / (2 : ℝ) ^ m = ρ * Real.sqrt (1 - u ^ 2) := fun u => by
    simp only [ρ]; ring
  by_cases hρ1 : ρ ≤ 7 / 6
  · refine ⟨0, 1 / 10, le_rfl, by norm_num, by norm_num, by norm_num, fun u hu => ?_⟩
    dsimp only
    set s := r * Real.sqrt (1 - u ^ 2)
    have hsqrt_lo : (99 / 100 : ℝ) ≤ Real.sqrt (1 - u ^ 2) := by
      rw [show (99 / 100 : ℝ) = Real.sqrt ((99 / 100) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
    have hsqrt_hi : Real.sqrt (1 - u ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])).trans_eq Real.sqrt_one
    have hsm_lo : (99 / 100 : ℝ) ≤ s / (2 : ℝ) ^ m := by
      rw [hs_ratio]; nlinarith [hρ_lo, hsqrt_lo]
    have hsm_hi : s / (2 : ℝ) ^ m ≤ 7 / 6 := by
      rw [hs_ratio]; nlinarith [hρ1, hsqrt_hi, Real.sqrt_nonneg (1 - u ^ 2)]
    by_cases hs_ge : (2 : ℝ) ^ m ≤ s
    · have hs_lt : s < (2 : ℝ) ^ (m + 1) := by
        have h1 : s ≤ (7 / 6) * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp hsm_hi
        rw [pow_succ]; linarith
      rw [log_floor_eq_of_bounds hs_ge hs_lt]
      exact sec2LimitProfile_drop hε ((one_le_div h2m_pos).mpr hs_ge) (by linarith)
        (Or.inl (by linarith))
    · push Not at hs_ge
      have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
      have hs_lo' : (99 / 50 : ℝ) * (2 : ℝ) ^ (m - 1) ≤ s := by
        have h1 : (99 / 100 : ℝ) * (2 : ℝ) ^ m ≤ s := (le_div_iff₀ h2m_pos).mp hsm_lo
        rw [h2m_sub] at h1; linarith
      have hs_ge' : (2 : ℝ) ^ (m - 1) ≤ s := by linarith
      have hs_lt' : s < (2 : ℝ) ^ ((m - 1) + 1) := by
        rwa [show (m - 1) + 1 = m by omega]
      rw [log_floor_eq_of_bounds hs_ge' hs_lt']
      have hdiv_lo : (99 / 50 : ℝ) ≤ s / (2 : ℝ) ^ (m - 1) := (le_div_iff₀ h2m1_pos).mpr hs_lo'
      have hdiv_hi : s / (2 : ℝ) ^ (m - 1) ≤ 2 := by
        rw [div_le_iff₀ h2m1_pos]; linarith [h2m_sub]
      exact sec2LimitProfile_drop hε (by linarith) hdiv_hi (Or.inr (by linarith))
  · push Not at hρ1
    by_cases hρ2 : ρ ≤ 3 / 2
    · refine ⟨13 / 20, 7 / 10, by norm_num, by norm_num, le_rfl, by norm_num, fun u hu => ?_⟩
      dsimp only
      set s := r * Real.sqrt (1 - u ^ 2)
      have hsqrt_lo : (7 / 10 : ℝ) ≤ Real.sqrt (1 - u ^ 2) := by
        rw [show (7 / 10 : ℝ) = Real.sqrt ((7 / 10) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
      have hsqrt_hi : Real.sqrt (1 - u ^ 2) ≤ 7 / 9 := by
        rw [show (7 / 9 : ℝ) = Real.sqrt ((7 / 9) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
      have hsm_lo : (49 / 60 : ℝ) ≤ s / (2 : ℝ) ^ m := by
        rw [hs_ratio]; nlinarith [hρ1, hsqrt_lo]
      have hsm_hi : s / (2 : ℝ) ^ m ≤ 7 / 6 := by
        rw [hs_ratio]; nlinarith [hρ2, hsqrt_hi, Real.sqrt_nonneg (1 - u ^ 2)]
      by_cases hs_ge : (2 : ℝ) ^ m ≤ s
      · have hs_lt : s < (2 : ℝ) ^ (m + 1) := by
          have h1 : s ≤ (7 / 6) * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp hsm_hi
          rw [pow_succ]; linarith
        rw [log_floor_eq_of_bounds hs_ge hs_lt]
        exact sec2LimitProfile_drop hε ((one_le_div h2m_pos).mpr hs_ge) (by linarith)
          (Or.inl (by linarith))
      · push Not at hs_ge
        have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
        have hs_lo' : (49 / 30 : ℝ) * (2 : ℝ) ^ (m - 1) ≤ s := by
          have h1 : (49 / 60 : ℝ) * (2 : ℝ) ^ m ≤ s := (le_div_iff₀ h2m_pos).mp hsm_lo
          rw [h2m_sub] at h1; linarith
        have hs_ge' : (2 : ℝ) ^ (m - 1) ≤ s := by linarith
        have hs_lt' : s < (2 : ℝ) ^ ((m - 1) + 1) := by
          rwa [show (m - 1) + 1 = m by omega]
        rw [log_floor_eq_of_bounds hs_ge' hs_lt']
        have hdiv_lo : (49 / 30 : ℝ) ≤ s / (2 : ℝ) ^ (m - 1) := (le_div_iff₀ h2m1_pos).mpr hs_lo'
        have hdiv_hi : s / (2 : ℝ) ^ (m - 1) ≤ 2 := by
          rw [div_le_iff₀ h2m1_pos]; linarith [h2m_sub]
        exact sec2LimitProfile_drop hε (by linarith) hdiv_hi (Or.inr (by linarith))
    · push Not at hρ2
      refine ⟨0, 1 / 10, le_rfl, by norm_num, by norm_num, by norm_num, fun u hu => ?_⟩
      dsimp only
      set s := r * Real.sqrt (1 - u ^ 2)
      have hsqrt_lo : (99 / 100 : ℝ) ≤ Real.sqrt (1 - u ^ 2) := by
        rw [show (99 / 100 : ℝ) = Real.sqrt ((99 / 100) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
      have hsqrt_hi : Real.sqrt (1 - u ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])).trans_eq Real.sqrt_one
      have hsm_lo : (297 / 200 : ℝ) ≤ s / (2 : ℝ) ^ m := by
        rw [hs_ratio]; nlinarith [hρ2, hsqrt_lo]
      have hsm_hi : s / (2 : ℝ) ^ m < 2 := by
        rw [hs_ratio]; nlinarith [hρ_hi, hsqrt_hi, Real.sqrt_nonneg (1 - u ^ 2)]
      have hs_ge : (2 : ℝ) ^ m ≤ s := by
        have h1 : (297 / 200 : ℝ) * (2 : ℝ) ^ m ≤ s := (le_div_iff₀ h2m_pos).mp hsm_lo
        linarith
      have hs_lt : s < (2 : ℝ) ^ (m + 1) := by
        have h1 : s < 2 * (2 : ℝ) ^ m := (div_lt_iff₀ h2m_pos).mp hsm_hi
        rw [pow_succ]; linarith
      rw [log_floor_eq_of_bounds hs_ge hs_lt]
      exact sec2LimitProfile_drop hε (by linarith) hsm_hi.le (Or.inr (by linarith))

/-- The 3D upper asymptotic density of the Section 2 non-parallel cylinder packing is strictly
less than `3 * π / (16 * (1 + ε))`, refuting the literal 3D upper-density claim. -/
theorem calc_upper_density_refuted (ε : ℝ) (hε : 0 < ε) :
    upperDensity3 (sec2Packing ε hε) < 3 * Real.pi / (16 * (1 + ε)) := by
  set U : ℝ := 3 * Real.pi / (16 * (1 + ε))
  set δ₀ : ℝ := Real.pi / (4000 * (1 + ε))
  have hU_pos : 0 < U := by positivity
  have hδ₀_pos : 0 < δ₀ := by positivity
  set τ : ℝ := δ₀ / 40
  set η : ℝ := min (1 / 10) (δ₀ / 60)
  have hτ_pos : 0 < τ := by positivity
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le10 : η ≤ 1 / 10 := min_le_left _ _
  have hη_le60 : η ≤ δ₀ / 60 := min_le_right _ _
  have hη1 : η < 1 := lt_of_le_of_lt hη_le10 (by norm_num)
  obtain ⟨R₀, _, hR₀⟩ := sec2DualPacking_ballRatio2_uniform ε hε τ hτ_pos
  have hc_pos : 0 < Real.sqrt (1 - (1 - η) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hη0, hη1])
  set R₁ : ℝ := max 4 (max R₀ 1 / Real.sqrt (1 - (1 - η) ^ 2))
  have hev : ∀ᶠ r : ℝ in Filter.atTop,
      ballRatio3 (sec2Packing ε hε).union r ≤ U - δ₀ / 40 := by
    rw [Filter.eventually_atTop]
    refine ⟨R₁, fun r hr => ?_⟩
    have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hr
    have hr_pos : 0 < r := by linarith
    have hs_ge : ∀ u ∈ Set.Icc (0 : ℝ) (1 - η), max R₀ 1 ≤ r * Real.sqrt (1 - u ^ 2) := by
      intro u hu
      have hr_div : max R₀ 1 / Real.sqrt (1 - (1 - η) ^ 2) ≤ r := le_trans (le_max_right _ _) hr
      have h1 : max R₀ 1 ≤ r * Real.sqrt (1 - (1 - η) ^ 2) := (div_le_iff₀ hc_pos).mp hr_div
      have h2 : Real.sqrt (1 - (1 - η) ^ 2) ≤ Real.sqrt (1 - u ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2, hη0, hη1])
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hr_pos.le)
    obtain ⟨a, b, ha0, hab, hb7, hba, hdrop_prof⟩ := sec2_drop_subinterval ε hε hr4
    have hb_le : b ≤ 1 - η := by linarith
    rw [ballRatio3_eq_integral_dual (sec2Packing ε hε) (sec2Centers ε hε)
      (sec2Packing_axisPerpOA ε hε) hr_pos, ← sec2DualPacking_eq ε hε]
    have hdrop := integral_drop_on_subinterval
      (g := fun u : ℝ =>
        (1 - u ^ 2) * ballRatio2 (sec2DualPacking ε hε).union (r * Real.sqrt (1 - u ^ 2)))
      (a := a) (b := b) (M := U + τ) (δ := 2 * δ₀) (η := η)
      ha0 hab hb_le hη0 hη1 (by positivity) (by positivity)
      (ballRatio2_integrand_intervalIntegrable (sec2DualPacking ε hε).union r 0 1
        (by norm_num) le_rfl zero_le_one)
      (fun u hu => (mul_le_mul_of_nonneg_left (ballRatio2_le_one _ _)
        (by nlinarith [hu.1, hu.2, hη1])).trans (by linarith))
      (fun u hu => by
        have hs_R0 : R₀ ≤ r * Real.sqrt (1 - u ^ 2) := le_trans (le_max_left _ _) (hs_ge u hu)
        have hs_1 : 1 ≤ r * Real.sqrt (1 - u ^ 2) := le_trans (le_max_right _ _) (hs_ge u hu)
        have hspec := hR₀ (r * Real.sqrt (1 - u ^ 2)) hs_R0
        dsimp only at hspec
        have hprof_le : sec2LimitProfile ε
            (r * Real.sqrt (1 - u ^ 2) /
              (2 : ℝ) ^ (Nat.log 2 (Nat.floor (r * Real.sqrt (1 - u ^ 2))))) ≤ U :=
          sec2LimitProfile_le_upper hε (div_pos (by linarith) (by positivity))
        have hrat_le : ballRatio2 (sec2DualPacking ε hε).union (r * Real.sqrt (1 - u ^ 2)) ≤
            U + τ := by
          linarith [(abs_lt.mp hspec).2, hprof_le]
        exact mul_le_mul_of_nonneg_left hrat_le (by nlinarith [hu.1, hu.2, hη0]))
      (fun u hu => by
        have hu' : u ∈ Set.Icc (0 : ℝ) (1 - η) := ⟨ha0.trans hu.1, hu.2.trans hb_le⟩
        have hs_R0 : R₀ ≤ r * Real.sqrt (1 - u ^ 2) := le_trans (le_max_left _ _) (hs_ge u hu')
        have hspec := hR₀ (r * Real.sqrt (1 - u ^ 2)) hs_R0
        dsimp only at hspec
        have hprof_drop := hdrop_prof u hu
        dsimp only at hprof_drop
        have hrat_le : ballRatio2 (sec2DualPacking ε hε).union (r * Real.sqrt (1 - u ^ 2)) ≤
            (U + τ) - 2 * δ₀ := by
          linarith [(abs_lt.mp hspec).2, hprof_drop]
        exact mul_le_mul_of_nonneg_left hrat_le (by nlinarith [hu'.1, hu'.2, hη0]))
    have h1mb2 : (1 / 2 : ℝ) ≤ 1 - b ^ 2 := by nlinarith [ha0, hab, hb7]
    have hterm : (3 / 40 : ℝ) * δ₀ ≤ (3 / 2 : ℝ) * (2 * δ₀) * (b - a) * (1 - b ^ 2) := by
      have hba1 : (1 / 40 : ℝ) ≤ (b - a) * (1 - b ^ 2) := by nlinarith [hba, h1mb2]
      nlinarith [hδ₀_pos, hba1]
    linarith [hdrop, hterm, hη_le60, show τ = δ₀ / 40 from rfl]
  have hlimsup : upperDensity3 (sec2Packing ε hε) ≤ U - δ₀ / 40 := by
    rw [upperDensity3_def]
    exact Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le Filter.atTop (fun r => ballRatio3_nonneg _ r))
      hev
  linarith

end Papers.arxiv_2310_06943
