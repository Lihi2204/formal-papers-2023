module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.SinhWindowAliasing
public import Papers.arxiv_2306_17594.TimeWindowError

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Exponential Error Decay for `sinh`-Type Regularized Shannon Sampling

Formalization of the repaired uniform exponential error estimate for `φ_sinh` in Section 4 of
Melanie Kircheis,
Daniel Potts, and Manfred Tasche, *On numerical realizations of Shannon's sampling theorem*
(`arXiv:2306.17594`), under standard Lean axioms.

## Main declarations

* `sinhRegShannon_error_bound`: uniform exponential error decay with explicit prefactor `24`,
  `‖f(t) - (R_{sinh, m} f)(t)‖ ≤ 24 √N e^{-m π λ / (1 + λ)} ‖f‖_{L²(ℝ)}` for all `0 < N`,
  `0 < λ`, `L = N (1 + λ)`, `2 ≤ m`, `f ∈ 𝓑_{N/2}(ℝ)` continuous, and `t ∈ ℝ`.

## Formalization Notes

In `\label{Thm:error-sinhregShannon}`, the paper states
prefactor `1` instead of a uniform constant `C > 1`. `TimeWindowErrata.lean` gives an explicit
counterexample violating prefactor `1`, while `sinhRegShannon_error_bound` establishes the repaired
uniform estimate with constant `24`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

private lemma sinh_tsum_aliasing_split {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) (v : ℝ) :
    let β : ℝ := windowBeta N L m
    let c : ℝ := 2 * Real.pi * (m : ℝ) / (β * L)
    let w_neg : ℝ := c * (v - L / 2)
    let w_pos : ℝ := c * (v + L / 2)
    let g_all : ℝ → ℝ := fun w ↦
      if |w| < 1 then
        Real.pi / (2 * Real.sqrt (1 - w ^ 2)) * Real.besselI 1 (β * Real.sqrt (1 - w ^ 2))
      else if |w| = 1 then Real.pi * β / 4
      else Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))
    (∑' j : ℤ, if j = 0 then (0 : ℝ) else
      |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2),
        ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)|) =
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else
        |(β / (Real.pi * Real.sinh β)) *
          ∫ w in (w_pos + ((k - 1 : ℕ) : ℝ) * (c * L))..(w_pos + (k : ℝ) * (c * L)), g_all w|) +
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else
        |(β / (Real.pi * Real.sinh β)) *
          ∫ w in (-w_neg + ((k - 1 : ℕ) : ℝ) * (c * L))..(-w_neg + (k : ℝ) * (c * L)),
            g_all w|) := by
  intro β c w_neg w_pos g_all
  have hL_pos : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hβ_pos : 0 < β := by
    dsimp only [β]; rw [windowBeta_apply]; have : 0 < L - N := sub_pos.mpr hNL; positivity
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ_pos
  have hc_pos : 0 < c := by positivity
  have hφHat_int : Integrable (fun u : ℝ ↦
      ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)) volume :=
    integrable_sinhWindowFT hN hNL hm
  have hg_rew : (fun u : ℝ ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)) =
      fun u : ℝ ↦ (2 * (m : ℝ) / (L * Real.sinh β)) * g_all (c * u) := by
    ext u; exact sinhWindow_fourierTransform hN hNL hm u
  have hg_even : ∀ w : ℝ, g_all (-w) = g_all w := fun w ↦ by
    dsimp only [g_all]; simp only [abs_neg, neg_sq]
  have hpref_mul : (2 * (m : ℝ) / (L * Real.sinh β)) * c⁻¹ = β / (Real.pi * Real.sinh β) := by
    dsimp only [c]
    field_simp [hβ_pos.ne', hL_pos.ne', hm_pos.ne', Real.pi_ne_zero, hsinhβ_pos.ne']
  have hint_subst : ∀ a b : ℝ,
      (∫ u in a..b, ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)) =
        (β / (Real.pi * Real.sinh β)) * ∫ w in (c * a)..(c * b), g_all w := fun a b ↦ by
    rw [hg_rew, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left g_all hc_pos.ne' (a := a) (b := b)
    simp only [smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, hpref_mul]
  let fℤ : ℤ → ℝ := fun j ↦ if j = 0 then (0 : ℝ) else
    |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2),
      ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)|
  have hfℤ_summ : Summable fℤ := by
    refine Summable.of_nonneg_of_le (fun j ↦ by dsimp [fℤ]; split_ifs <;> positivity)
      (fun j ↦ ?_) (summable_interval_integral_of_integrable hφHat_int hL_pos v)
    dsimp [fℤ]; split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hf_nat : Summable (fun n : ℕ ↦ fℤ (n : ℤ)) := hfℤ_summ.comp_injective Nat.cast_injective
  have hf_neg : Summable (fun n : ℕ ↦ fℤ (-((n + 1 : ℕ) : ℤ))) :=
    hfℤ_summ.comp_injective (fun a b h ↦ by omega)
  have hsplit_ℤ : ∑' j : ℤ, fℤ j =
      fℤ 0 + (∑' n : ℕ, fℤ ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, fℤ (-((n + 1 : ℕ) : ℤ)) := by
    rw [tsum_of_nat_of_neg_add_one hf_nat (by simpa using hf_neg)]
    rw [hf_nat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  have hf0 : fℤ 0 = 0 := by simp [fℤ]
  rw [hf0, zero_add] at hsplit_ℤ
  have heq_pos : ∀ n : ℕ, fℤ ((n + 1 : ℕ) : ℤ) =
      |(β / (Real.pi * Real.sinh β)) *
        ∫ w in (-w_neg + (n : ℝ) * (c * L))..(-w_neg + ((n + 1 : ℕ) : ℝ) * (c * L)),
          g_all w| := by
    intro n
    dsimp only [fℤ]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hint_subst]
    have hneg_int := intervalIntegral.integral_comp_neg g_all
      (a := -w_neg + (n : ℝ) * (c * L)) (b := -w_neg + ((n + 1 : ℕ) : ℝ) * (c * L))
    have hcongr : (∫ x in (-w_neg + (n : ℝ) * (c * L))..(-w_neg + ((n + 1 : ℕ) : ℝ) * (c * L)),
        g_all (-x)) =
        ∫ x in (-w_neg + (n : ℝ) * (c * L))..(-w_neg + ((n + 1 : ℕ) : ℝ) * (c * L)),
          g_all x :=
      intervalIntegral.integral_congr fun x _ ↦ hg_even x
    rw [hcongr] at hneg_int
    have ha : -(-w_neg + ((n + 1 : ℕ) : ℝ) * (c * L)) =
        c * (v - ((n + 1 : ℕ) : ℝ) * L - L / 2) := by
      dsimp only [w_neg]; push_cast; ring
    have hb : -(-w_neg + (n : ℝ) * (c * L)) =
        c * (v - ((n + 1 : ℕ) : ℝ) * L + L / 2) := by
      dsimp only [w_neg]; push_cast; ring
    rw [ha, hb] at hneg_int
    simp only [Int.cast_natCast]
    rw [← hneg_int]
  have hpos_sum : (∑' n : ℕ, fℤ ((n + 1 : ℕ) : ℤ)) =
      ∑' k : ℕ, if k = 0 then (0 : ℝ) else
        |(β / (Real.pi * Real.sinh β)) *
          ∫ w in (-w_neg + ((k - 1 : ℕ) : ℝ) * (c * L))..(-w_neg + (k : ℝ) * (c * L)),
            g_all w| := by
    symm
    have hs_pos : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
        |(β / (Real.pi * Real.sinh β)) *
          ∫ w in (-w_neg + ((k - 1 : ℕ) : ℝ) * (c * L))..(-w_neg + (k : ℝ) * (c * L)),
            g_all w|) := by
      rw [← summable_nat_add_iff 1]
      refine ((summable_nat_add_iff 1).mpr hf_nat).congr fun n ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel, ← heq_pos n]
    rw [hs_pos.tsum_eq_zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel, heq_pos n]
  have heq_neg : ∀ n : ℕ, fℤ (-((n + 1 : ℕ) : ℤ)) =
      |(β / (Real.pi * Real.sinh β)) *
        ∫ w in (w_pos + (n : ℝ) * (c * L))..(w_pos + ((n + 1 : ℕ) : ℝ) * (c * L)),
          g_all w| := by
    intro n
    dsimp only [fℤ]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hint_subst]
    congr 3 <;> · dsimp only [w_pos]; push_cast; ring
  have hneg_sum : (∑' n : ℕ, fℤ (-((n + 1 : ℕ) : ℤ))) =
      ∑' k : ℕ, if k = 0 then (0 : ℝ) else
        |(β / (Real.pi * Real.sinh β)) *
          ∫ w in (w_pos + ((k - 1 : ℕ) : ℝ) * (c * L))..(w_pos + (k : ℝ) * (c * L)),
            g_all w| := by
    symm
    have hs_neg : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
        |(β / (Real.pi * Real.sinh β)) *
          ∫ w in (w_pos + ((k - 1 : ℕ) : ℝ) * (c * L))..(w_pos + (k : ℝ) * (c * L)),
            g_all w|) := by
      rw [← summable_nat_add_iff 1]
      refine hf_neg.congr fun n ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel, ← heq_neg n]
    rw [hs_neg.tsum_eq_zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel, heq_neg n]
  change ∑' j : ℤ, fℤ j = _
  linarith [hsplit_ℤ, hpos_sum, hneg_sum]

/-- Repaired uniform exponential error decay estimate for the `sinh`-type regularized Shannon
sampling formula:
for all `0 < N`, `0 < λ`, `L = N (1 + λ)`, `2 ≤ m`, `f ∈ 𝓑_{N/2}(ℝ)` continuous, and `t ∈ ℝ`,
`‖f(t) - (R_{sinh, m} f)(t)‖ ≤ 24 √N e^{-m π λ / (1 + λ)} ‖f‖_{L²(ℝ)}`. -/
theorem sinhRegShannon_error_bound {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {m : ℕ} (hm : 2 ≤ m) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandlimitedHalfN N f) (t : ℝ) :
    ‖f t - regShannonSum L (sinhWindow N L m) f t‖ ≤
      24 * Real.sqrt N * Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam)) *
        Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  set β : ℝ := windowBeta N L m
  have hβ_eq : β = (m : ℝ) * Real.pi * lam / (1 + lam) := by
    dsimp only [β]; rw [windowBeta_apply, hL]
    have hsub : N * (1 + lam) - N = N * lam := by ring
    rw [hsub]; field_simp [hN.ne', h1lam_pos.ne']
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ_pos
  have hφ : IsTimeWindow L m (sinhWindow N L m) := sinhWindow_mem_isTimeWindow hN hNL hm
  have hφHat_int : Integrable (fun u : ℝ ↦
      ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)) volume :=
    integrable_sinhWindowFT hN hNL hm
  set M : ℝ := 24 * Real.exp (-β)
  have hM_nn : 0 ≤ M := by positivity
  have hmain := regShannon_error_bound_of_aliasing_le hN hNL hm hφ hφHat_int hM_nn
    (fun v hv ↦ ?_) hf_cont hf t
  · have hneg : -β = -(m : ℝ) * Real.pi * lam / (1 + lam) := by rw [hβ_eq]; ring
    have hM_rew : Real.sqrt N * M * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) =
        24 * Real.sqrt N * Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam)) *
          Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
      dsimp only [M]; rw [hneg]; ring
    rwa [hM_rew] at hmain
  · let c : ℝ := 2 * Real.pi * (m : ℝ) / (β * L)
    have hc_pos : 0 < c := by positivity
    let g_all : ℝ → ℝ := fun w ↦
      if |w| < 1 then
        Real.pi / (2 * Real.sqrt (1 - w ^ 2)) * Real.besselI 1 (β * Real.sqrt (1 - w ^ 2))
      else if |w| = 1 then Real.pi * β / 4
      else Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))
    have hg_rew : (fun u : ℝ ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)) =
        fun u : ℝ ↦ (2 * (m : ℝ) / (L * Real.sinh β)) * g_all (c * u) := by
      ext u; exact sinhWindow_fourierTransform hN hNL hm u
    have hg_cont : Continuous g_all := by
      have hcont_u : Continuous (fun w : ℝ ↦
          ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * (c⁻¹ * w) * s)) :=
        (continuous_sinhWindowFT hN hNL hm).comp (continuous_const.mul continuous_id)
      have heq_g : g_all = fun w : ℝ ↦ (L * Real.sinh β / (2 * (m : ℝ))) *
          ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * (c⁻¹ * w) * s) := by
        ext w
        rw [congrFun hg_rew (c⁻¹ * w), mul_inv_cancel_left₀ hc_pos.ne']
        field_simp [hL_pos.ne', hsinhβ_pos.ne', hm_pos.ne']
      rw [heq_g]
      exact continuous_const.mul hcont_u
    have hg_out : ∀ w : ℝ, 1 < |w| →
        g_all w = Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
          Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) := fun w hw ↦ by
      dsimp only [g_all]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hw.le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hw.ne')]
    have hg_even : ∀ w : ℝ, g_all (-w) = g_all w := fun w ↦ by
      dsimp only [g_all]; simp only [abs_neg, neg_sq]
    have hpref_mul : (2 * (m : ℝ) / (L * Real.sinh β)) * c⁻¹ = β / (Real.pi * Real.sinh β) := by
      dsimp only [c]
      field_simp [hβ_pos.ne', hL_pos.ne', hm_pos.ne', Real.pi_ne_zero, hsinhβ_pos.ne']
    have hint_subst : ∀ a b : ℝ,
        (∫ u in a..b, ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)) =
          (β / (Real.pi * Real.sinh β)) * ∫ w in (c * a)..(c * b), g_all w := fun a b ↦ by
      rw [hg_rew, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_mul_left g_all hc_pos.ne' (a := a) (b := b)
      simp only [smul_eq_mul] at hcomp
      rw [hcomp, ← mul_assoc, hpref_mul]
    set w_neg : ℝ := c * (v - L / 2)
    set w_pos : ℝ := c * (v + L / 2)
    have hβ_eq' : β = Real.pi * (m : ℝ) * (L - N) / L := windowBeta_apply N L m
    have hw_pos_ge1 : 1 ≤ w_pos := by
      dsimp only [w_pos, c]; rw [hβ_eq']
      have hv_ge : (L - N) / 2 ≤ v + L / 2 := by linarith [hv.1]
      have hden_pos : 0 < Real.pi * (m : ℝ) * (L - N) / L * L := by
        have : Real.pi * (m : ℝ) * (L - N) / L * L = Real.pi * (m : ℝ) * (L - N) := by
          field_simp [hL_pos.ne']
        rw [this]; positivity [sub_pos.mpr hNL]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      calc 1 * (Real.pi * (m : ℝ) * (L - N) / L * L)
          = Real.pi * (m : ℝ) * (L - N) := by field_simp [hL_pos.ne']
        _ = 2 * Real.pi * (m : ℝ) * ((L - N) / 2) := by ring
        _ ≤ 2 * Real.pi * (m : ℝ) * (v + L / 2) :=
            mul_le_mul_of_nonneg_left hv_ge (by positivity)
    have hw_neg_le_neg1 : w_neg ≤ -1 := by
      dsimp only [w_neg, c]; rw [hβ_eq']
      have hv_le : v - L / 2 ≤ -((L - N) / 2) := by linarith [hv.2]
      have hden_pos : 0 < Real.pi * (m : ℝ) * (L - N) / L * L := by
        have : Real.pi * (m : ℝ) * (L - N) / L * L = Real.pi * (m : ℝ) * (L - N) := by
          field_simp [hL_pos.ne']
        rw [this]; positivity [sub_pos.mpr hNL]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      calc 2 * Real.pi * (m : ℝ) * (v - L / 2)
          ≤ 2 * Real.pi * (m : ℝ) * (-((L - N) / 2)) :=
            mul_le_mul_of_nonneg_left hv_le (by positivity)
        _ = -(Real.pi * (m : ℝ) * (L - N)) := by ring
        _ = -1 * (Real.pi * (m : ℝ) * (L - N) / L * L) := by field_simp [hL_pos.ne']
    have hsplit_main : (∫ w in w_neg..w_pos, g_all w) =
        (∫ w in w_neg..(-1 : ℝ), g_all w) + (∫ w in (-1 : ℝ)..1, g_all w) +
          (∫ w in (1 : ℝ)..w_pos, g_all w) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) w_neg (-1))
        (hg_cont.intervalIntegrable (μ := volume) (-1) 1)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) w_neg 1)
        (hg_cont.intervalIntegrable (μ := volume) 1 w_pos)
      linarith
    have hmid_eq : (∫ w in (-1 : ℝ)..1, g_all w) = (Real.pi / β) * (Real.cosh β - 1) := by
      have hsing : (volume : Measure ℝ) ({-1, 1} : Set ℝ) = 0 := by
        rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
      have hae' : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ -1 ∧ w ≠ 1 := by
        rw [ae_iff]; refine measure_mono_null (fun w hw ↦ ?_) hsing
        simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hw; simpa using hw
      have hae : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ uIoc (-1 : ℝ) 1 → g_all w =
          Real.pi / (2 * Real.sqrt (1 - w ^ 2)) *
            Real.besselI 1 (β * Real.sqrt (1 - w ^ 2)) := by
        filter_upwards [hae'] with w ⟨_, h2⟩ hw
        rw [uIoc_of_le (by norm_num)] at hw
        have hlt : |w| < 1 := abs_lt.mpr ⟨hw.1, lt_of_le_of_ne hw.2 h2⟩
        dsimp only [g_all]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [intervalIntegral.integral_congr_ae hae]
      exact integral_sinh_main_lobe hβ_pos
    have hmain_lobe_le :
        |1 - (β / (Real.pi * Real.sinh β)) * ∫ w in (-1 : ℝ)..1, g_all w| ≤
          2 * Real.exp (-β) := by
      rw [hmid_eq]
      have hrew : (β / (Real.pi * Real.sinh β)) * ((Real.pi / β) * (Real.cosh β - 1)) =
          (Real.cosh β - 1) / Real.sinh β := by
        field_simp [hβ_pos.ne', Real.pi_ne_zero, hsinhβ_pos.ne']
      have hexp_mul : Real.exp β * Real.exp (-β) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hnum : 1 + Real.exp (-β) ≠ 0 := by positivity
      have hval : 1 - (β / (Real.pi * Real.sinh β)) * ((Real.pi / β) * (Real.cosh β - 1)) =
          2 * Real.exp (-β) / (1 + Real.exp (-β)) := by
        rw [hrew, Real.cosh_eq, Real.sinh_eq]
        have hsne : Real.exp β - Real.exp (-β) ≠ 0 := by
          have : (Real.exp β - Real.exp (-β)) / 2 = Real.sinh β := (Real.sinh_eq β).symm
          linarith
        have hdiv : ((Real.exp β + Real.exp (-β)) / 2 - 1) / ((Real.exp β - Real.exp (-β)) / 2) =
            (Real.exp β + Real.exp (-β) - 2) / (Real.exp β - Real.exp (-β)) := by
          field_simp
        rw [hdiv]
        field_simp [hsne, hnum]
        calc ((Real.exp β - Real.exp (-β)) - (Real.exp β + Real.exp (-β) - 2)) *
              (1 + Real.exp (-β))
            = (2 - 2 * Real.exp (-β)) * (1 + Real.exp (-β)) := by ring
          _ = 2 * (1 - Real.exp (-β) ^ 2) := by ring
          _ = 2 * (Real.exp β * Real.exp (-β) - Real.exp (-β) * Real.exp (-β)) := by
              rw [hexp_mul]; ring
          _ = Real.exp (-β) * 2 * (Real.exp β - Real.exp (-β)) := by ring
      rw [hval, abs_of_nonneg (by positivity)]
      exact div_le_self (by positivity) (by linarith [Real.exp_pos (-β)])
    have hcL_eq : c * L = 2 * Real.pi * (m : ℝ) / β := by
      dsimp only [c]; field_simp [hβ_pos.ne', hL_pos.ne']
    have hcL_ge_4pi : 4 * Real.pi / β ≤ c * L := by
      rw [hcL_eq]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, hm_ge2]) hβ_pos.le
    have hcL_ge2 : 2 ≤ c * L := by
      dsimp only [c]; rw [hβ_eq']
      have hLsub : 0 < L - N := sub_pos.mpr hNL
      calc (2 : ℝ) = 2 * (L - N) / (L - N) := by field_simp [hLsub.ne']
        _ ≤ 2 * L / (L - N) := div_le_div_of_nonneg_right (by linarith [hN]) hLsub.le
        _ = (2 * Real.pi * (m : ℝ) / ((Real.pi * (m : ℝ) * (L - N) / L) * L)) * L := by
            field_simp [Real.pi_ne_zero, hm_pos.ne', hL_pos.ne', hLsub.ne']
    have hsplit_tail := sinh_tsum_aliasing_split hN hNL hm v
    dsimp only at hsplit_tail
    have hright_half := sinh_halfline_aliasing_le hβ_pos hw_pos_ge1 hcL_ge2 hcL_ge_4pi
      hg_cont hg_out
    have hleft_half := sinh_halfline_aliasing_le hβ_pos (by linarith : 1 ≤ -w_neg) hcL_ge2
      hcL_ge_4pi hg_cont hg_out
    have hneg_w_eq : |(β / (Real.pi * Real.sinh β)) * ∫ w in w_neg..(-1 : ℝ), g_all w| =
        |(β / (Real.pi * Real.sinh β)) * ∫ w in (1 : ℝ)..(-w_neg), g_all w| := by
      have hcomp := intervalIntegral.integral_comp_neg g_all (a := 1) (b := -w_neg)
      have hcongr : (∫ x in (1 : ℝ)..(-w_neg), g_all (-x)) =
          ∫ x in (1 : ℝ)..(-w_neg), g_all x :=
        intervalIntegral.integral_congr fun x _ ↦ hg_even x
      rw [hcongr, neg_neg] at hcomp
      rw [← hcomp]
    have hmain_tri :
        |1 - ∫ u in (v - L / 2)..(v + L / 2),
            ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * u * s)| ≤
          2 * Real.exp (-β) +
            |(β / (Real.pi * Real.sinh β)) * ∫ w in (1 : ℝ)..w_pos, g_all w| +
            |(β / (Real.pi * Real.sinh β)) * ∫ w in (1 : ℝ)..(-w_neg), g_all w| := by
      rw [hint_subst, hsplit_main]
      set P : ℝ := β / (Real.pi * Real.sinh β)
      set A : ℝ := ∫ w in w_neg..(-1 : ℝ), g_all w
      set B : ℝ := ∫ w in (-1 : ℝ)..1, g_all w
      set C : ℝ := ∫ w in (1 : ℝ)..w_pos, g_all w
      have hrew : 1 - P * (A + B + C) = (1 - P * B) - P * C - P * A := by ring
      rw [hrew]
      calc |(1 - P * B) - P * C - P * A|
          ≤ |(1 - P * B) - P * C| + |P * A| := abs_sub _ _
        _ ≤ (|1 - P * B| + |P * C|) + |P * A| := add_le_add (abs_sub _ _) le_rfl
        _ = |1 - P * B| + |P * C| + |(β / (Real.pi * Real.sinh β)) *
              ∫ w in (1 : ℝ)..(-w_neg), g_all w| := by rw [hneg_w_eq]
        _ ≤ 2 * Real.exp (-β) + |P * C| + |(β / (Real.pi * Real.sinh β)) *
              ∫ w in (1 : ℝ)..(-w_neg), g_all w| := by linarith [hmain_lobe_le]
    linarith [hmain_tri, hsplit_tail, hright_half, hleft_half]

end Papers.arxiv_2306_17594

end
