module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.BridgeGridBounds
public import Papers.arxiv_2310_16657.BridgeLocalBounds
public import Papers.arxiv_2310_16657.BridgeThetaKernel
public import Papers.arxiv_2310_16657.BridgeThetaRiemann
public import Papers.arxiv_2310_16657.TwoBarrierReflection

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic Bridge Limit for Strict Interior Excursions

This module proves equation `(3.1)` of Ze-Chun Hu, Xue Peng, Renming Song, and
Yuan Tan, *The asymptotic behavior of rarely visited edges of the simple random walk*
(`Rarely-visited-edges_2026-1-19.tex`, `arXiv:2310.16657v2`):
`lim_{t → ∞} t * P.real (eventC1 S t) = 1 / 4`, where
`eventC1 S t = {0 < S_l < S_t for all 0 < l < t}`.

## Main declarations

- `Papers.arxiv_2310_16657.tendsto_mul_prob_eventC1`: `t * P.real (eventC1 S t) → 1 / 4` as
  `t → ∞`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, equation `(3.1)`: `tendsto_mul_prob_eventC1`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Second-difference identities and local Gaussian bounds -/

section BridgeLimit

private lemma lattice_secondDiff_sub_riemann_le {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) :
    let w := fifthIterSqrt m
    |(∑ r ∈ Finset.Iic (m / 2),
        (m : ℝ) * (∑ j ∈ Finset.range (m + 2),
          (Δ2Choose m ((r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ)) : ℝ)) *
          (1 / 2 : ℝ) ^ m) -
      (4 / Real.sqrt (2 * Real.pi)) *
        (∑ r ∈ Finset.Iic (m / 2),
          thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
            (2 / Real.sqrt (m : ℝ)))| ≤
      ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m +
      80 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * Real.exp (-((w : ℝ) ^ 2) / 32) +
      640000 * ((w : ℝ) + 1) ^ 26 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 +
      2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) / (m : ℝ) +
      256 * ((m : ℝ) + 1) * Real.exp (-((w : ℝ) ^ 2) / 32) := by
  intro w
  have hw32_le_m : w ^ 32 ≤ m := fifthIterSqrt_pow32_le m
  let P := (Finset.Iic (m / 2)) ×ˢ (Finset.range (m + 2))
  let P_near := P.filter fun p : ℕ × ℕ ↦
    (2 : ℤ) ≤ zOfGrid m p ∧ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17
  let P_out := P.filter fun p : ℕ × ℕ ↦
    ¬((2 : ℤ) ≤ zOfGrid m p ∧ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17)
  let P_low := P_out.filter fun p : ℕ × ℕ ↦ zOfGrid m p < 2
  let P_far := P_out.filter fun p : ℕ × ℕ ↦ ¬(zOfGrid m p < 2)
  have hL_eq : (∑ r ∈ Finset.Iic (m / 2),
      (m : ℝ) * (∑ j ∈ Finset.range (m + 2),
        (Δ2Choose m ((r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ)) : ℝ)) *
        (1 / 2 : ℝ) ^ m) = ∑ p ∈ P, termLGrid m p := by
    rw [Finset.sum_product]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; rfl
  have hG_split : |(4 / Real.sqrt (2 * Real.pi)) *
      (∑ r ∈ Finset.Iic (m / 2),
        thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          (2 / Real.sqrt (m : ℝ))) - ∑ p ∈ P, termGGrid m p| ≤
      256 * ((m : ℝ) + 1) * Real.exp (-((w : ℝ) ^ 2) / 32) := by
    have hrew : ∑ p ∈ P, termGGrid m p = (4 / Real.sqrt (2 * Real.pi)) *
        (∑ r ∈ Finset.Iic (m / 2),
          (∑ j ∈ Finset.range (m + 2),
            (((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 - 1) *
              Real.exp (-((2 * (j : ℝ) + 1) *
                (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 2)) *
            (2 / Real.sqrt (m : ℝ))) := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [termGGrid_def, yOfGrid_def]
    rw [hrew, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 4 / Real.sqrt (2 * Real.pi)), ← Finset.sum_sub_distrib]
    have hcoef4 : 4 / Real.sqrt (2 * Real.pi) ≤ 4 := by
      have : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
      exact div_le_self (by norm_num) this
    have hr_tail : ∀ r ∈ Finset.Iic (m / 2),
        |thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          (2 / Real.sqrt (m : ℝ)) -
          (∑ j ∈ Finset.range (m + 2),
            (((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 - 1) *
              Real.exp (-((2 * (j : ℝ) + 1) *
                (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 2)) *
            (2 / Real.sqrt (m : ℝ))| ≤
          64 * Real.exp (-((w : ℝ) ^ 2) / 32) := fun _ _ ↦
      theta_tail_trunc_bound hmw hw32_le_m
    calc (4 / Real.sqrt (2 * Real.pi)) *
          |∑ r ∈ Finset.Iic (m / 2),
            (thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
                (2 / Real.sqrt (m : ℝ)) -
              (∑ j ∈ Finset.range (m + 2),
                (((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 - 1) *
                  Real.exp (-((2 * (j : ℝ) + 1) *
                    (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 2)) *
                (2 / Real.sqrt (m : ℝ)))|
        ≤ 4 * ∑ r ∈ Finset.Iic (m / 2), 64 * Real.exp (-((w : ℝ) ^ 2) / 32) := by
          gcongr
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hr_tail)
      _ = 4 * (((m / 2 + 1 : ℕ) : ℝ) * (64 * Real.exp (-((w : ℝ) ^ 2) / 32))) := by
          rw [sum_const, Nat.card_Iic, nsmul_eq_mul]
      _ ≤ 256 * ((m : ℝ) + 1) * Real.exp (-((w : ℝ) ^ 2) / 32) := by
          have : ((m / 2 + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
            exact_mod_cast (by omega : m / 2 + 1 ≤ m + 1)
          nlinarith only [this, Real.exp_pos (-((w : ℝ) ^ 2) / 32)]
  have hP_split : ∀ g : ℕ × ℕ → ℝ, ∑ p ∈ P, g p = (∑ p ∈ P_near, g p) + ∑ p ∈ P_out, g p :=
    fun g ↦ (Finset.sum_filter_add_sum_filter_not P _ g).symm
  have hP_out_split : ∑ p ∈ P_out, termLGrid m p =
      (∑ p ∈ P_low, termLGrid m p) + ∑ p ∈ P_far, termLGrid m p :=
    (Finset.sum_filter_add_sum_filter_not P_out _ (termLGrid m)).symm
  have h_near_bound := near_pairs_err_bound hmw
  have h_low_bound := low_pairs_err_bound hmw
  have h_far_bound := far_pairs_err_bound hmw
  have h_Gout_bound := gout_pairs_err_bound hmw
  rw [hL_eq]
  have hmain_id : (∑ p ∈ P, termLGrid m p) -
      (4 / Real.sqrt (2 * Real.pi)) *
        (∑ r ∈ Finset.Iic (m / 2),
          thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
            (2 / Real.sqrt (m : ℝ))) =
      ((∑ p ∈ P_near, (termLGrid m p - termGGrid m p)) +
          (∑ p ∈ P_low, termLGrid m p) + (∑ p ∈ P_far, termLGrid m p)) -
        ((∑ p ∈ P_out, termGGrid m p) +
          ((4 / Real.sqrt (2 * Real.pi)) *
            (∑ r ∈ Finset.Iic (m / 2),
              thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
                (2 / Real.sqrt (m : ℝ))) - ∑ p ∈ P, termGGrid m p)) := by
    rw [hP_split (termLGrid m), hP_split (termGGrid m), hP_out_split, Finset.sum_sub_distrib]; ring
  rw [hmain_id]
  have h1 := abs_sub
    ((∑ p ∈ P_near, (termLGrid m p - termGGrid m p)) +
        (∑ p ∈ P_low, termLGrid m p) + (∑ p ∈ P_far, termLGrid m p))
    ((∑ p ∈ P_out, termGGrid m p) +
      ((4 / Real.sqrt (2 * Real.pi)) *
        (∑ r ∈ Finset.Iic (m / 2),
          thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
            (2 / Real.sqrt (m : ℝ))) - ∑ p ∈ P, termGGrid m p))
  have h2 := abs_add_le
    ((∑ p ∈ P_near, (termLGrid m p - termGGrid m p)) + (∑ p ∈ P_low, termLGrid m p))
    (∑ p ∈ P_far, termLGrid m p)
  have h3 := abs_add_le
    (∑ p ∈ P_near, (termLGrid m p - termGGrid m p))
    (∑ p ∈ P_low, termLGrid m p)
  have h4 := abs_add_le
    (∑ p ∈ P_out, termGGrid m p)
    ((4 / Real.sqrt (2 * Real.pi)) *
      (∑ r ∈ Finset.Iic (m / 2),
        thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          (2 / Real.sqrt (m : ℝ))) - ∑ p ∈ P, termGGrid m p)
  linarith only [h1, h2, h3, h4, h_near_bound, h_low_bound, h_far_bound, h_Gout_bound, hG_split]

private lemma riemann_thetaOddNegDeriv_tendsto_one :
    Filter.Tendsto
      (fun m : ℕ ↦
        (4 / Real.sqrt (2 * Real.pi)) *
          (∑ r ∈ Finset.Iic (m / 2),
            thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
              (2 / Real.sqrt (m : ℝ))))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Mnat, hMnat⟩ := exists_nat_gt (max 2 (3000 / ε))
  set M : ℝ := (Mnat : ℝ)
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hMnat.le
  have hM_big : 3000 / ε < M := lt_of_le_of_lt (le_max_right _ _) hMnat
  have hsqrt_inf : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_zero : Filter.Tendsto (fun m : ℕ ↦ 4 * Real.exp (-Real.pi ^ 2 * (m : ℝ) / 18))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ -Real.pi ^ 2 * (m : ℝ) / 18)
        Filter.atTop Filter.atBot := by
      have hneg : -Real.pi ^ 2 / 18 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by norm_num)
      have hmul : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * (-Real.pi ^ 2 / 18))
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.atTop_mul_const_of_neg hneg tendsto_natCast_atTop_atTop
      refine hmul.congr fun m ↦ by ring
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 4
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (hsqrt_inf.eventually (Filter.eventually_gt_atTop (max (M + 2) (16 * 24576 * (M + 1) / ε))))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp
    (hexp_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 16)))
  refine ⟨max 16 (max N1 N2), fun m hm ↦ ?_⟩
  have hm16 : 16 ≤ m := le_trans (le_max_left _ _) hm
  have hmN1 : N1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmN2 : N2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hs1 := hN1 m hmN1
  have hs_geM : M + 2 ≤ Real.sqrt (m : ℝ) := le_trans (le_max_left _ _) hs1.le
  have hs_big : 16 * 24576 * (M + 1) / ε < Real.sqrt (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hs1
  have hrb := abs_riemann_thetaOddNegDeriv_sub_le hm16 hM2 hs_geM
  have h4_eq : (4 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) / 4) = 1 := by
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have hcoef_le : 4 / Real.sqrt (2 * Real.pi) ≤ 4 := by
    have : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    exact div_le_self (by norm_num) this
  have hterm1 : 24576 * (M + 1) / Real.sqrt (m : ℝ) < ε / 16 := by
    rw [div_lt_iff₀ (by positivity)] at hs_big ⊢; linarith
  have hterm2 : 4 * Real.exp (-Real.pi ^ 2 * (m : ℝ) / 18) < ε / 16 := hN2 m hmN2
  have hterm3 : 90 * Real.exp (-M ^ 2 / 4) < ε / 16 := by
    have hexp_le : Real.exp (-M ^ 2 / 4) ≤ 1 / (M ^ 2 / 4 + 1) := by
      have he := Real.add_one_le_exp (M ^ 2 / 4)
      rw [show -M ^ 2 / 4 = -(M ^ 2 / 4) by ring, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by positivity) (by rw [one_div, inv_inv]; linarith)
    have hM_sq : 2 * M ≤ M ^ 2 := by nlinarith
    have h1 : 90 * Real.exp (-M ^ 2 / 4) ≤ 180 / M := by
      calc 90 * Real.exp (-M ^ 2 / 4) ≤ 90 * (1 / (M ^ 2 / 4 + 1)) := by gcongr
        _ ≤ 90 * (1 / (M / 2)) := by gcongr; linarith
        _ = 180 / M := by ring
    have h2 : 180 / M < ε / 16 := by
      have hM_mul : 3000 < ε * M := by rw [div_lt_iff₀ hε] at hM_big; linarith only [hM_big]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < M)]
      linarith only [hM_mul]
    linarith only [h1, h2]
  rw [Real.dist_eq, ← h4_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have hsum_err : |∑ r ∈ Finset.Iic (m / 2),
        thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          (2 / Real.sqrt (m : ℝ)) - Real.sqrt (2 * Real.pi) / 4| < 3 * (ε / 16) := by
    linarith only [hrb, hterm1, hterm2, hterm3]
  calc (4 / Real.sqrt (2 * Real.pi)) *
        |∑ r ∈ Finset.Iic (m / 2),
          thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
            (2 / Real.sqrt (m : ℝ)) - Real.sqrt (2 * Real.pi) / 4|
      ≤ 4 * (3 * (ε / 16)) := mul_le_mul hcoef_le hsum_err.le (abs_nonneg _) (by norm_num)
    _ < ε := by linarith only [hε]

private lemma err_term1_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ ↦ ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m)
      Filter.atTop (nhds 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h1' : Filter.Tendsto (fun m : ℕ ↦ 6 * ((m : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using h1.const_mul 6
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) h1'
  rcases eq_or_ne m 0 with rfl | hm0
  · norm_num
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
    have hpoly : ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 2) ≤ 6 * (m : ℝ) ^ 3 := by
      calc ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 2)
          ≤ (2 * (m : ℝ)) * (m : ℝ) * (3 * (m : ℝ)) := by gcongr <;> linarith only [hm1]
        _ = 6 * (m : ℝ) ^ 3 := by ring
    calc ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m
        ≤ (6 * (m : ℝ) ^ 3) * (1 / 2 : ℝ) ^ m := by gcongr
      _ = 6 * ((m : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m) := by ring

private lemma err_term2_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ ↦
        80 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * Real.exp (-((fifthIterSqrt m : ℝ) ^ 2) / 32))
      Filter.atTop (nhds 0) := by
  have hw_inf := tendsto_fifthIterSqrt
  have hpoly_exp : Filter.Tendsto
      (fun w : ℕ ↦ ((w : ℝ) ^ 97) * Real.exp (-1 / 32 : ℝ) ^ w)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 97 (by positivity)
      (Real.exp_lt_one_iff.mpr (by norm_num))
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_
    (by simpa using (hpoly_exp.comp hw_inf).const_mul (1440 * 2 ^ 97))
  filter_upwards [hw_inf.eventually (Filter.eventually_ge_atTop 1)] with m hw1N
  set w := fifthIterSqrt m
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1N
  have hm_lt : (m : ℝ) ≤ ((w : ℝ) + 1) ^ 32 := by
    exact_mod_cast (lt_fifthIterSqrt_add_one_pow32 m).le
  have hpoly_le : 80 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 ≤ 1440 * ((w : ℝ) + 1) ^ 97 := by
    have h1 : 1 ≤ ((w : ℝ) + 1) ^ 32 := one_le_pow₀ (by linarith only [hw1])
    have h96 : ((w : ℝ) + 1) ^ 96 ≤ ((w : ℝ) + 1) ^ 97 :=
      pow_le_pow_right₀ (by linarith only [hw1]) (by decide)
    calc 80 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2
        ≤ 80 * (2 * ((w : ℝ) + 1) ^ 32) * (3 * ((w : ℝ) + 1) ^ 32) ^ 2 := by
          gcongr <;> linarith only [hm_lt, h1]
      _ = 1440 * ((w : ℝ) + 1) ^ 96 := by ring
      _ ≤ 1440 * ((w : ℝ) + 1) ^ 97 := by gcongr
  have hw1_le : ((w : ℝ) + 1) ^ 97 ≤ 2 ^ 97 * (w : ℝ) ^ 97 := by
    calc ((w : ℝ) + 1) ^ 97 ≤ (2 * (w : ℝ)) ^ 97 := by gcongr; linarith only [hw1]
      _ = 2 ^ 97 * (w : ℝ) ^ 97 := mul_pow 2 (w : ℝ) 97
  have hexp_le : Real.exp (-((w : ℝ) ^ 2) / 32) ≤ (Real.exp (-1 / 32 : ℝ)) ^ w := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hw_sq_ge : (w : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith only [hw1]
    nlinarith only [hw_sq_ge]
  calc 80 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * Real.exp (-((w : ℝ) ^ 2) / 32)
      ≤ (1440 * (2 ^ 97 * (w : ℝ) ^ 97)) * (Real.exp (-1 / 32 : ℝ)) ^ w :=
        mul_le_mul (hpoly_le.trans (mul_le_mul_of_nonneg_left hw1_le (by norm_num)))
          hexp_le (Real.exp_pos _).le (by positivity)
    _ = 1440 * 2 ^ 97 * (((w : ℝ) ^ 97) * (Real.exp (-1 / 32 : ℝ)) ^ w) := by ring

private lemma err_term3_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ ↦
        640000 * ((fifthIterSqrt m : ℝ) + 1) ^ 26 * ((fifthIterSqrt m : ℝ) ^ 2 + 2) /
          (fifthIterSqrt m : ℝ) ^ 32)
      Filter.atTop (nhds 0) := by
  have hw_inf := tendsto_fifthIterSqrt
  have hbase : Filter.Tendsto (fun w : ℕ ↦ (640000 * 2 ^ 26 * 3 : ℝ) * (1 / (w : ℝ)) ^ 4)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4).const_mul _
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_ (hbase.comp hw_inf)
  filter_upwards [hw_inf.eventually (Filter.eventually_ge_atTop 2)] with m hw2
  set w := fifthIterSqrt m
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ge2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
  have h1 : ((w : ℝ) + 1) ^ 26 ≤ 2 ^ 26 * (w : ℝ) ^ 26 := by
    calc ((w : ℝ) + 1) ^ 26 ≤ (2 * (w : ℝ)) ^ 26 := by gcongr; linarith only [hw_ge2]
      _ = 2 ^ 26 * (w : ℝ) ^ 26 := mul_pow 2 (w : ℝ) 26
  have h2 : (w : ℝ) ^ 2 + 2 ≤ 3 * (w : ℝ) ^ 2 := by nlinarith only [hw_ge2]
  rw [div_le_iff₀ (by positivity)]
  calc 640000 * ((w : ℝ) + 1) ^ 26 * ((w : ℝ) ^ 2 + 2)
      ≤ 640000 * (2 ^ 26 * (w : ℝ) ^ 26) * (3 * (w : ℝ) ^ 2) := by gcongr
    _ = (640000 * 2 ^ 26 * 3) * (w : ℝ) ^ 28 := by ring
    _ = (640000 * 2 ^ 26 * 3) * (1 / (w : ℝ)) ^ 4 * (w : ℝ) ^ 32 := by
        field_simp [hw_pos.ne']

private lemma err_term4_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ ↦ 2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) / (m : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog_div : Filter.Tendsto
      (fun m : ℕ ↦ (1 + Real.log ((m : ℝ) + 2)) / Real.sqrt (m : ℝ))
      Filter.atTop (nhds 0) := by
    have hroot4 : Filter.Tendsto (fun m : ℕ ↦ 10 * (1 / Real.sqrt (Real.sqrt (m : ℝ))))
        Filter.atTop (nhds 0) := by
      have hs := Real.tendsto_sqrt_atTop.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [one_div] using (tendsto_inv_atTop_zero.comp hs).const_mul (10 : ℝ)
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun m ↦ div_nonneg
        (add_nonneg zero_le_one (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])))
        (Real.sqrt_nonneg _)) ?_ hroot4
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hs4_pos : 0 < Real.sqrt (Real.sqrt (m : ℝ)) := Real.sqrt_pos.mpr hs_pos
    have hs4_ge1 : 1 ≤ Real.sqrt (Real.sqrt (m : ℝ)) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hm1)
    have hlog_le := log_le_four_fourth_root (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2)
    have hm2_le : Real.sqrt (Real.sqrt ((m : ℝ) + 2)) ≤ 2 * Real.sqrt (Real.sqrt (m : ℝ)) := by
      have hsq : Real.sqrt ((m : ℝ) + 2) ≤ 2 * Real.sqrt (m : ℝ) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith only [Real.sq_sqrt hm_pos.le, hm_ge2]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc Real.sqrt ((m : ℝ) + 2) ≤ 2 * Real.sqrt (m : ℝ) := hsq
        _ ≤ 4 * Real.sqrt (m : ℝ) := by linarith only [hs_pos]
        _ = 4 * Real.sqrt (Real.sqrt (m : ℝ)) ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
        _ = (2 * Real.sqrt (Real.sqrt (m : ℝ))) ^ 2 := by ring
    have hs_eq : Real.sqrt (m : ℝ) = Real.sqrt (Real.sqrt (m : ℝ)) ^ 2 :=
      (Real.sq_sqrt hs_pos.le).symm
    rw [div_le_iff₀ hs_pos]
    calc 1 + Real.log ((m : ℝ) + 2)
        ≤ 1 + 4 * (2 * Real.sqrt (Real.sqrt (m : ℝ))) := by linarith only [hlog_le, hm2_le]
      _ ≤ 10 * Real.sqrt (Real.sqrt (m : ℝ)) := by linarith only [hs4_ge1]
      _ = 10 * (1 / Real.sqrt (Real.sqrt (m : ℝ))) *
            (Real.sqrt (Real.sqrt (m : ℝ)) ^ 2) := by
          field_simp [hs4_pos.ne']
      _ = 10 * (1 / Real.sqrt (Real.sqrt (m : ℝ))) * Real.sqrt (m : ℝ) := by rw [← hs_eq]
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun m ↦ div_nonneg
      (mul_nonneg (by positivity)
        (add_nonneg zero_le_one (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))))
      (Nat.cast_nonneg _)) ?_
    (by simpa using hlog_div.const_mul (2000 * 1024 * 144))
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have heq : 2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) / (m : ℝ) =
      (2000 * 1024 * 144) * ((1 + Real.log ((m : ℝ) + 2)) / Real.sqrt (m : ℝ)) := by
    rw [mul_div_assoc', div_eq_div_iff hm_pos.ne' hs_pos.ne']
    calc 2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) *
          Real.sqrt (m : ℝ)
        = 2000 * 1024 * 144 * (1 + Real.log ((m : ℝ) + 2)) *
            (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
      _ = 2000 * 1024 * 144 * (1 + Real.log ((m : ℝ) + 2)) * (m : ℝ) := by rw [hs_sq]
  rw [heq]

private lemma err_term5_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ ↦ 256 * ((m : ℝ) + 1) * Real.exp (-((fifthIterSqrt m : ℝ) ^ 2) / 32))
      Filter.atTop (nhds 0) := by
  have hw_inf := tendsto_fifthIterSqrt
  have hpoly_exp : Filter.Tendsto
      (fun w : ℕ ↦ ((w : ℝ) ^ 33) * Real.exp (-1 / 32 : ℝ) ^ w)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 33 (by positivity)
      (Real.exp_lt_one_iff.mpr (by norm_num))
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_
    (by simpa using (hpoly_exp.comp hw_inf).const_mul (512 * 2 ^ 33))
  filter_upwards [hw_inf.eventually (Filter.eventually_ge_atTop 1)] with m hw1N
  set w := fifthIterSqrt m
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1N
  have hm_lt : (m : ℝ) ≤ ((w : ℝ) + 1) ^ 32 := by
    exact_mod_cast (lt_fifthIterSqrt_add_one_pow32 m).le
  have hpoly_le : 256 * ((m : ℝ) + 1) ≤ 512 * ((w : ℝ) + 1) ^ 33 := by
    have h1 : 1 ≤ ((w : ℝ) + 1) ^ 32 := one_le_pow₀ (by linarith only [hw1])
    have h32 : ((w : ℝ) + 1) ^ 32 ≤ ((w : ℝ) + 1) ^ 33 :=
      pow_le_pow_right₀ (by linarith only [hw1]) (by decide)
    nlinarith only [hm_lt, h1, h32]
  have hw1_le : ((w : ℝ) + 1) ^ 33 ≤ 2 ^ 33 * (w : ℝ) ^ 33 := by
    calc ((w : ℝ) + 1) ^ 33 ≤ (2 * (w : ℝ)) ^ 33 := by gcongr; linarith only [hw1]
      _ = 2 ^ 33 * (w : ℝ) ^ 33 := mul_pow 2 (w : ℝ) 33
  have hexp_le : Real.exp (-((w : ℝ) ^ 2) / 32) ≤ (Real.exp (-1 / 32 : ℝ)) ^ w := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hw_sq_ge : (w : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith only [hw1]
    nlinarith only [hw_sq_ge]
  calc 256 * ((m : ℝ) + 1) * Real.exp (-((w : ℝ) ^ 2) / 32)
      ≤ (512 * (2 ^ 33 * (w : ℝ) ^ 33)) * (Real.exp (-1 / 32 : ℝ)) ^ w :=
        mul_le_mul (hpoly_le.trans (mul_le_mul_of_nonneg_left hw1_le (by norm_num)))
          hexp_le (Real.exp_pos _).le (by positivity)
    _ = 512 * 2 ^ 33 * (((w : ℝ) ^ 33) * (Real.exp (-1 / 32 : ℝ)) ^ w) := by ring

private lemma sum_secondDiff_weighted_tendsto_one :
    Filter.Tendsto
      (fun m : ℕ ↦
        ∑ r ∈ Finset.Iic (m / 2),
          (m : ℝ) * (∑ j ∈ Finset.range (m + 2),
            (Δ2Choose m ((r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ)) : ℝ)) *
            (1 / 2 : ℝ) ^ m)
      Filter.atTop (nhds 1) := by
  have hsum_err := (((err_term1_tendsto_zero.add err_term2_tendsto_zero).add
    err_term3_tendsto_zero).add err_term4_tendsto_zero).add err_term5_tendsto_zero
  simp only [add_zero] at hsum_err
  have hdiff_zero : Filter.Tendsto
      (fun m : ℕ ↦
        (∑ r ∈ Finset.Iic (m / 2),
          (m : ℝ) * (∑ j ∈ Finset.range (m + 2),
            (Δ2Choose m ((r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ)) : ℝ)) *
            (1 / 2 : ℝ) ^ m) -
        (4 / Real.sqrt (2 * Real.pi)) *
          (∑ r ∈ Finset.Iic (m / 2),
            thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
              (2 / Real.sqrt (m : ℝ))))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hsum_err
    filter_upwards [tendsto_fifthIterSqrt.eventually (Filter.eventually_ge_atTop 32)] with m hm32
    rw [Real.norm_eq_abs]
    exact lattice_secondDiff_sub_riemann_le hm32
  simpa using hdiff_zero.add riemann_thetaOddNegDeriv_tendsto_one

/-- Asymptotic strict interior excursion probability `t * ℙ(C₁(t)) → 1 / 4` as `t → ∞`
(equation `(3.1)`, `\label{eq: L}` of `arXiv:2310.16657v2`). -/
theorem tendsto_mul_prob_eventC1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) * P.real (eventC1 S t)) Filter.atTop (nhds (1 / 4)) := by
  have hshift : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * P.real (eventC1 S (m + 2)))
      Filter.atTop (nhds (1 / 4)) := by
    have hratio : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) / (m : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ 1 + 2 * (1 / (m : ℝ)))
          Filter.atTop (nhds (1 + 2 * 0)) :=
        tendsto_const_nhds.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hne]
    have hprod := (hratio.mul sum_secondDiff_weighted_tendsto_one).const_mul (1 / 4 : ℝ)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [prob_eventC1_eq_sum_boxWords (P := P) (S := S) m]
    have hsum_eq : (∑ r ∈ Finset.Iic (m / 2),
          ((boxWords m r (m - 2 * r)).card : ℝ) * (1 / 2 : ℝ) ^ m) =
        (∑ r ∈ Finset.Iic (m / 2),
          (m : ℝ) * (∑ j ∈ Finset.range (m + 2),
            (Δ2Choose m ((r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ)) : ℝ)) *
            (1 / 2 : ℝ) ^ m) / (m : ℝ) := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun r hr ↦ ?_
      have hcardR : ((boxWords m r (m - 2 * r)).card : ℝ) =
          ∑ j ∈ Finset.range (m + 2),
            (Δ2Choose m ((r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ)) : ℝ) := by
        exact_mod_cast card_boxWords_eq_sum_secondDiff m r (mem_Iic.mp hr)
      rw [hcardR, mul_assoc, mul_comm (m : ℝ), mul_div_cancel_right₀ _ hne]
    rw [hsum_eq]
    ring
  rw [Metric.tendsto_atTop] at hshift ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hshift ε hε
  refine ⟨N + 2, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  exact hN m (by omega)

end BridgeLimit

end Papers.arxiv_2310_16657
