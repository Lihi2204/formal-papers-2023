module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09512.Defs
public import Papers.arxiv_2302_09512.SelfUnsatCond
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2302_09512.Moments
import Papers.arxiv_2302_09512.SecondMoment
import Papers.arxiv_2302_09512.SelfUnsatBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range-A Conditional Variance Bound for Lemma 2.4 (`arXiv:2302.09512v9`)

## Main results

* `cond_rangeA_var_le`: Range-A variance excess `≤ 1 / (64 * n^2)` across all `ModelRBParams`
  and all domain sequences `d_n ≥ n^α`.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-- Shared `(1 + p/(1-p) * C(S', k)/C(n-1, k))^h0` exponential bound on `S' ≤ ε₁ (n - 1)`. -/
private theorem rangeA_hh0_exp (P : ModelRBParams) {ε₁ p_n : ℝ} {n d h0 m_n S' : ℕ}
    (hε₁_pos : 0 < ε₁)
    (hε₁_small : 4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) ≤ 1 / 40)
    (hn2 : 2 ≤ n) (hkn : P.k ≤ n - 1) (hSn1 : S' ≤ n - 1)
    (hS_eps : (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))
    (hld_pos : 0 < Real.log (d : ℝ)) (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hpn_u : p_n / (1 - p_n) ≤ P.p / (1 - P.p) + 1)
    (hh0_le : h0 ≤ m_n)
    (hmn_le : (m_n : ℝ) ≤ (rCr P.p + 1) * ((n : ℝ) * Real.log (d : ℝ))) :
    (1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
      Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) := by
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hp0 : 0 < P.p := P.hp0
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hq0_le : (Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ) ≤
      ((S' : ℝ) / ((n - 1 : ℕ) : ℝ)) * ε₁ ^ (P.k - 1) := by
    have h1 := choose_div_choose_le_pow hkn hSn1 (by have := P.hk; omega)
    have h2 : (S' : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ ε₁ := (div_le_iff₀ hn1_pos).mpr hS_eps
    refine h1.trans ?_
    conv_lhs => rw [show P.k = 1 + (P.k - 1) by have := P.hk; omega, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 (P.k - 1)) (by positivity)
  have hbase : 1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)) ≤
      Real.exp (p_n / (1 - p_n) * (((S' : ℝ) / ((n - 1 : ℕ) : ℝ)) * ε₁ ^ (P.k - 1))) := by
    have hexp := Real.add_one_le_exp
      (p_n / (1 - p_n) * (((S' : ℝ) / ((n - 1 : ℕ) : ℝ)) * ε₁ ^ (P.k - 1)))
    have hmul := mul_le_mul_of_nonneg_left hq0_le hpn_nn
    linarith
  calc _ ≤ (Real.exp (p_n / (1 - p_n) *
          (((S' : ℝ) / ((n - 1 : ℕ) : ℝ)) * ε₁ ^ (P.k - 1)))) ^ h0 :=
        pow_le_pow_left₀ (by positivity) hbase h0
    _ = Real.exp ((h0 : ℝ) * (p_n / (1 - p_n) *
          (((S' : ℝ) / ((n - 1 : ℕ) : ℝ)) * ε₁ ^ (P.k - 1)))) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have hh0_r : (h0 : ℝ) ≤ (m_n : ℝ) := by exact_mod_cast hh0_le
        have hn_ratio : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hn1_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have h1 : (h0 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 * (rCr P.p + 1) * Real.log (d : ℝ) := by
          have ha : (h0 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤
              ((rCr P.p + 1) * ((n : ℝ) * Real.log (d : ℝ))) / ((n - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hh0_r.trans hmn_le) hn1_pos.le
          have hb : ((rCr P.p + 1) * ((n : ℝ) * Real.log (d : ℝ))) / ((n - 1 : ℕ) : ℝ) =
              (rCr P.p + 1) * Real.log (d : ℝ) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by ring
          rw [hb] at ha
          have := mul_le_mul_of_nonneg_left hn_ratio
            (show 0 ≤ (rCr P.p + 1) * Real.log (d : ℝ) by positivity)
          linarith
        have h2 : ((h0 : ℝ) / ((n - 1 : ℕ) : ℝ)) * (p_n / (1 - p_n)) * ε₁ ^ (P.k - 1) ≤
            (1 / 40 : ℝ) * Real.log (d : ℝ) := by
          have ha := mul_le_mul_of_nonneg_right (mul_le_mul h1 hpn_u hpn_nn (by positivity))
            (show 0 ≤ ε₁ ^ (P.k - 1) by positivity)
          have hnn_c : 0 ≤ (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) := by positivity
          have hc : 2 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) ≤ 1 / 40 := by
            linarith
          have hmul := mul_le_mul_of_nonneg_right hc hld_pos.le
          have hrew : 2 * (rCr P.p + 1) * Real.log (d : ℝ) * (P.p / (1 - P.p) + 1) *
              ε₁ ^ (P.k - 1) =
              2 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) * Real.log (d : ℝ) := by
            ring
          linarith
        have hEq : (h0 : ℝ) * (p_n / (1 - p_n) *
            (((S' : ℝ) / ((n - 1 : ℕ) : ℝ)) * ε₁ ^ (P.k - 1))) =
            (S' : ℝ) * (((h0 : ℝ) / ((n - 1 : ℕ) : ℝ)) * (p_n / (1 - p_n)) * ε₁ ^ (P.k - 1)) := by
          ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg S')

/-- Shared `(1 + p/(1-p) * C(S', k-1)/C(n-1, k-1))^h1` exponential bound. -/
private theorem rangeA_hh1_exp (P : ModelRBParams) {p_n : ℝ} {n d h1 S' : ℕ}
    (hkn : P.k ≤ n - 1) (hSn1 : S' ≤ n - 1)
    (hld_pos : 0 < Real.log (d : ℝ)) (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hpn_u : p_n / (1 - p_n) ≤ P.p / (1 - P.p) + 1)
    (hh1_le : (h1 : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hn_1 : (81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1) /
      ((n - 1 : ℕ) : ℝ) ≤ 1 / 40) :
    (1 + p_n / (1 - p_n) *
      ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
      Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) := by
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hp0 : 0 < P.p := P.hp0
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by have := P.hk; omega)
  have hq1_le : (Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ) ≤
      (S' : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    have h1 := choose_div_choose_le_pow (by omega : P.k - 1 ≤ n - 1) hSn1 (by have := P.hk; omega)
    have hle1 : (S' : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hn1_pos).mpr (by exact_mod_cast hSn1)
    refine h1.trans ?_
    conv_rhs => rw [← pow_one ((S' : ℝ) / ((n - 1 : ℕ) : ℝ))]
    exact pow_le_pow_of_le_one (by positivity) hle1 (by have := P.hk; omega)
  have hbase : 1 + p_n / (1 - p_n) * ((Nat.choose S' (P.k - 1) : ℝ) /
      (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      Real.exp (p_n / (1 - p_n) * ((S' : ℝ) / ((n - 1 : ℕ) : ℝ))) := by
    have hexp := Real.add_one_le_exp (p_n / (1 - p_n) * ((S' : ℝ) / ((n - 1 : ℕ) : ℝ)))
    have hmul := mul_le_mul_of_nonneg_left hq1_le hpn_nn
    linarith
  calc _ ≤ (Real.exp (p_n / (1 - p_n) * ((S' : ℝ) / ((n - 1 : ℕ) : ℝ)))) ^ h1 :=
        pow_le_pow_left₀ (by positivity) hbase h1
    _ = Real.exp ((h1 : ℝ) * (p_n / (1 - p_n) * ((S' : ℝ) / ((n - 1 : ℕ) : ℝ)))) := by
        rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h1' : (h1 : ℝ) * (p_n / (1 - p_n)) / ((n - 1 : ℕ) : ℝ) ≤
            (1 / 40 : ℝ) * Real.log (d : ℝ) := by
          have ha := div_le_div_of_nonneg_right
            (mul_le_mul hh1_le hpn_u hpn_nn (by positivity)) hn1_pos.le
          have hb : (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
              (P.p / (1 - P.p) + 1) / ((n - 1 : ℕ) : ℝ) =
              ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1) / ((n - 1 : ℕ) : ℝ)) *
                Real.log (d : ℝ) := by ring
          rw [hb] at ha
          exact ha.trans (mul_le_mul_of_nonneg_right hn_1 hld_pos.le)
        have hEq : (h1 : ℝ) * (p_n / (1 - p_n) * ((S' : ℝ) / ((n - 1 : ℕ) : ℝ))) =
            (S' : ℝ) * ((h1 : ℝ) * (p_n / (1 - p_n)) / ((n - 1 : ℕ) : ℝ)) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg S')

/-- Shared slow-regime (`log d < 2 log n`) subrange A1 bound for `h0 * q₀ + h1 * q₁`. -/
private theorem rangeA_hslow_small (P : ModelRBParams) {p_n : ℝ} {n d h0 h1 m_n S' : ℕ}
    (hn4 : 4 ≤ n) (hkn : P.k ≤ n - 1) (hSn1 : S' ≤ n - 1)
    (hS_sq : (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (hld : P.α * Real.log (n : ℝ) ≤ Real.log (d : ℝ))
    (hld_lt : Real.log (d : ℝ) < 2 * Real.log (n : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n)) (hpn_u : p_n / (1 - p_n) ≤ P.p / (1 - P.p) + 1)
    (hh0_le : h0 ≤ m_n)
    (hmn_le : (m_n : ℝ) ≤ (rCr P.p + 1) * ((n : ℝ) * Real.log (d : ℝ)))
    (hh1_le : (h1 : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hn_A1 : (16 : ℝ) * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (n : ℝ) * Real.log (n : ℝ) *
      ((2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ))) ≤ 1 / (256 * (n : ℝ) ^ 2)) :
    (h0 : ℝ) * (p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) +
      (h1 : ℝ) * (p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      1 / (256 * (n : ℝ) ^ 2) := by
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hp0 : 0 < P.p := P.hp0
  have hα_pos : 0 < P.α := P.alpha_pos
  have hαk_gt : 300 < P.α * (P.k : ℝ) := P.alpha_mul_k_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hld_pos : 0 < Real.log (d : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hld
  have hα_lt2 : P.α < 2 := by
    have : P.α * Real.log (n : ℝ) < 2 * Real.log (n : ℝ) := lt_of_le_of_lt hld hld_lt
    nlinarith
  have hk_ge151 : 151 ≤ P.k := by
    have hmul : P.α * (P.k : ℝ) ≤ 2 * (P.k : ℝ) :=
      mul_le_mul_of_nonneg_right hα_lt2.le P.k_pos.le
    have h150 : (150 : ℝ) < (P.k : ℝ) := by linarith
    have : 150 < P.k := by exact_mod_cast h150
    omega
  have hq_pow : (Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ) ≤
        (2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ)) ∧
      (Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ) ≤
        (2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ)) := by
    have hSn_le : (S' : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hnm1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      have h1 : (S' : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / ((n : ℝ) / 2) :=
        (div_le_div_of_nonneg_right hS_sq hn1_pos.le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by positivity) hnm1_ge)
      refine h1.trans_eq ?_
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_eq_mul_inv,
        show (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ by
          rw [show (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) from (Real.rpow_neg_one _).symm,
            ← Real.rpow_add hn_pos]; norm_num]
    have h150 : (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (150 : ℕ) =
        (2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 150, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hle1 : (S' : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hn1_pos).mpr (by exact_mod_cast hSn1)
    constructor
    · exact (choose_div_choose_le_pow hkn hSn1 (by have := P.hk; omega)).trans
        ((pow_le_pow_of_le_one (by positivity) hle1 (by omega : 150 ≤ P.k)).trans
          ((pow_le_pow_left₀ (by positivity) hSn_le 150).trans_eq h150))
    · exact (choose_div_choose_le_pow (by omega : P.k - 1 ≤ n - 1) hSn1 (by omega)).trans
        ((pow_le_pow_of_le_one (by positivity) hle1 (by omega : 150 ≤ P.k - 1)).trans
          ((pow_le_pow_left₀ (by positivity) hSn_le 150).trans_eq h150))
  have hmn_2 : (m_n : ℝ) ≤ 2 * (rCr P.p + 1) * (n : ℝ) * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hld_lt.le (show 0 ≤ (rCr P.p + 1) * (n : ℝ) by positivity)
    linarith
  have hh1_2 : (h1 : ℝ) ≤ 2 * (rCr P.p + 1) * (n : ℝ) * Real.log (n : ℝ) := by
    have hkn_r : (P.k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : P.k ≤ n)
    have ha : (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) ≤
        (rCr P.p + 1) * (n : ℝ) * Real.log (d : ℝ) := by
      have h1 : rCr P.p * (P.k : ℝ) ≤ (rCr P.p + 1) * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hkn_r hrcr_pos.le
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hld_pos.le
      have h3 : (0 : ℝ) ≤ rCr P.p * (P.k : ℝ) * Real.log (d : ℝ) := by positivity
      linarith
    have hb := mul_le_mul_of_nonneg_left hld_lt.le
      (show 0 ≤ (rCr P.p + 1) * (n : ℝ) by positivity)
    linarith
  have hsum_m : ((h0 : ℝ) + (h1 : ℝ)) * (p_n / (1 - p_n)) ≤
      4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (n : ℝ) * Real.log (n : ℝ) := by
    have hh0_r : (h0 : ℝ) ≤ (m_n : ℝ) := by exact_mod_cast hh0_le
    have h1 : (h0 : ℝ) + (h1 : ℝ) ≤ 4 * (rCr P.p + 1) * (n : ℝ) * Real.log (n : ℝ) := by linarith
    have := mul_le_mul h1 hpn_u hpn_nn (by positivity)
    linarith
  calc _ ≤ ((h0 : ℝ) + (h1 : ℝ)) * (p_n / (1 - p_n)) *
          ((2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ))) := by
        have ha := mul_le_mul_of_nonneg_left hq_pow.1 hpn_nn
        have hb := mul_le_mul_of_nonneg_left hq_pow.2 hpn_nn
        have ht1 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg h0)
        have ht2 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg h1)
        linarith
    _ ≤ (4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (n : ℝ) * Real.log (n : ℝ)) *
          ((2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ))) :=
        mul_le_mul_of_nonneg_right hsum_m (by positivity)
    _ ≤ 1 / (256 * (n : ℝ) ^ 2) := by
        have hnn : 0 ≤ (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (n : ℝ) * Real.log (n : ℝ) *
            ((2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ))) := by positivity
        linarith

/-- Fast-regime (`2 log n ≤ log d`) Range-A variance bound. -/
private theorem rangeA_var_fast (P : ModelRBParams) {ε₁ p_n : ℝ} {n d h0 h1 : ℕ}
    (hn4 : 4 ≤ n) (hd_ge1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ))
    (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ))
    (hln_pos : 0 < Real.log (n : ℝ))
    (hfast : 2 * Real.log (n : ℝ) ≤ Real.log (d : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hn_ln : (1 : ℝ) / Real.log (n : ℝ) ≤ 1 / 16)
    (hd_q4 : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hd_k4 : (4 : ℝ) * (d : ℝ) ^ (-(1 / 4 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2))
    (hh0_exp : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ) →
      (1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))))
    (hh1_exp : ∀ S' : ℕ, S' ≤ n - 1 →
      (1 + p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ)))) :
    ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
      (condTEq n d P.k h0 h1 p_n S' + condTNe n d P.k h0 p_n S' -
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S') ≤ 1 / (64 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ S' ∈ (Finset.Icc P.k (n - 1)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
      condTEq n d P.k h0 h1 p_n S' + condTNe n d P.k h0 p_n S' -
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S' ≤
      2 * ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_Icc] at hS'
    have hS1 : 1 ≤ S' := by have := P.hk; omega
    have hS_pos : (0 : ℝ) < (S' : ℝ) := by exact_mod_cast hS1
    have hB_nn : 0 ≤ (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' := by positivity
    have hch_d : (Nat.choose (n - 1) S' : ℝ) * (1 / (d : ℝ)) ^ S' ≤
        Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) := by
      have h1 : (Nat.choose (n - 1) S' : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (S' : ℝ)) ^ S' := by
        calc (Nat.choose (n - 1) S' : ℝ)
            ≤ (Real.exp 1 * ((n - 1 : ℕ) : ℝ) / (S' : ℝ)) ^ S' := choose_le_exp_div_pow hS1
          _ ≤ (Real.exp 1 * (n : ℝ) / (S' : ℝ)) ^ S' :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (Real.exp_pos 1).le)
                hS_pos.le) S'
      have h2 : (Nat.choose (n - 1) S' : ℝ) * (1 / (d : ℝ)) ^ S' ≤
          (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ S' := by
        calc _ ≤ (Real.exp 1 * (n : ℝ) / (S' : ℝ)) ^ S' * (1 / (d : ℝ)) ^ S' :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (Real.exp 1 * (n : ℝ) / (S' : ℝ) * (1 / (d : ℝ))) ^ S' := by rw [mul_pow]
          _ ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ S' := by
              refine pow_le_pow_left₀ (by positivity) ?_ S'
              have hdiv : 1 / (S' : ℝ) ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast hS1)
              rw [show Real.exp 1 * (n : ℝ) / (S' : ℝ) * (1 / (d : ℝ)) =
                (Real.exp 1 * (n : ℝ) / (d : ℝ)) * (1 / (S' : ℝ)) by ring]
              exact mul_le_of_le_one_right
                (div_nonneg (mul_nonneg (Real.exp_pos 1).le hn_pos.le) hd_pos.le) hdiv
      refine h2.trans_eq ?_
      rw [← Real.exp_log (by positivity : 0 < Real.exp 1 * (n : ℝ) / (d : ℝ)),
        ← Real.exp_nat_mul, Real.log_div (mul_pos (Real.exp_pos 1) hn_pos).ne' hd_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
    have h1d_le1 : (1 - 1 / (d : ℝ)) ^ (n - 1 - S') ≤ 1 :=
      pow_le_one₀ h1md_nn (by linarith [div_pos zero_lt_one hd_pos])
    have hB_le : (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' ≤
        Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) := by
      have h1 : (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S' ≤ (Nat.choose (n - 1) S' : ℝ) * (1 / (d : ℝ)) ^ S' := by
        have hstep := mul_le_of_le_one_right (Nat.cast_nonneg (Nat.choose (n - 1) S')) h1d_le1
        exact mul_le_mul_of_nonneg_right hstep (by positivity)
      exact h1.trans hch_d
    have hExp_le : 1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
        (1 / 40 : ℝ) * Real.log (d : ℝ) + (1 / 40 : ℝ) * Real.log (d : ℝ) ≤
        -(1 / 4 : ℝ) * Real.log (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 / 16 : ℝ) * Real.log (n : ℝ) := (div_le_iff₀ hln_pos).mp hn_ln
      linarith
    have hTNe : condTNe n d P.k h0 p_n S' ≤ ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
      simp only [condTNe_eq]
      have h1 : (1 - 1 / (d : ℝ)) ≤ 1 := by linarith [div_pos zero_lt_one hd_pos]
      have h2 := hh0_exp S' hS'.1.2 hS'.2
      have h3 : (1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' ≤
          Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) := by
        calc _ = (1 - 1 / (d : ℝ)) * ((Nat.choose (n - 1) S' : ℝ) *
              (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S') := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 hB_nn
          _ = _ := one_mul _
          _ ≤ _ := hB_le
      calc _ ≤ Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) *
            Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
          mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((S' : ℝ) * (-(1 / 4 : ℝ) * Real.log (d : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hS_pos.le)
        _ = ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
            rw [Real.rpow_def_of_pos hd_pos, ← Real.exp_nat_mul]; congr 1; ring
    have hTEq : condTEq n d P.k h0 h1 p_n S' ≤ ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
      simp only [condTEq_eq]
      have h1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd_ge1)
      have h2 := hh0_exp S' hS'.1.2 hS'.2
      have h3 := hh1_exp S' hS'.1.2
      have h4 : (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' ≤
          Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) := by
        calc _ = (1 / (d : ℝ)) * ((Nat.choose (n - 1) S' : ℝ) *
              (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S') := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 hB_nn
          _ = _ := one_mul _
          _ ≤ _ := hB_le
      have h5 : (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' *
          (1 + p_n / (1 - p_n) *
            ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
          Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ))) := by
        calc _ ≤ Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) *
              Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
            mul_le_mul h4 h2 (by positivity) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ))) *
            Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
          mul_le_mul h5 h3 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ) + (1 / 40 : ℝ) * Real.log (d : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((S' : ℝ) * (-(1 / 4 : ℝ) * Real.log (d : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hExp_le hS_pos.le)
        _ = ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
            rw [Real.rpow_def_of_pos hd_pos, ← Real.exp_nat_mul]; congr 1; ring
    linarith
  set r := (d : ℝ) ^ (-(1 / 4 : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hd_pos.le _
  have hr_lt1 : r < 1 := by linarith
  have hgeom : ∑ S' ∈ Finset.Icc P.k (n - 1), r ^ S' ≤ 2 * r ^ P.k := by
    have hshift : ∑ S' ∈ Finset.Icc P.k (n - 1), r ^ S' =
        r ^ P.k * ∑ j ∈ Finset.range (n - P.k), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S' _ => S' - P.k)
        (fun S' hS' => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hS'; omega))
        (fun S₁ hS₁ S₂ hS₂ h => by rw [Finset.mem_Icc] at hS₁ hS₂; omega)
        (fun j hj => ⟨j + P.k,
          Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
        (fun S' hS' => by
          rw [Finset.mem_Icc] at hS'
          rw [← pow_add, show P.k + (S' - P.k) = S' by omega])
    rw [hshift, geom_sum_eq (ne_of_lt hr_lt1)]
    have h1 : (r ^ (n - P.k) - 1) / (r - 1) = (1 - r ^ (n - P.k)) / (1 - r) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h1]
    have h2 : (1 - r ^ (n - P.k)) / (1 - r) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hr_nn (n - P.k)]
    have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hr_nn P.k)
    linarith
  have hrk : r ^ P.k = (d : ℝ) ^ (-(1 / 4 : ℝ) * (P.k : ℝ)) := by
    simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
  calc _ ≤ ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
          2 * r ^ S' := Finset.sum_le_sum hterm
    _ = 2 * ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
          r ^ S' := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ S' ∈ Finset.Icc P.k (n - 1), r ^ S' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => pow_nonneg hr_nn _)) (by norm_num)
    _ ≤ 4 * r ^ P.k := by linarith
    _ ≤ 1 / (64 * (n : ℝ) ^ 2) := by rw [hrk]; exact hd_k4

/-- Slow-regime subrange A1 (`S' ≤ n^(1/2)`) Range-A variance bound. -/
private theorem rangeA_var_slow_A1 (P : ModelRBParams) {ε₁ p_n : ℝ} {n d h0 h1 : ℕ}
    (hn4 : 4 ≤ n) (hd_pos : (0 : ℝ) < (d : ℝ)) (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hslow : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
      (h0 : ℝ) * (p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) +
      (h1 : ℝ) * (p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      1 / (256 * (n : ℝ) ^ 2)) :
    ∑ S' ∈ ((Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
        (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)),
      (condTEq n d P.k h0 h1 p_n S' + condTNe n d P.k h0 p_n S' -
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S') ≤ 1 / (128 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ S' ∈ ((Finset.Icc P.k (n - 1)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
      (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)),
      condTEq n d P.k h0 h1 p_n S' + condTNe n d P.k h0 p_n S' -
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S' ≤
      ((Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S') * (1 / (128 * (n : ℝ) ^ 2)) := by
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hS'
    set B := (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
      (1 / (d : ℝ)) ^ S'
    have hB_nn : 0 ≤ B := by positivity
    set H0 := (1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0
    set H1 := (1 + p_n / (1 - p_n) *
      ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1
    have hH1_ge1 : 1 ≤ H1 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hsum_eq : condTEq n d P.k h0 h1 p_n S' + condTNe n d P.k h0 p_n S' - B ≤
        B * (H0 * H1 - 1) := by
      have hstep0 : (1 / (d : ℝ)) * B * H0 * H1 + (1 - 1 / (d : ℝ)) * B * H0 ≤ B * (H0 * H1) := by
        have hH0_nn : 0 ≤ H0 := by positivity
        have hBH0 : 0 ≤ B * H0 := mul_nonneg hB_nn hH0_nn
        have hstep : (1 - 1 / (d : ℝ)) * (B * H0) ≤ (1 - 1 / (d : ℝ)) * (B * H0 * H1) := by
          have hstep1 := mul_le_mul_of_nonneg_left hH1_ge1 hBH0
          rw [mul_one] at hstep1
          exact mul_le_mul_of_nonneg_left hstep1 h1md_nn
        linarith
      have h2 : condTEq n d P.k h0 h1 p_n S' = (1 / (d : ℝ)) * B * H0 * H1 := by
        simp only [condTEq_eq, B, H0, H1]; ring
      have h3 : condTNe n d P.k h0 p_n S' = (1 - 1 / (d : ℝ)) * B * H0 := by
        simp only [condTNe_eq, B, H0]; ring
      linarith
    have hH01 : H0 * H1 - 1 ≤ 1 / (128 * (n : ℝ) ^ 2) := by
      set t := (h0 : ℝ) * (p_n / (1 - p_n) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) +
        (h1 : ℝ) * (p_n / (1 - p_n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)))
      have ht_le : t ≤ 1 / (256 * (n : ℝ) ^ 2) := hslow S' hS'.1.1.2 hS'.2
      have ht1 : t ≤ 1 := ht_le.trans (by
        rw [div_le_one (by positivity)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith)
      have hH01_exp : H0 * H1 ≤ Real.exp t := by
        have ha : H0 ≤ Real.exp ((h0 : ℝ) * (p_n / (1 - p_n) *
            ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)))) := by
          have hle := Real.add_one_le_exp
            (p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)))
          calc _ ≤ (Real.exp (p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) /
                (Nat.choose (n - 1) P.k : ℝ)))) ^ h0 :=
              pow_le_pow_left₀ (by positivity) (by linarith) h0
            _ = _ := by rw [← Real.exp_nat_mul]
        have hb : H1 ≤ Real.exp ((h1 : ℝ) * (p_n / (1 - p_n) *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)))) := by
          have hle := Real.add_one_le_exp (p_n / (1 - p_n) *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)))
          calc _ ≤ (Real.exp (p_n / (1 - p_n) * ((Nat.choose S' (P.k - 1) : ℝ) /
                (Nat.choose (n - 1) (P.k - 1) : ℝ)))) ^ h1 :=
              pow_le_pow_left₀ (by positivity) (by linarith) h1
            _ = _ := by rw [← Real.exp_nat_mul]
        calc H0 * H1 ≤ _ := mul_le_mul ha hb (by positivity) (Real.exp_pos _).le
          _ = Real.exp t := by rw [← Real.exp_add]
      have hexp := exp_sub_one_le_two_mul (by positivity) ht1
      have h2t : 2 * (1 / (256 * (n : ℝ) ^ 2)) = 1 / (128 * (n : ℝ) ^ 2) := by
        have h1 : 2 * (1 / (256 * (n : ℝ) ^ 2)) = (2 / 256) / (n : ℝ) ^ 2 := by ring
        have h2 : (1 : ℝ) / (128 * (n : ℝ) ^ 2) = (1 / 128) / (n : ℝ) ^ 2 := by ring
        rw [h1, h2]; norm_num
      linarith
    exact hsum_eq.trans (mul_le_mul_of_nonneg_left hH01 hB_nn)
  calc _ ≤ ∑ S' ∈ ((Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
        (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)),
        ((Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S') * (1 / (128 * (n : ℝ) ^ 2)) := Finset.sum_le_sum hterm
    _ = (∑ S' ∈ ((Finset.Icc P.k (n - 1)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
          (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)),
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S') * (1 / (128 * (n : ℝ) ^ 2)) := by rw [← Finset.sum_mul]
    _ ≤ (∑ S' ∈ Finset.range n,
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
            (1 / (d : ℝ)) ^ S') * (1 / (128 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (fun S' hS' => Finset.mem_range.mpr (by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS').1).1).2
            omega))
          (fun _ _ _ => by positivity)) (by positivity)
    _ = 1 / (128 * (n : ℝ) ^ 2) := by
        have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
        rw [hrange, sum_binom_prob_eq_one, one_mul]

/-- Slow-regime subrange A2 (`n^(1/2) < S' ≤ ε₁ (n - 1)`) Range-A variance bound. -/
private theorem rangeA_var_slow_A2 (P : ModelRBParams) {ε₁ p_n : ℝ} {n d h0 h1 : ℕ}
    (hn4 : 4 ≤ n) (hd_ge1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ)) (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ))
    (hln_pos : 0 < Real.log (n : ℝ)) (hld_pos : 0 < Real.log (d : ℝ))
    (hld : P.α * Real.log (n : ℝ) ≤ Real.log (d : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hn_ln : (1 : ℝ) / Real.log (n : ℝ) ≤ 1 / 16)
    (hn_q4 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hn_5 : (4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) ≤ 1 / (128 * (n : ℝ) ^ 2))
    (hk_ge151 : 151 ≤ P.k)
    (hh0_exp : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ) →
      (1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))))
    (hh1_exp : ∀ S' : ℕ, S' ≤ n - 1 →
      (1 + p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ)))) :
    ∑ S' ∈ ((Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
        (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ)),
      (condTEq n d P.k h0 h1 p_n S' + condTNe n d P.k h0 p_n S' -
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S') ≤ 1 / (128 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ S' ∈ ((Finset.Icc P.k (n - 1)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
      (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ)),
      condTEq n d P.k h0 h1 p_n S' + condTNe n d P.k h0 p_n S' -
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S' ≤
      2 * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hS'
    have hS1 : 1 ≤ S' := by omega
    have hS_pos : (0 : ℝ) < (S' : ℝ) := by exact_mod_cast hS1
    have hB_nn : 0 ≤ (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' := by positivity
    have hlogS : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (S' : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos (1 / 2)) hS'.2.le
      rwa [Real.log_rpow hn_pos] at h1
    have hch_d : (Nat.choose (n - 1) S' : ℝ) * (1 / (d : ℝ)) ^ S' ≤
        Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ))) := by
      have h1 : (Nat.choose (n - 1) S' : ℝ) * (1 / (d : ℝ)) ^ S' ≤
          (Real.exp 1 * (n : ℝ) / ((S' : ℝ) * (d : ℝ))) ^ S' := by
        calc _ ≤ (Real.exp 1 * ((n - 1 : ℕ) : ℝ) / (S' : ℝ)) ^ S' * (1 / (d : ℝ)) ^ S' :=
              mul_le_mul_of_nonneg_right (choose_le_exp_div_pow hS1) (by positivity)
          _ ≤ (Real.exp 1 * (n : ℝ) / (S' : ℝ)) ^ S' * (1 / (d : ℝ)) ^ S' :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast Nat.sub_le n 1) (Real.exp_pos 1).le) hS_pos.le) S')
                (by positivity)
          _ = (Real.exp 1 * (n : ℝ) / ((S' : ℝ) * (d : ℝ))) ^ S' := by
              rw [← mul_pow]; congr 1; ring
      refine h1.trans_eq ?_
      rw [← Real.exp_log (by positivity : 0 < Real.exp 1 * (n : ℝ) / ((S' : ℝ) * (d : ℝ))),
        ← Real.exp_nat_mul,
        Real.log_div (mul_pos (Real.exp_pos 1) hn_pos).ne' (mul_pos hS_pos hd_pos).ne',
        Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne',
        Real.log_mul hS_pos.ne' hd_pos.ne', Real.log_exp]
      congr 1; ring
    have hB_le : (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
        (1 / (d : ℝ)) ^ S' ≤
        Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ))) := by
      have h1d_le1 : (1 - 1 / (d : ℝ)) ^ (n - 1 - S') ≤ 1 :=
        pow_le_one₀ h1md_nn (by linarith [div_pos zero_lt_one hd_pos])
      have h1 : (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - 1 - S') *
          (1 / (d : ℝ)) ^ S' ≤ (Nat.choose (n - 1) S' : ℝ) * (1 / (d : ℝ)) ^ S' := by
        have hstep := mul_le_of_le_one_right (Nat.cast_nonneg (Nat.choose (n - 1) S')) h1d_le1
        exact mul_le_mul_of_nonneg_right hstep (by positivity)
      exact h1.trans hch_d
    have hExp_le : 1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ) +
        (1 / 40 : ℝ) * Real.log (d : ℝ) + (1 / 40 : ℝ) * Real.log (d : ℝ) ≤
        -(1 / 4 : ℝ) * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 / 16 : ℝ) * Real.log (n : ℝ) := (div_le_iff₀ hln_pos).mp hn_ln
      have hld_ge1 : Real.log (n : ℝ) ≤ Real.log (d : ℝ) := by
        have := mul_le_mul_of_nonneg_right P.hα1.le hln_pos.le
        linarith
      linarith
    have hTNe : condTNe n d P.k h0 p_n S' ≤ ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
      simp only [condTNe_eq]
      have h1 : (1 - 1 / (d : ℝ)) ≤ 1 := by linarith [div_pos zero_lt_one hd_pos]
      have h2 := hh0_exp S' hS'.1.1.2 hS'.1.2
      have h3 : (1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' ≤
          Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ))) := by
        calc _ = (1 - 1 / (d : ℝ)) * ((Nat.choose (n - 1) S' : ℝ) *
              (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S') := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 hB_nn
          _ = _ := one_mul _
          _ ≤ _ := hB_le
      calc _ ≤ Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ))) *
            Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
          mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((S' : ℝ) * (-(1 / 4 : ℝ) * Real.log (n : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hS_pos.le)
        _ = ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
            rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_nat_mul]; congr 1; ring
    have hTEq : condTEq n d P.k h0 h1 p_n S' ≤ ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
      simp only [condTEq_eq]
      have h1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd_ge1)
      have h2 := hh0_exp S' hS'.1.1.2 hS'.1.2
      have h3 := hh1_exp S' hS'.1.1.2
      have h4 : (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' ≤
          Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ))) := by
        calc _ = (1 / (d : ℝ)) * ((Nat.choose (n - 1) S' : ℝ) *
              (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S') := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 hB_nn
          _ = _ := one_mul _
          _ ≤ _ := hB_le
      have h5 : (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' *
          (1 + p_n / (1 - p_n) *
            ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
          Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ))) := by
        calc _ ≤ Real.exp ((S' : ℝ) *
                (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ))) *
              Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
            mul_le_mul h4 h2 (by positivity) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ))) *
            Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
          mul_le_mul h5 h3 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((S' : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S' : ℝ) - Real.log (d : ℝ) +
            (1 / 40 : ℝ) * Real.log (d : ℝ) + (1 / 40 : ℝ) * Real.log (d : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((S' : ℝ) * (-(1 / 4 : ℝ) * Real.log (n : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hExp_le hS_pos.le)
        _ = ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ S' := by
            rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_nat_mul]; congr 1; ring
    linarith
  set r := (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hn_pos.le _
  have hr_lt1 : r < 1 := by linarith
  have hgeom : ∑ S' ∈ Finset.Icc 20 (n - 1), r ^ S' ≤ 2 * r ^ (20 : ℕ) := by
    by_cases h20 : 20 ≤ n - 1
    · have hshift : ∑ S' ∈ Finset.Icc 20 (n - 1), r ^ S' =
          r ^ (20 : ℕ) * ∑ j ∈ Finset.range (n - 20), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S' _ => S' - 20)
          (fun S' hS' => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hS'; omega))
          (fun S₁ hS₁ S₂ hS₂ h => by rw [Finset.mem_Icc] at hS₁ hS₂; omega)
          (fun j hj => ⟨j + 20,
            Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
          (fun S' hS' => by
            rw [Finset.mem_Icc] at hS'
            rw [← pow_add, show 20 + (S' - 20) = S' by omega])
      rw [hshift, geom_sum_eq (ne_of_lt hr_lt1)]
      have h1 : (r ^ (n - 20) - 1) / (r - 1) = (1 - r ^ (n - 20)) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [h1]
      have h2 : (1 - r ^ (n - 20)) / (1 - r) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hr_nn (n - 20)]
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hr_nn 20)
      linarith
    · rw [Finset.Icc_eq_empty (by omega : ¬20 ≤ n - 1), Finset.sum_empty]; positivity
  have hr20 : r ^ (20 : ℕ) = (n : ℝ) ^ (-(5 : ℝ)) := by
    simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  calc _ ≤ ∑ S' ∈ ((Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
        (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ)),
        2 * r ^ S' := Finset.sum_le_sum hterm
    _ = 2 * ∑ S' ∈ ((Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
        (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ)),
        r ^ S' := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ S' ∈ Finset.Icc 20 (n - 1), r ^ S' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun S' hS' => by
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hS'
            exact Finset.mem_Icc.mpr ⟨by omega, hS'.1.1.2⟩)
          (fun _ _ _ => pow_nonneg hr_nn _)) (by norm_num)
    _ ≤ 4 * r ^ (20 : ℕ) := by linarith
    _ ≤ 1 / (128 * (n : ℝ) ^ 2) := by rw [hr20]; exact hn_5

/-- Range-A variance excess bound for `lemma_selfunsat`. -/
theorem cond_rangeA_var_le (P : ModelRBParams) {ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    (hε₁_small : 4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) ≤ 1 / 40)
    {d m qn : ℕ → ℕ} {pn : ℕ → ℝ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (hp_lim : Tendsto pn atTop (𝓝 P.p))
    (hm_lim : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr P.p)))
    (hq_ub : ∀ᶠ n : ℕ in atTop,
      (qn n : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ (h0 h1 : ℕ),
      h0 ≤ m n →
      (h1 : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) →
      ∑ S' ∈ (Finset.Icc P.k (n - 1)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        (condTEq n (d n) P.k h0 h1 (pn n) S' + condTNe n (d n) P.k h0 (pn n) S' -
          (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - 1 - S') *
            (1 / (d n : ℝ)) ^ S') ≤ 1 / (64 * (n : ℝ) ^ 2) := by
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hα_pos : 0 < P.α := P.alpha_pos
  have hαk_gt : 300 < P.α * (P.k : ℝ) := P.alpha_mul_k_gt
  have hlogd_ge : ∀ᶠ n : ℕ in atTop, P.α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos P.α) hdn
    rwa [Real.log_rpow hn_pos] at hlog
  have hmn_ub : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)) < rCr P.p + 1 :=
    hm_lim.eventually (gt_mem_nhds (show rCr P.p < rCr P.p + 1 by linarith))
  have hpn_ub : ∀ᶠ n : ℕ in atTop, pn n / (1 - pn n) < P.p / (1 - P.p) + 1 :=
    (hp_lim.div (tendsto_const_nhds.sub hp_lim) h1mp.ne').eventually
      (gt_mem_nhds (show P.p / (1 - P.p) < P.p / (1 - P.p) + 1 by linarith))
  have hnum := cond_rangeA_num_ev P hd_ge
  filter_upwards [hmn_ub, hpn_ub, hq_ub, hnum, hd_ge, hlogd_ge,
    hp_lim.eventually (lt_mem_nhds P.hp0), hp_lim.eventually (gt_mem_nhds P.hp1),
    eventually_ge_atTop (2 * P.k), eventually_ge_atTop 4] with
      n hmn_u hpn_u _hqu hN hd_g hld hp0' hp1' h2kn hn4
  rcases hN with ⟨hn_1, hn_ln, _hn_ln2, _hn_2k, _hn_25, hd_q4, hn_q4, _hn_q5,
    hd_k4, hn_5, hn_A1, _hn_A2c, _hn_A1c, _hd_k10⟩
  intro h0 h1 hh0_le hh1_le
  have hkn : P.k ≤ n - 1 := by have := P.hk; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hd_g
  have hd_ge1 : 1 ≤ d n := by
    exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hd_g)
  have hld_pos : 0 < Real.log (d n : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hld
  have h1md_nn : 0 ≤ 1 - 1 / (d n : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1
  have hpn_nn : 0 ≤ pn n / (1 - pn n) := div_nonneg hp0'.le (by linarith)
  have hmn_le : (m n : ℝ) ≤ (rCr P.p + 1) * ((n : ℝ) * Real.log (d n : ℝ)) :=
    (div_le_iff₀ (mul_pos hn_pos hld_pos)).mp hmn_u.le
  have hh0_exp : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ) →
      (1 + pn n / (1 - pn n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d n : ℝ))) := fun S' hSn1 hS_eps =>
    rangeA_hh0_exp P hε₁_pos hε₁_small (by omega : 2 ≤ n) hkn hSn1 hS_eps hld_pos hpn_nn
      hpn_u.le hh0_le hmn_le
  have hh1_exp : ∀ S' : ℕ, S' ≤ n - 1 →
      (1 + pn n / (1 - pn n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d n : ℝ))) := fun S' hSn1 =>
    rangeA_hh1_exp P hkn hSn1 hld_pos hpn_nn hpn_u.le hh1_le hn_1
  by_cases hfast : 2 * Real.log (n : ℝ) ≤ Real.log (d n : ℝ)
  · exact rangeA_var_fast P hn4 hd_ge1 hd_pos h1md_nn hln_pos hfast hpn_nn hn_ln
      hd_q4 hd_k4 hh0_exp hh1_exp
  · push Not at hfast
    have hα_lt2 : P.α < 2 := by
      have : P.α * Real.log (n : ℝ) < 2 * Real.log (n : ℝ) := lt_of_le_of_lt hld hfast
      nlinarith
    have hk_ge151 : 151 ≤ P.k := by
      have hmul : P.α * (P.k : ℝ) ≤ 2 * (P.k : ℝ) :=
        mul_le_mul_of_nonneg_right hα_lt2.le P.k_pos.le
      have h150 : (150 : ℝ) < (P.k : ℝ) := by linarith
      have : 150 < P.k := by exact_mod_cast h150
      omega
    have hslow : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
        (h0 : ℝ) * (pn n / (1 - pn n) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) +
        (h1 : ℝ) * (pn n / (1 - pn n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
        1 / (256 * (n : ℝ) ^ 2) := fun S' hSn1 hS_sq =>
      rangeA_hslow_small P hn4 hkn hSn1 hS_sq hld hfast hpn_nn hpn_u.le hh0_le hmn_le
        hh1_le hn_A1
    have hA1 := rangeA_var_slow_A1 P (ε₁ := ε₁) hn4 hd_pos h1md_nn hpn_nn hslow
    have hA2 := rangeA_var_slow_A2 P (ε₁ := ε₁) hn4 hd_ge1 hd_pos h1md_nn hln_pos hld_pos hld
      hpn_nn hn_ln hn_q4 hn_5 hk_ge151 hh0_exp hh1_exp
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc P.k (n - 1)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)))
      (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
      (fun S' : ℕ => condTEq n (d n) P.k h0 h1 (pn n) S' + condTNe n (d n) P.k h0 (pn n) S' -
        (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - 1 - S') *
          (1 / (d n : ℝ)) ^ S')
    simp_rw [not_le] at hsplit
    have hfrac : (1 : ℝ) / (128 * (n : ℝ) ^ 2) + 1 / (128 * (n : ℝ) ^ 2) =
        1 / (64 * (n : ℝ) ^ 2) := by
      rw [show (1 : ℝ) / (128 * (n : ℝ) ^ 2) = (1 / 128) / (n : ℝ) ^ 2 by ring,
        show (1 : ℝ) / (64 * (n : ℝ) ^ 2) = (1 / 64) / (n : ℝ) ^ 2 by ring]
      ring
    linarith

end Papers.arxiv_2302_09512
