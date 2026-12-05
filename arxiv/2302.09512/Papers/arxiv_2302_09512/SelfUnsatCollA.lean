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
# Range-A Conditional Collision Bound for Lemma 2.4 (`arXiv:2302.09512v9`)

## Main results

* `cond_rangeA_coll_le`: Range-A collision bound `≤ 1 / (16 * n^2)` across all `ModelRBParams`
  and all domain sequences `d_n ≥ n^α`.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-- Shared `(1 + p/(1-p) * C(S', k)/C(n-1, k))^h0` exponential bound on `S' ≤ ε₁ (n - 1)`. -/
private theorem collA_hh0_exp (P : ModelRBParams) {ε₁ p_n : ℝ} {n d h0 m_n S' : ℕ}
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
private theorem collA_hh1_exp (P : ModelRBParams) {p_n : ℝ} {n d h1 S' : ℕ}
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
private theorem collA_hslow_small (P : ModelRBParams) {p_n : ℝ} {n d h0 h1 m_n S' : ℕ}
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

/-- Collision bound for the single boundary term `S' = k - 1`. -/
private theorem collA_km1_le (P : ModelRBParams) {p_n E₀ : ℝ} {n d h0 h1 q : ℕ}
    (hkn : P.k ≤ n - 1) (hd_pos : (0 : ℝ) < (d : ℝ)) (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ))
    (hld_pos : 0 < Real.log (d : ℝ)) (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hE₀_nn : 0 ≤ E₀) (hE₀_div : E₀ / ((d : ℝ) ^ P.k) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)))
    (hqu : (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hd_k10 : (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) * Real.log (d : ℝ) *
      (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (32 * (n : ℝ) ^ 2))
    (hh1_exp : ∀ S' : ℕ, S' ≤ n - 1 →
      (1 + p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ)))) :
    4 * (q : ℝ) * E₀ *
      (condTEq n d P.k h0 h1 p_n (P.k - 1) *
        ((Nat.choose (P.k - 1) (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      1 / (32 * (n : ℝ) ^ 2) := by
  have hC_pos : (0 : ℝ) < (Nat.choose (n - 1) (P.k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : P.k - 1 ≤ n - 1)
  have hTEq_km1 : condTEq n d P.k h0 h1 p_n (P.k - 1) *
      ((Nat.choose (P.k - 1) (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      (1 / (d : ℝ) ^ P.k) * (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ)) := by
    simp only [condTEq_eq]
    rw [Nat.choose_eq_zero_of_lt (by have := P.hk; omega : P.k - 1 < P.k),
      Nat.choose_self (P.k - 1)]
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero, one_pow, mul_one, Nat.cast_one]
    have h1d_le : (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) ≤ 1 :=
      pow_le_one₀ h1md_nn (by linarith [div_pos zero_lt_one hd_pos])
    have hpow_d : (1 / (d : ℝ)) * ((1 / (d : ℝ)) ^ (P.k - 1)) = 1 / (d : ℝ) ^ P.k := by
      have h3 : (d : ℝ) ^ P.k = (d : ℝ) * (d : ℝ) ^ (P.k - 1) := by
        conv_lhs => rw [show P.k = 1 + (P.k - 1) by have := P.hk; omega, pow_add, pow_one]
      rw [one_div, one_div, inv_pow, ← mul_inv, h3]
    have hH1 : (1 + p_n / (1 - p_n) * (1 / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ)) := by
      have ha := hh1_exp (P.k - 1) (by omega)
      rw [Nat.choose_self (P.k - 1), Nat.cast_one] at ha
      refine ha.trans ?_
      rw [Real.rpow_def_of_pos hd_pos]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ((P.k - 1 : ℕ) : ℝ) * (1 / 40 : ℝ) ≤ (5 / 100 : ℝ) * (P.k : ℝ) := by
        have : ((P.k - 1 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast Nat.sub_le P.k 1
        linarith [P.k_pos]
      have hmul := mul_le_mul_of_nonneg_right h1 hld_pos.le
      linarith
    have hcancel : (1 / (d : ℝ)) * (Nat.choose (n - 1) (P.k - 1) : ℝ) *
        (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) * (1 / (d : ℝ)) ^ (P.k - 1) *
        (1 / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤ 1 / (d : ℝ) ^ P.k := by
      have hstep : (1 / (d : ℝ)) * (Nat.choose (n - 1) (P.k - 1) : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) * (1 / (d : ℝ)) ^ (P.k - 1) ≤
          (Nat.choose (n - 1) (P.k - 1) : ℝ) * (1 / (d : ℝ) ^ P.k) := by
        rw [← hpow_d]
        have hstep1 := mul_le_of_le_one_right
          (show 0 ≤ (1 / (d : ℝ)) * (Nat.choose (n - 1) (P.k - 1) : ℝ) by positivity) h1d_le
        have hstep2 := mul_le_mul_of_nonneg_right hstep1
          (show 0 ≤ (1 / (d : ℝ)) ^ (P.k - 1) by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hstep
        (show 0 ≤ 1 / (Nat.choose (n - 1) (P.k - 1) : ℝ) by positivity)
      refine hmul.trans_eq ?_
      rw [mul_assoc, mul_comm (1 / (d : ℝ) ^ P.k), ← mul_assoc, one_div,
        mul_inv_cancel₀ hC_pos.ne', one_mul]
    calc _ = ((1 / (d : ℝ)) * (Nat.choose (n - 1) (P.k - 1) : ℝ) *
          (1 - 1 / (d : ℝ)) ^ (n - 1 - (P.k - 1)) * (1 / (d : ℝ)) ^ (P.k - 1) *
          (1 / (Nat.choose (n - 1) (P.k - 1) : ℝ))) *
          (1 + p_n / (1 - p_n) * (1 / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 := by ring
      _ ≤ _ := mul_le_mul hcancel hH1 (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hTEq_km1 (show 0 ≤ 4 * (q : ℝ) * E₀ by positivity)
  have hrew : 4 * (q : ℝ) * E₀ * ((1 / (d : ℝ) ^ P.k) * (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ))) =
      4 * (q : ℝ) * (E₀ / (d : ℝ) ^ P.k) * (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ)) := by ring
  rw [hrew] at hmul
  have hE₀_d5 : (E₀ / (d : ℝ) ^ P.k) * (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ)) ≤
      (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) := by
    calc _ ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) * (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ)) :=
          mul_le_mul_of_nonneg_right hE₀_div (Real.rpow_nonneg hd_pos.le _)
      _ = _ := by rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hq_d10 : 4 * (q : ℝ) * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (32 * (n : ℝ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hqu
      (Real.rpow_nonneg hd_pos.le (-(10 / 100 : ℝ) * (P.k : ℝ)))
    linarith
  calc _ ≤ 4 * (q : ℝ) * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hE₀_d5 (show 0 ≤ 4 * (q : ℝ) by positivity)
        linarith
    _ ≤ 1 / (32 * (n : ℝ) ^ 2) := hq_d10

/-- Common algebraic reduction via `choose_mul_choose_eq` for `S' ∈ Icc k (n - 2)`. -/
private theorem collA_hcore (P : ModelRBParams) {p_n E₀ : ℝ} {n d h0 h1 S' : ℕ}
    (hkn : P.k ≤ n - 1) (hSk : P.k ≤ S') (hSn2 : S' ≤ n - 2)
    (hd_pos : (0 : ℝ) < (d : ℝ)) (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n)) (hE₀_nn : 0 ≤ E₀) :
    E₀ * (condTEq n d P.k h0 h1 p_n S' *
      ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
    (E₀ / (d : ℝ) ^ P.k) *
      ((Nat.choose (n - P.k) (S' - (P.k - 1)) : ℝ) * (1 / (d : ℝ)) ^ (S' - (P.k - 1))) *
      ((1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 *
       (1 + p_n / (1 - p_n) *
         ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1) := by
  have hC_pos : (0 : ℝ) < (Nat.choose (n - 1) (P.k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : P.k - 1 ≤ n - 1)
  have hch_eq : (Nat.choose (n - 1) S' : ℝ) * ((Nat.choose S' (P.k - 1) : ℝ) /
      (Nat.choose (n - 1) (P.k - 1) : ℝ)) = (Nat.choose (n - P.k) (S' - (P.k - 1)) : ℝ) := by
    have hnat := choose_mul_choose_eq (n := n) (k := P.k) (S' := S')
      (by have := P.hk; omega : 1 ≤ P.k) (by omega) (by omega : P.k - 1 ≤ S')
    have hr : (Nat.choose (n - 1) S' : ℝ) * (Nat.choose S' (P.k - 1) : ℝ) =
        (Nat.choose (n - 1) (P.k - 1) : ℝ) * (Nat.choose (n - P.k) (S' - (P.k - 1)) : ℝ) := by
      exact_mod_cast hnat
    rw [← mul_div_assoc, div_eq_iff hC_pos.ne', hr, mul_comm]
  have hpow_d : (1 / (d : ℝ)) * (1 / (d : ℝ)) ^ S' =
      (1 / (d : ℝ) ^ P.k) * (1 / (d : ℝ)) ^ (S' - (P.k - 1)) := by
    have h1 : P.k + (S' - (P.k - 1)) = S' + 1 := by have := P.hk; omega
    rw [one_div, one_div, inv_pow, inv_pow, ← mul_inv, ← mul_inv, ← pow_succ', ← pow_add, h1]
  have h1d_le1 : (1 - 1 / (d : ℝ)) ^ (n - 1 - S') ≤ 1 :=
    pow_le_one₀ h1md_nn (by linarith [div_pos zero_lt_one hd_pos])
  simp only [condTEq_eq]
  have hbase : (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
      (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' *
      ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      (1 / (d : ℝ) ^ P.k) *
        ((Nat.choose (n - P.k) (S' - (P.k - 1)) : ℝ) * (1 / (d : ℝ)) ^ (S' - (P.k - 1))) := by
    have hstep : (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) *
        (1 - 1 / (d : ℝ)) ^ (n - 1 - S') * (1 / (d : ℝ)) ^ S' *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
        (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) * 1 * (1 / (d : ℝ)) ^ S' *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) := by
      have h1 := mul_le_of_le_one_right
        (show 0 ≤ (1 / (d : ℝ)) * (Nat.choose (n - 1) S' : ℝ) by positivity) h1d_le1
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 / (d : ℝ)) ^ S' *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) by positivity)
      linarith
    refine hstep.trans_eq ?_
    calc _ = ((1 / (d : ℝ)) * (1 / (d : ℝ)) ^ S') *
          ((Nat.choose (n - 1) S' : ℝ) * ((Nat.choose S' (P.k - 1) : ℝ) /
            (Nat.choose (n - 1) (P.k - 1) : ℝ))) := by ring
      _ = _ := by rw [hpow_d, hch_eq]; ring
  have hH_nn : 0 ≤
      (1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 *
        (1 + p_n / (1 - p_n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 := by
    positivity
  have hmul_h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase hH_nn) hE₀_nn
  refine (hmul_h.trans_eq (by ring)).trans' (le_of_eq (by ring))

/-- Fast-regime (`2 log n ≤ log d`) collision sum bound for `S' ∈ Icc k (n - 2)`. -/
private theorem collA_fast (P : ModelRBParams) {ε₁ p_n E₀ : ℝ} {n d h0 h1 q : ℕ}
    (hkn : P.k ≤ n - 1) (hd_pos : (0 : ℝ) < (d : ℝ)) (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ))
    (hln_pos : 0 < Real.log (n : ℝ)) (hld_pos : 0 < Real.log (d : ℝ))
    (hfast : 2 * Real.log (n : ℝ) ≤ Real.log (d : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hE₀_nn : 0 ≤ E₀) (hE₀_div : E₀ / ((d : ℝ) ^ P.k) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)))
    (hqu : (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hn_ln : (1 : ℝ) / Real.log (n : ℝ) ≤ 1 / 16)
    (hd_q4 : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hd_k10 : (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) * Real.log (d : ℝ) *
      (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (32 * (n : ℝ) ^ 2))
    (hh0_exp : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ) →
      (1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))))
    (hh1_exp : ∀ S' : ℕ, S' ≤ n - 1 →
      (1 + p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ)))) :
    4 * (q : ℝ) * E₀ *
      ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        condTEq n d P.k h0 h1 p_n S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      1 / (32 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by have := P.hk; omega
    exact_mod_cast this
  have hterm : ∀ S' ∈ (Finset.Icc P.k (n - 2)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
      E₀ * (condTEq n d P.k h0 h1 p_n S' *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) * ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ (S' - (P.k - 1)) := by
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_Icc] at hS'
    have hc := collA_hcore (h0 := h0) (h1 := h1) P hkn hS'.1.1 hS'.1.2 hd_pos h1md_nn hpn_nn hE₀_nn
    set r := S' - (P.k - 1)
    have hr1 : 1 ≤ r := by have := P.hk; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hch_r : (Nat.choose (n - P.k) r : ℝ) * (1 / (d : ℝ)) ^ r ≤
        Real.exp ((r : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) := by
      have h1 : (Nat.choose (n - P.k) r : ℝ) * (1 / (d : ℝ)) ^ r ≤
          (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ r := by
        calc _ ≤ (Real.exp 1 * ((n - P.k : ℕ) : ℝ) / (r : ℝ)) ^ r * (1 / (d : ℝ)) ^ r :=
              mul_le_mul_of_nonneg_right (choose_le_exp_div_pow hr1) (by positivity)
          _ ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r * (1 / (d : ℝ)) ^ r :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast Nat.sub_le n P.k) (Real.exp_pos 1).le) hr_pos.le) r)
                (by positivity)
          _ = (Real.exp 1 * (n : ℝ) / (r : ℝ) * (1 / (d : ℝ))) ^ r := by rw [mul_pow]
          _ ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ r := by
              refine pow_le_pow_left₀ (by positivity) ?_ r
              have hdiv : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast hr1)
              rw [show Real.exp 1 * (n : ℝ) / (r : ℝ) * (1 / (d : ℝ)) =
                (Real.exp 1 * (n : ℝ) / (d : ℝ)) * (1 / (r : ℝ)) by ring]
              exact mul_le_of_le_one_right
                (div_nonneg (mul_nonneg (Real.exp_pos 1).le hn_pos.le) hd_pos.le) hdiv
      refine h1.trans_eq ?_
      rw [← Real.exp_log (by positivity : 0 < Real.exp 1 * (n : ℝ) / (d : ℝ)),
        ← Real.exp_nat_mul, Real.log_div (mul_pos (Real.exp_pos 1) hn_pos).ne' hd_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
    have hH_le : (1 + p_n / (1 - p_n) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 *
        (1 + p_n / (1 - p_n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((r : ℝ) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) *
          (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ)) := by
      have ha := hh0_exp S' (by omega) hS'.2
      have hb := hh1_exp S' (by omega)
      calc _ ≤ Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) *
            Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
          mul_le_mul ha hb (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((S' : ℝ) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp ((r : ℝ) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) *
            Real.exp ((((P.k - 1 : ℕ) : ℝ)) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) := by
            rw [← Real.exp_add]; congr 1
            have hSr : (S' : ℝ) = (r : ℝ) + ((P.k - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show S' = r + (P.k - 1) by omega)
            rw [hSr]; ring
        _ ≤ Real.exp ((r : ℝ) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) *
            (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [Real.rpow_def_of_pos hd_pos]
            refine Real.exp_le_exp.mpr ?_
            have hk1 : ((P.k - 1 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast Nat.sub_le P.k 1
            have hmul := mul_le_mul_of_nonneg_right
              (show ((P.k - 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ≤ (5 / 100 : ℝ) * (P.k : ℝ) by linarith)
              hld_pos.le
            linarith
    refine hc.trans ?_
    have h1 := mul_le_mul (mul_le_mul hE₀_div hch_r (by positivity) (by positivity)) hH_le
      (by positivity) (by positivity)
    refine h1.trans ?_
    have hEq : (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) *
        Real.exp ((r : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) *
        (Real.exp ((r : ℝ) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) *
          (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ))) =
        ((d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) * (d : ℝ) ^ ((5 / 100 : ℝ) * (P.k : ℝ))) *
        (Real.exp ((r : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
          (1 / 20 : ℝ) * Real.log (d : ℝ)))) := by
      have hexp : Real.exp ((r : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ))) *
          Real.exp ((r : ℝ) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) =
          Real.exp ((r : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
            (1 / 20 : ℝ) * Real.log (d : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp]; ring
    rw [hEq, ← Real.rpow_add hd_pos]
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · exact le_of_eq (by congr 1; ring)
    · rw [Real.rpow_def_of_pos hd_pos, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (1 : ℝ) ≤ (1 / 16 : ℝ) * Real.log (n : ℝ) := (div_le_iff₀ hln_pos).mp hn_ln
      have hExp : 1 + Real.log (n : ℝ) - Real.log (d : ℝ) +
          (1 / 20 : ℝ) * Real.log (d : ℝ) ≤ -(1 / 4 : ℝ) * Real.log (d : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hExp hr_pos.le
      linarith
  set rd := (d : ℝ) ^ (-(1 / 4 : ℝ))
  have hrd_nn : 0 ≤ rd := Real.rpow_nonneg hd_pos.le _
  have hrd_lt1 : rd < 1 := by linarith
  have hsum_rd : ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)), rd ^ (S' - (P.k - 1)) ≤ 1 := by
    have hinj : Set.InjOn (fun S' : ℕ => S' - (P.k - 1)) (Finset.Icc P.k (n - 2)) := by
      intro S₁ hS₁ S₂ hS₂ h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hS₁ hS₂; have := P.hk; omega
    have hsub : (Finset.Icc P.k (n - 2)).image (fun S' : ℕ => S' - (P.k - 1)) ⊆
        Finset.Icc 1 n := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨S', hS', rfl⟩
      rw [Finset.mem_Icc] at hS' ⊢; have := P.hk; omega
    calc _ ≤ ∑ S' ∈ Finset.Icc P.k (n - 2), rd ^ (S' - (P.k - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => pow_nonneg hrd_nn _)
      _ = ∑ j ∈ (Finset.Icc P.k (n - 2)).image (fun S' : ℕ => S' - (P.k - 1)), rd ^ j :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ Finset.Icc 1 n, rd ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hrd_nn _)
      _ ≤ rd / (1 - rd) := sum_geom_one_to_le hrd_nn hrd_lt1 n
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc _ = 4 * (q : ℝ) * ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
          E₀ * (condTEq n d P.k h0 h1 p_n S' *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (q : ℝ) * ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
          (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) * rd ^ (S' - (P.k - 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = 4 * (q : ℝ) * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) *
          ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter
            (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
            rd ^ (S' - (P.k - 1)) := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * (q : ℝ) * (d : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hsum_rd (by positivity)
    _ ≤ 1 / (32 * (n : ℝ) ^ 2) := by
        rw [mul_one]
        have h1 := mul_le_mul_of_nonneg_right hqu
          (Real.rpow_nonneg hd_pos.le (-(10 / 100 : ℝ) * (P.k : ℝ)))
        linarith

/-- Slow-regime subrange A1 (`S' ≤ n^(1/2)`) collision sum bound. -/
private theorem collA_slow_A1 (P : ModelRBParams) {ε₁ p_n E₀ : ℝ} {n d h0 h1 q : ℕ}
    (hkn : P.k ≤ n - 1) (hd_g : (n : ℝ) ^ P.α ≤ (d : ℝ))
    (hd_pos : (0 : ℝ) < (d : ℝ)) (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hE₀_nn : 0 ≤ E₀) (hE₀_div : E₀ / ((d : ℝ) ^ P.k) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)))
    (hq_2n : (q : ℝ) ≤ 2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ))
    (hn_A1c : (16 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
      (n : ℝ) ^ (-(45 : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2))
    (hslow : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
      (h0 : ℝ) * (p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) +
      (h1 : ℝ) * (p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      1 / (256 * (n : ℝ) ^ 2)) :
    4 * (q : ℝ) *
      ∑ S' ∈ ((Finset.Icc P.k (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
          (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)),
        E₀ * (condTEq n d P.k h0 h1 p_n S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      1 / (64 * (n : ℝ) ^ 2) := by
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hαk_gt : 300 < P.α * (P.k : ℝ) := P.alpha_mul_k_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := P.hk; omega)
  have hterm : ∀ S' ∈ ((Finset.Icc P.k (n - 2)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
      (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)),
      E₀ * (condTEq n d P.k h0 h1 p_n S' *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      2 * (n : ℝ) ^ (-(45 : ℝ)) := by
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hS'
    have hc := collA_hcore (h0 := h0) (h1 := h1) P hkn hS'.1.1.1 hS'.1.1.2
      hd_pos h1md_nn hpn_nn hE₀_nn
    set r := S' - (P.k - 1)
    have hch_le1 : (Nat.choose (n - P.k) r : ℝ) * (1 / (d : ℝ)) ^ r ≤ 1 := by
      have h1 : (Nat.choose (n - P.k) r : ℝ) ≤ (n : ℝ) ^ r := by
        have h2 : Nat.choose (n - P.k) r ≤ Nat.descFactorial (n - P.k) r := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
        exact_mod_cast (h2.trans (Nat.descFactorial_le_pow _ _)).trans
          (Nat.pow_le_pow_left (Nat.sub_le _ _) r)
      have hnd : (n : ℝ) ≤ (d : ℝ) := by
        have h1' : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ P.α :=
          Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ n by have := P.hk; omega)) P.hα1.le
        rw [Real.rpow_one] at h1'; exact h1'.trans hd_g
      calc _ ≤ (n : ℝ) ^ r * (1 / (d : ℝ)) ^ r := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((n : ℝ) / (d : ℝ)) ^ r := by rw [← mul_pow]; congr 1; ring
        _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hd_pos).mpr hnd)
    have hH_le2 : (1 + p_n / (1 - p_n) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 *
        (1 + p_n / (1 - p_n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤ 2 := by
      have ht := hslow S' (by omega) hS'.2
      have ha : (1 + p_n / (1 - p_n) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
          Real.exp ((h0 : ℝ) * (p_n / (1 - p_n) *
            ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)))) := by
        have hle := Real.add_one_le_exp
          (p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)))
        calc _ ≤ (Real.exp _) ^ h0 := pow_le_pow_left₀ (by positivity) (by linarith) h0
          _ = _ := by rw [← Real.exp_nat_mul]
      have hb : (1 + p_n / (1 - p_n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
          Real.exp ((h1 : ℝ) * (p_n / (1 - p_n) *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)))) := by
        have hle := Real.add_one_le_exp (p_n / (1 - p_n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)))
        calc _ ≤ (Real.exp _) ^ h1 := pow_le_pow_left₀ (by positivity) (by linarith) h1
          _ = _ := by rw [← Real.exp_nat_mul]
      have hprod : _ ≤ Real.exp (1 / (256 * (n : ℝ) ^ 2)) :=
        (mul_le_mul ha hb (by positivity) (Real.exp_pos _).le).trans
          (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr ht)
      have h1e : 1 / (256 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := P.hk; omega)
        nlinarith
      have hexp := exp_sub_one_le_two_mul
        (by positivity : (0 : ℝ) ≤ 1 / (256 * (n : ℝ) ^ 2)) (h1e.trans (by norm_num))
      linarith
    have hd15 : (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ≤ (n : ℝ) ^ (-(45 : ℝ)) := by
      calc _ ≤ ((n : ℝ) ^ P.α) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos P.α) hd_g
              (by have := P.k_pos; linarith)
        _ = (n : ℝ) ^ (-(15 / 100 : ℝ) * (P.α * (P.k : ℝ))) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-(45 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (show 1 ≤ n by have := P.hk; omega)) (by linarith)
    refine hc.trans ?_
    have h1 : (E₀ / (d : ℝ) ^ P.k) * ((Nat.choose (n - P.k) r : ℝ) * (1 / (d : ℝ)) ^ r) ≤
        (n : ℝ) ^ (-(45 : ℝ)) := by
      have h2 := mul_le_mul (hE₀_div.trans hd15) hch_le1 (by positivity) (by positivity)
      simpa using h2
    have h2 := mul_le_mul h1 hH_le2 (by positivity) (by positivity)
    linarith
  calc _ ≤ 4 * (q : ℝ) * ∑ _S' ∈ ((Finset.Icc P.k (n - 2)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
        (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)),
        2 * (n : ℝ) ^ (-(45 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ ≤ 4 * (q : ℝ) * ∑ _S' ∈ Finset.range n, 2 * (n : ℝ) ^ (-(45 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun S' hS' => Finset.mem_range.mpr (by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS').1).1).2
            have := P.hk; omega))
          (fun _ _ _ => by positivity)) (by positivity)
    _ = 8 * (q : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(45 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 8 * (2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ)) * (n : ℝ) * (n : ℝ) ^ (-(45 : ℝ)) :=
        by
          have := mul_le_mul_of_nonneg_right hq_2n
            (show 0 ≤ 8 * (n : ℝ) * (n : ℝ) ^ (-(45 : ℝ)) by positivity)
          linarith
    _ ≤ 1 / (64 * (n : ℝ) ^ 2) := by
        have hEq : 8 * (2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ)) * (n : ℝ) *
            (n : ℝ) ^ (-(45 : ℝ)) =
            16 * (rCr P.p + 1) * (P.k : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
              (n : ℝ) ^ (-(45 : ℝ)) := by ring
        rw [hEq]; exact hn_A1c

/-- Slow-regime subrange A2 (`n^(1/2) < S' ≤ ε₁ (n - 1)`) collision sum bound. -/
private theorem collA_slow_A2 (P : ModelRBParams) {ε₁ p_n E₀ : ℝ} {n d h0 h1 q : ℕ}
    (hkn : P.k ≤ n - 1) (hd_ge1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ))
    (h1md_nn : 0 ≤ 1 - 1 / (d : ℝ)) (hln_pos : 0 < Real.log (n : ℝ))
    (hld_pos : 0 < Real.log (d : ℝ))
    (hld : P.α * Real.log (n : ℝ) ≤ Real.log (d : ℝ))
    (hfast : Real.log (d : ℝ) < 2 * Real.log (n : ℝ))
    (hpn_nn : 0 ≤ p_n / (1 - p_n))
    (hE₀_nn : 0 ≤ E₀) (hE₀_div : E₀ / ((d : ℝ) ^ P.k) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)))
    (hq_2n : (q : ℝ) ≤ 2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ))
    (hn_ln2 : (1 + Real.log 2) / Real.log (n : ℝ) ≤ 1 / 16)
    (hn_2k : (2 : ℝ) * (P.k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 2)
    (hn_25 : (25 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 2)
    (hn_q5 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (hn_A2c : (32 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) ≤
      1 / (64 * (n : ℝ) ^ 2))
    (hh0_exp : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ) →
      (1 + p_n / (1 - p_n) * ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))))
    (hh1_exp : ∀ S' : ℕ, S' ≤ n - 1 →
      (1 + p_n / (1 - p_n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ)))) :
    4 * (q : ℝ) *
      ∑ S' ∈ ((Finset.Icc P.k (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
          (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ)),
        E₀ * (condTEq n d P.k h0 h1 p_n S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      1 / (64 * (n : ℝ) ^ 2) := by
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := P.hk; omega)
  have hterm : ∀ S' ∈ ((Finset.Icc P.k (n - 2)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
      (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ)),
      E₀ * (condTEq n d P.k h0 h1 p_n S' *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
      ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ (S' - (P.k - 1)) := by
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hS'
    have hc := collA_hcore (h0 := h0) (h1 := h1) P hkn hS'.1.1.1 hS'.1.1.2
      hd_pos h1md_nn hpn_nn hE₀_nn
    set r := S' - (P.k - 1)
    have hr_ge_half : (S' : ℝ) / 2 ≤ (r : ℝ) := by
      have hS_ge2k : 2 * (P.k : ℝ) ≤ (S' : ℝ) := by linarith [hS'.2]
      have hr_eq : (r : ℝ) = (S' : ℝ) - ((P.k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]
      have hk1_le : ((P.k - 1 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast Nat.sub_le P.k 1
      linarith
    have hr_ge_sq : (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (r : ℝ) := by linarith [hS'.2]
    have hr1 : 1 ≤ r := by have := P.hk; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hE₀_le1 : E₀ / (d : ℝ) ^ P.k ≤ 1 :=
      hE₀_div.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd_ge1)
        (by have := P.k_pos; linarith))
    have hch_r : (Nat.choose (n - P.k) r : ℝ) * (1 / (d : ℝ)) ^ r ≤
        Real.exp ((r : ℝ) * (1 + Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ))) := by
      have h1 : (Nat.choose (n - P.k) r : ℝ) * (1 / (d : ℝ)) ^ r ≤
          (Real.exp 1 * (n : ℝ) / ((r : ℝ) * (d : ℝ))) ^ r := by
        calc _ ≤ (Real.exp 1 * ((n - P.k : ℕ) : ℝ) / (r : ℝ)) ^ r * (1 / (d : ℝ)) ^ r :=
              mul_le_mul_of_nonneg_right (choose_le_exp_div_pow hr1) (by positivity)
          _ ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r * (1 / (d : ℝ)) ^ r :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast Nat.sub_le n P.k) (Real.exp_pos 1).le) hr_pos.le) r)
                (by positivity)
          _ = (Real.exp 1 * (n : ℝ) / ((r : ℝ) * (d : ℝ))) ^ r := by
              rw [← mul_pow]; congr 1; ring
      have h2 : Real.exp 1 * (n : ℝ) / ((r : ℝ) * (d : ℝ)) ≤
          Real.exp (1 + Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ)) := by
        have hpos : 0 < Real.exp 1 * (n : ℝ) / ((r : ℝ) * (d : ℝ)) := by positivity
        rw [← Real.exp_log hpos]
        refine Real.exp_le_exp.mpr ?_
        rw [Real.log_div (mul_pos (Real.exp_pos 1) hn_pos).ne' (mul_pos hr_pos hd_pos).ne',
          Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne',
          Real.log_mul hr_pos.ne' hd_pos.ne', Real.log_exp]
        have hlogr : (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log 2 ≤ Real.log (r : ℝ) := by
          have h1' := Real.log_le_log (by positivity) hr_ge_sq
          rwa [Real.log_div (Real.rpow_pos_of_pos hn_pos _).ne' (by norm_num),
            Real.log_rpow hn_pos] at h1'
        have hlogd : Real.log (n : ℝ) ≤ Real.log (d : ℝ) := by
          have := mul_le_mul_of_nonneg_right P.hα1.le hln_pos.le
          linarith
        linarith
      calc _ ≤ (Real.exp (1 + Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ))) ^ r :=
            h1.trans (pow_le_pow_left₀ (by positivity) h2 r)
        _ = _ := by rw [← Real.exp_nat_mul]
    have hH_r : (1 + p_n / (1 - p_n) *
          ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 *
        (1 + p_n / (1 - p_n) *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((r : ℝ) * ((1 / 5 : ℝ) * Real.log (n : ℝ))) := by
      have ha := hh0_exp S' (by omega) hS'.1.2
      have hb := hh1_exp S' (by omega)
      calc _ ≤ Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) *
            Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d : ℝ))) :=
          mul_le_mul ha hb (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((S' : ℝ) * ((1 / 20 : ℝ) * Real.log (d : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by
            refine Real.exp_le_exp.mpr ?_
            have hstep := mul_le_mul (show (S' : ℝ) ≤ 2 * (r : ℝ) by linarith)
              (show (1 / 20 : ℝ) * Real.log (d : ℝ) ≤ (1 / 10 : ℝ) * Real.log (n : ℝ) by linarith)
              (by positivity) (by positivity)
            linarith
    refine hc.trans ?_
    have h1 := mul_le_mul (mul_le_mul hE₀_le1 hch_r (by positivity) (by norm_num)) hH_r
      (by positivity) (by positivity)
    refine h1.trans ?_
    rw [one_mul, ← Real.exp_add, Real.rpow_def_of_pos hn_pos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1' : 1 + Real.log 2 ≤ (1 / 16 : ℝ) * Real.log (n : ℝ) :=
      (div_le_iff₀ hln_pos).mp hn_ln2
    have hExp : 1 + Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ) +
        (1 / 5 : ℝ) * Real.log (n : ℝ) ≤ -(1 / 5 : ℝ) * Real.log (n : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hExp hr_pos.le
    linarith
  set rn := (n : ℝ) ^ (-(1 / 5 : ℝ))
  have hrn_nn : 0 ≤ rn := Real.rpow_nonneg hn_pos.le _
  have hrn_lt1 : rn < 1 := by linarith
  have hsum_rn : ∑ S' ∈ ((Finset.Icc P.k (n - 2)).filter
      (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
      (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ)), rn ^ (S' - (P.k - 1)) ≤
      2 * (n : ℝ) ^ (-(5 : ℝ)) := by
    have hgeom : ∑ j ∈ Finset.Icc 25 n, rn ^ j ≤ 2 * rn ^ (25 : ℕ) := by
      by_cases h25 : 25 ≤ n
      · have hshift : ∑ j ∈ Finset.Icc 25 n, rn ^ j =
            rn ^ (25 : ℕ) * ∑ t ∈ Finset.range (n - 25 + 1), rn ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j - 25)
            (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
            (fun j₁ hj₁ j₂ hj₂ h => by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
            (fun t ht => ⟨t + 25,
              Finset.mem_Icc.mpr (by rw [Finset.mem_range] at ht; omega), by omega⟩)
            (fun j hj => by
              rw [Finset.mem_Icc] at hj
              rw [← pow_add, show 25 + (j - 25) = j by omega])
        rw [hshift, geom_sum_eq (ne_of_lt hrn_lt1)]
        have h1 : (rn ^ (n - 25 + 1) - 1) / (rn - 1) = (1 - rn ^ (n - 25 + 1)) / (1 - rn) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [h1]
        have h2 : (1 - rn ^ (n - 25 + 1)) / (1 - rn) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hrn_nn (n - 25 + 1)]
        have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hrn_nn 25)
        linarith
      · rw [Finset.Icc_eq_empty (by omega : ¬25 ≤ n), Finset.sum_empty]; positivity
    have hr25 : rn ^ (25 : ℕ) = (n : ℝ) ^ (-(5 : ℝ)) := by
      simp only [rn]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hinj : Set.InjOn (fun S' : ℕ => S' - (P.k - 1))
        (((Finset.Icc P.k (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
          (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ))) := by
      intro S₁ hS₁ S₂ hS₂ h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hS₁ hS₂
      have := P.hk; omega
    have hsub : (((Finset.Icc P.k (n - 2)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
        (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ))).image
        (fun S' : ℕ => S' - (P.k - 1)) ⊆ Finset.Icc 25 n := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨S', hS', rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hS'
      have hS_ge2k : 2 * (P.k : ℝ) ≤ (S' : ℝ) := by linarith [hS'.2]
      have hr_ge25 : (25 : ℝ) ≤ ((S' - (P.k - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have hk1_le : ((P.k - 1 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast Nat.sub_le P.k 1
        linarith [hS'.2]
      have : 25 ≤ S' - (P.k - 1) := by exact_mod_cast hr_ge25
      exact Finset.mem_Icc.mpr ⟨this, by omega⟩
    calc _ = ∑ j ∈ (((Finset.Icc P.k (n - 2)).filter
            (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))).filter
            (fun S' : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) < (S' : ℝ))).image
            (fun S' : ℕ => S' - (P.k - 1)), rn ^ j := (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ Finset.Icc 25 n, rn ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hrn_nn _)
      _ ≤ 2 * (n : ℝ) ^ (-(5 : ℝ)) := by rw [← hr25]; exact hgeom
  calc _ ≤ 4 * (q : ℝ) * (2 * (n : ℝ) ^ (-(5 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans hsum_rn) (by positivity)
    _ = 8 * (q : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) := by ring
    _ ≤ 8 * (2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ)) * (n : ℝ) ^ (-(5 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hq_2n (show 0 ≤ 8 * (n : ℝ) ^ (-(5 : ℝ)) by positivity)
        linarith
    _ ≤ 1 / (64 * (n : ℝ) ^ 2) := by
        have h1 : 8 * (2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ)) * (n : ℝ) ^ (-(5 : ℝ)) ≤
            32 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) := by
          have hnn : 0 ≤ (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) := by
            positivity
          linarith
        exact h1.trans hn_A2c

/-- Range-A collision bound for `lemma_selfunsat`. -/
theorem cond_rangeA_coll_le (P : ModelRBParams) {ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    (hε₁_small : 4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) ≤ 1 / 40)
    {d m qn : ℕ → ℕ} {pn : ℕ → ℝ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (hp_lim : Tendsto pn atTop (𝓝 P.p))
    (hm_lim : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr P.p)))
    (hq_ub : ∀ᶠ n : ℕ in atTop,
      (qn n : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ (h0 h1 : ℕ) (E₀ : ℝ),
      h0 ≤ m n →
      (h1 : ℝ) ≤ (81 / 100 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) →
      0 ≤ E₀ → E₀ / ((d n : ℝ) ^ P.k) ≤ (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) →
      4 * (qn n : ℝ) * E₀ *
        ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
          condTEq n (d n) P.k h0 h1 (pn n) S' *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
        1 / (16 * (n : ℝ) ^ 2) := by
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hα_pos : 0 < P.α := P.alpha_pos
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
      n hmn_u hpn_u hqu hN hd_g hld hp0' hp1' h2kn hn4
  rcases hN with ⟨hn_1, hn_ln, hn_ln2, hn_2k, hn_25, hd_q4, _hn_q4, hn_q5,
    _hd_k4, _hn_5, hn_A1, hn_A2c, hn_A1c, hd_k10⟩
  intro h0 h1 E₀ hh0_le hh1_le hE₀_nn hE₀_div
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
    collA_hh0_exp P hε₁_pos hε₁_small (by omega : 2 ≤ n) hkn hSn1 hS_eps hld_pos hpn_nn
      hpn_u.le hh0_le hmn_le
  have hh1_exp : ∀ S' : ℕ, S' ≤ n - 1 →
      (1 + pn n / (1 - pn n) *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ^ h1 ≤
        Real.exp ((S' : ℝ) * ((1 / 40 : ℝ) * Real.log (d n : ℝ))) := fun S' hSn1 =>
    collA_hh1_exp P hkn hSn1 hld_pos hpn_nn hpn_u.le hh1_le hn_1
  have hpeel :
      ∑ S' ∈ (Finset.Icc (P.k - 1) (n - 2)).filter
            (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        condTEq n (d n) P.k h0 h1 (pn n) S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      condTEq n (d n) P.k h0 h1 (pn n) (P.k - 1) *
        ((Nat.choose (P.k - 1) (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) +
      ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        condTEq n (d n) P.k h0 h1 (pn n) S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) := by
    have hsub : (Finset.Icc (P.k - 1) (n - 2)).filter
        (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)) ⊆
        insert (P.k - 1) ((Finset.Icc P.k (n - 2)).filter
          (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ))) := by
      intro S' hS'
      rw [Finset.mem_filter, Finset.mem_Icc] at hS'
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      by_cases hEq : S' = P.k - 1
      · exact Or.inl hEq
      · exact Or.inr ⟨⟨by have := P.hk; omega, hS'.1.2⟩, hS'.2⟩
    have hsum1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun S' : ℕ => condTEq n (d n) P.k h0 h1 (pn n) S' *
        ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) hsub
      (fun S' _ _ => by simp only [condTEq_eq]; positivity)
    rw [Finset.sum_insert (by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := P.hk; omega)] at hsum1
    exact hsum1
  have hColl_km1 := collA_km1_le P (h0 := h0) hkn hd_pos h1md_nn hld_pos hpn_nn hE₀_nn hE₀_div
    hqu hd_k10 hh1_exp
  have hColl_rest : 4 * (qn n : ℝ) * E₀ *
      ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
        condTEq n (d n) P.k h0 h1 (pn n) S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) ≤
      1 / (32 * (n : ℝ) ^ 2) := by
    by_cases hfast : 2 * Real.log (n : ℝ) ≤ Real.log (d n : ℝ)
    · exact collA_fast P hkn hd_pos h1md_nn hln_pos hld_pos hfast hpn_nn hE₀_nn hE₀_div hqu
        hn_ln hd_q4 hd_k10 hh0_exp hh1_exp
    · push Not at hfast
      have hq_2n : (qn n : ℝ) ≤ 2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hfast.le
          (show 0 ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ)) by positivity)
        have h2 : (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ)) * (2 * Real.log (n : ℝ)) ≤
            2 * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) := by
          have : 0 ≤ (P.k : ℝ) * Real.log (n : ℝ) := by positivity
          nlinarith
        linarith
      have hslow : ∀ S' : ℕ, S' ≤ n - 1 → (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
          (h0 : ℝ) * (pn n / (1 - pn n) *
            ((Nat.choose S' P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) +
          (h1 : ℝ) * (pn n / (1 - pn n) *
            ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) ≤
          1 / (256 * (n : ℝ) ^ 2) := fun S' hSn1 hS_sq =>
        collA_hslow_small P hn4 hkn hSn1 hS_sq hld hfast hpn_nn hpn_u.le hh0_le hmn_le
          hh1_le hn_A1
      have hCA1 := collA_slow_A1 P (ε₁ := ε₁) hkn hd_g hd_pos h1md_nn hpn_nn hE₀_nn hE₀_div
        hq_2n hn_A1c hslow
      have hCA2 := collA_slow_A2 P (ε₁ := ε₁) hkn hd_ge1 hd_pos h1md_nn hln_pos hld_pos hld
        hfast hpn_nn hE₀_nn hE₀_div hq_2n hn_ln2 hn_2k hn_25 hn_q5 hn_A2c hh0_exp hh1_exp
      have hsplit := Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc P.k (n - 2)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)))
        (fun S' : ℕ => (S' : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
        (fun S' : ℕ => E₀ * (condTEq n (d n) P.k h0 h1 (pn n) S' *
          ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))))
      simp_rw [not_le] at hsplit
      have hrew : 4 * (qn n : ℝ) * E₀ *
          ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
            condTEq n (d n) P.k h0 h1 (pn n) S' *
              ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ)) =
          4 * (qn n : ℝ) *
          ∑ S' ∈ (Finset.Icc P.k (n - 2)).filter (fun S' : ℕ => (S' : ℝ) ≤ ε₁ * ((n - 1 : ℕ) : ℝ)),
            E₀ * (condTEq n (d n) P.k h0 h1 (pn n) S' *
              ((Nat.choose S' (P.k - 1) : ℝ) / (Nat.choose (n - 1) (P.k - 1) : ℝ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, ← hsplit, mul_add]
      have hfrac : (1 : ℝ) / (64 * (n : ℝ) ^ 2) + 1 / (64 * (n : ℝ) ^ 2) =
          1 / (32 * (n : ℝ) ^ 2) := by
        rw [show (1 : ℝ) / (64 * (n : ℝ) ^ 2) = (1 / 64) / (n : ℝ) ^ 2 by ring,
          show (1 : ℝ) / (32 * (n : ℝ) ^ 2) = (1 / 32) / (n : ℝ) ^ 2 by ring]
        ring
      linarith
  have hmul_peel := mul_le_mul_of_nonneg_left hpeel (show 0 ≤ 4 * (qn n : ℝ) * E₀ by positivity)
  rw [mul_add] at hmul_peel
  have hfrac2 : (1 : ℝ) / (32 * (n : ℝ) ^ 2) + 1 / (32 * (n : ℝ) ^ 2) =
      1 / (16 * (n : ℝ) ^ 2) := by
    rw [show (1 : ℝ) / (32 * (n : ℝ) ^ 2) = (1 / 32) / (n : ℝ) ^ 2 by ring,
      show (1 : ℝ) / (16 * (n : ℝ) ^ 2) = (1 / 16) / (n : ℝ) ^ 2 by ring]
    ring
  linarith

end Papers.arxiv_2302_09512
