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
public import Papers.arxiv_2302_09512.SecondMoment
public import Papers.arxiv_2302_09512.SelfUnsatCond

import Papers.arxiv_2302_09512.Moments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Range Helpers for Lemma 2.4 (`arXiv:2302.09512v9`)

This module provides the elementary binomial/exponential helpers and the Range-A, Range-B, and
Range-C asymptotic estimates for `condTEq` and `condTNe` used by `lemma_selfunsat` in `SelfUnsat`.

## Main results

* `condTEq_rangeC_le`, `condTNe_rangeC_le`: exact Range-C factorizations.
* `rangeB_pointwise_rpow`: pointwise exponential decay on Range B.
* `rangeC_factor_rpow`: uniform Range-C decay across all good degree sets `J`.
* `cond_rangeA_var_coll_le`: unified Range-A variance and collision bounds for all `ModelRBParams`
  and all domain sequences `d_n ≥ n^α` (both polynomial and super-polynomial).
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-! ### Elementary Binomial and Exponential Helpers -/

/-- For `1 ≤ r < m`, `m ≤ Nat.choose m r`. -/
theorem choose_ge_self_of_pos_lt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    m ≤ Nat.choose m r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrm) with rfl | hlt
      · simp
      · have h1 := ih (by omega : 1 ≤ r - 1) (by omega)
        have h2 := ih (by omega : 1 ≤ r) hlt
        have hrec : Nat.choose (m + 1) r = Nat.choose m (r - 1) + Nat.choose m r := by
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          simpa using Nat.choose_succ_succ m r'
        omega

/-- Convexity bound: `exp t - 1 ≤ 2 * t` for `0 ≤ t ≤ 1`. -/
theorem exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  nlinarith [Real.exp_one_lt_d9]

/-- Range-C algebraic factorization for `condTEq`. -/
theorem condTEq_rangeC_le {n d k h0 h1 j : ℕ} {p : ℝ}
    (hd : 1 ≤ d) (hj : j ≤ n - 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    condTEq n d k h0 h1 p (n - 1 - j) ≤
      ((d : ℝ) ^ n * (1 - p) ^ (h0 + h1))⁻¹ *
        ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
          (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1mp : 0 < 1 - p := by linarith
  have hq1_le : (Nat.choose (n - 1 - j) (k - 1) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ) ≤ 1 := by
    by_cases h0c : Nat.choose (n - 1) (k - 1) = 0
    · simp [h0c]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0c)]
      exact_mod_cast Nat.choose_le_choose (k - 1) (Nat.sub_le (n - 1) j)
  have h1_le : (1 + p / (1 - p) * ((Nat.choose (n - 1 - j) (k - 1) : ℝ) /
      (Nat.choose (n - 1) (k - 1) : ℝ))) ^ h1 ≤ ((1 - p) ^ h1)⁻¹ := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ h1
    have hmul : p / (1 - p) * ((Nat.choose (n - 1 - j) (k - 1) : ℝ) /
        (Nat.choose (n - 1) (k - 1) : ℝ)) ≤ p / (1 - p) * 1 :=
      mul_le_mul_of_nonneg_left hq1_le (by positivity)
    have hEq : 1 + p / (1 - p) * 1 = (1 - p)⁻¹ := by field_simp; ring
    linarith
  have h0_eq : (1 + p / (1 - p) * ((Nat.choose (n - 1 - j) k : ℝ) /
      (Nat.choose (n - 1) k : ℝ))) ^ h0 =
      ((1 - p) ^ h0)⁻¹ *
        (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 := by
    rw [← inv_pow, ← mul_pow]; congr 1; field_simp; ring
  have hd_le : (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ (n - 1 - (n - 1 - j)) *
      (1 / (d : ℝ)) ^ (n - 1 - j) ≤ ((d : ℝ) ^ n)⁻¹ * ((d : ℝ) - 1) ^ j := by
    rw [Nat.sub_sub_self hj]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.zero_sub, Nat.sub_zero, pow_zero, mul_one, inv_one]
      exact div_le_one_of_le₀ (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd) hd_pos.le
    · refine le_of_eq ?_
      have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
      have hn_split : n = 1 + j + (n - 1 - j) := by omega
      rw [h1d, div_pow, one_div, inv_pow]
      conv_rhs => rw [hn_split]
      rw [pow_add, pow_add, pow_one]
      field_simp
  simp only [condTEq_eq]
  rw [Nat.choose_symm hj]
  have hnn : 0 ≤ (Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
      (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 := by
    have hd1 : 0 ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hq0 : 0 ≤ (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ) := by positivity
    have hbase : 0 ≤ 1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ)) := by
      nlinarith
    positivity
  have hmain : (1 / (d : ℝ)) * (Nat.choose (n - 1) j : ℝ) *
      (1 - 1 / (d : ℝ)) ^ (n - 1 - (n - 1 - j)) * (1 / (d : ℝ)) ^ (n - 1 - j) *
      (1 + p / (1 - p) * ((Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 ≤
      (((d : ℝ) ^ n)⁻¹ * ((1 - p) ^ h0)⁻¹) *
        ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
          (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0) := by
    rw [h0_eq]
    have hfac_nn : 0 ≤ (Nat.choose (n - 1) j : ℝ) * (((1 - p) ^ h0)⁻¹ *
        (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0) := by
      have hq0 : 0 ≤ (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ) := by positivity
      have hbase :
          0 ≤ 1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ)) := by
        nlinarith
      positivity
    calc _ = ((1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ (n - 1 - (n - 1 - j)) *
            (1 / (d : ℝ)) ^ (n - 1 - j)) * ((Nat.choose (n - 1) j : ℝ) * (((1 - p) ^ h0)⁻¹ *
            (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) /
              (Nat.choose (n - 1) k : ℝ))) ^ h0)) := by ring
      _ ≤ (((d : ℝ) ^ n)⁻¹ * ((d : ℝ) - 1) ^ j) * ((Nat.choose (n - 1) j : ℝ) *
            (((1 - p) ^ h0)⁻¹ * (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) /
              (Nat.choose (n - 1) k : ℝ))) ^ h0)) := mul_le_mul_of_nonneg_right hd_le hfac_nn
      _ = _ := by ring
  calc _ ≤ (((d : ℝ) ^ n)⁻¹ * ((1 - p) ^ h0)⁻¹) *
          ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
            (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0) *
          ((1 - p) ^ h1)⁻¹ :=
        mul_le_mul hmain h1_le (by positivity) (by positivity)
    _ = _ := by rw [pow_add, mul_inv, mul_inv]; ring

/-- Range-C algebraic factorization for `condTNe`. -/
theorem condTNe_rangeC_le {n d k h0 h1 j : ℕ} {p : ℝ}
    (hd : 1 ≤ d) (hj : j ≤ n - 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    condTNe n d k h0 p (n - 1 - j) ≤
      ((d : ℝ) / ((d : ℝ) ^ n * (1 - p) ^ (h0 + h1))) *
        ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
          (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1mp : 0 < 1 - p := by linarith
  have h0_eq : (1 + p / (1 - p) * ((Nat.choose (n - 1 - j) k : ℝ) /
      (Nat.choose (n - 1) k : ℝ))) ^ h0 =
      ((1 - p) ^ h0)⁻¹ *
        (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 := by
    rw [← inv_pow, ← mul_pow]; congr 1; field_simp; ring
  have hd_le : (1 - 1 / (d : ℝ)) ^ (n - 1 - (n - 1 - j)) * (1 / (d : ℝ)) ^ (n - 1 - j) ≤
      (d : ℝ) * ((d : ℝ) ^ n)⁻¹ * ((d : ℝ) - 1) ^ j := by
    rw [Nat.sub_sub_self hj]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.zero_sub, Nat.sub_zero, pow_zero, mul_one, inv_one]
      exact_mod_cast hd
    · refine le_of_eq ?_
      have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
      have hn_split : n = 1 + j + (n - 1 - j) := by omega
      rw [h1d, div_pow, one_div, inv_pow]
      conv_rhs => rw [hn_split]
      rw [pow_add, pow_add, pow_one]
      field_simp
  have h1md_le : 1 - 1 / (d : ℝ) ≤ 1 := by linarith [div_pos zero_lt_one hd_pos]
  have h1md_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le
    linarith
  have h1mp_pow : ((1 - p) ^ h0)⁻¹ ≤ ((1 - p) ^ (h0 + h1))⁻¹ := by
    refine inv_anti₀ (pow_pos h1mp _) ?_
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg h1mp.le h0) (pow_le_one₀ h1mp.le (by linarith))
  simp only [condTNe_eq]
  rw [Nat.choose_symm hj, h0_eq]
  have hnn : 0 ≤ (Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
      (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0 := by
    have hd1 : 0 ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hq0 : 0 ≤ (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ) := by positivity
    have hbase : 0 ≤ 1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ)) := by
      nlinarith
    positivity
  have hrew : (1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) j : ℝ) *
      (1 - 1 / (d : ℝ)) ^ (n - 1 - (n - 1 - j)) * (1 / (d : ℝ)) ^ (n - 1 - j) *
      (((1 - p) ^ h0)⁻¹ * (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) /
        (Nat.choose (n - 1) k : ℝ))) ^ h0) ≤
      (1 - 1 / (d : ℝ)) * ((d : ℝ) * ((d : ℝ) ^ n)⁻¹ * ((1 - p) ^ h0)⁻¹) *
        ((Nat.choose (n - 1) j : ℝ) * ((d : ℝ) - 1) ^ j *
          (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0) := by
    have hfac_nn : 0 ≤ (1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) j : ℝ) * (((1 - p) ^ h0)⁻¹ *
        (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ))) ^ h0) := by
      have hq0 : 0 ≤ (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ) := by positivity
      have hbase :
          0 ≤ 1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) / (Nat.choose (n - 1) k : ℝ)) := by
        nlinarith
      positivity
    calc _ = ((1 - 1 / (d : ℝ)) ^ (n - 1 - (n - 1 - j)) * (1 / (d : ℝ)) ^ (n - 1 - j)) *
            ((1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) j : ℝ) * (((1 - p) ^ h0)⁻¹ *
            (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) /
              (Nat.choose (n - 1) k : ℝ))) ^ h0)) := by ring
      _ ≤ ((d : ℝ) * ((d : ℝ) ^ n)⁻¹ * ((d : ℝ) - 1) ^ j) *
            ((1 - 1 / (d : ℝ)) * (Nat.choose (n - 1) j : ℝ) * (((1 - p) ^ h0)⁻¹ *
            (1 - p * (1 - (Nat.choose (n - 1 - j) k : ℝ) /
              (Nat.choose (n - 1) k : ℝ))) ^ h0)) := mul_le_mul_of_nonneg_right hd_le hfac_nn
      _ = _ := by ring
  have hcoef : (1 - 1 / (d : ℝ)) * ((d : ℝ) * ((d : ℝ) ^ n)⁻¹ * ((1 - p) ^ h0)⁻¹) ≤
      (d : ℝ) / ((d : ℝ) ^ n * (1 - p) ^ (h0 + h1)) := by
    have h1 : (1 - 1 / (d : ℝ)) * ((d : ℝ) * ((d : ℝ) ^ n)⁻¹ * ((1 - p) ^ h0)⁻¹) ≤
        1 * ((d : ℝ) * ((d : ℝ) ^ n)⁻¹ * ((1 - p) ^ (h0 + h1))⁻¹) :=
      mul_le_mul h1md_le (mul_le_mul_of_nonneg_left h1mp_pow (by positivity))
        (by positivity) (by norm_num)
    refine h1.trans_eq ?_
    rw [one_mul, div_eq_mul_inv, mul_inv]; ring
  exact hrew.trans (mul_le_mul_of_nonneg_right hcoef hnn)

/-! ### Range-B and Range-C Asymptotic Bounds -/

/-- Pointwise Range-B bound for `modelRBG (n - 1) (d n) k (m n) (pn n) S'`. -/
theorem rangeB_pointwise_rpow {k : ℕ} {p c₀ a b : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp1 : p < 1) (hkp : 1 / (1 - p) ≤ (k : ℝ)) (ha0 : 0 < a) (hb1 : b ≤ 1) (hc₀ : 0 < c₀)
    (hmax : max (modelRBF k p (rCr p) a) (modelRBF k p (rCr p) b) ≤ -c₀)
    {d m : ℕ → ℕ} {pn : ℕ → ℝ}
    (hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop)
    (hp_lim : Tendsto pn atTop (𝓝 p))
    (hm_lim : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr p))) :
    ∀ᶠ n : ℕ in atTop, ∀ S' : ℕ, S' ≤ n - 1 →
      a * ((n - 1 : ℕ) : ℝ) ≤ (S' : ℝ) → (S' : ℝ) ≤ b * ((n - 1 : ℕ) : ℝ) →
      modelRBG (n - 1) (d n) k (m n) (pn n) S' ≤ (2 * (d n : ℝ) ^ (-c₀ / 2)) ^ (n - 1) := by
  have h1mp : 0 < 1 - p := by linarith
  have hrcr_pos : 0 < rCr p := by
    rw [rCr_eq]
    exact div_pos zero_lt_one (by have := Real.log_neg h1mp (by linarith); linarith)
  have hm_nm1 : Tendsto (fun n : ℕ => (m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr p)) := by
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop :=
          (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).congr'
            (eventually_ge_atTop 1 |>.mono fun n hn => by simp [Nat.cast_sub hn]; ring)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsub)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hne ⊢
      field_simp; ring
    have hprod := hm_lim.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hne1 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hne2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
    field_simp
  have hpn_mem : ∀ᶠ n : ℕ in atTop, 0 < pn n ∧ pn n < 1 :=
    (hp_lim.eventually (lt_mem_nhds hp0)).and (hp_lim.eventually (gt_mem_nhds hp1))
  have hunif_ev : ∀ᶠ n : ℕ in atTop,
      ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
        Real.log ((1 + pn n / (1 - pn n)) / (1 + p / (1 - p))) ≤ c₀ / 8 ∧
      |((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) - rCr p| *
        Real.log (1 + p / (1 - p)) ≤ c₀ / 8 := by
    have hratio_lim : Tendsto (fun n : ℕ =>
        (1 + pn n / (1 - pn n)) / (1 + p / (1 - p))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 + pn n / (1 - pn n)) atTop (𝓝 (1 + p / (1 - p))) :=
        tendsto_const_nhds.add (hp_lim.div (tendsto_const_nhds.sub hp_lim) h1mp.ne')
      simpa [div_self (show (1 + p / (1 - p) : ℝ) ≠ 0 by positivity)] using
        h1.div_const (1 + p / (1 - p))
    have hlog_lim : Tendsto (fun n : ℕ =>
        Real.log ((1 + pn n / (1 - pn n)) / (1 + p / (1 - p)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_lim
    have ht1 : Tendsto (fun n : ℕ =>
        ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
          Real.log ((1 + pn n / (1 - pn n)) / (1 + p / (1 - p)))) atTop (𝓝 0) := by
      simpa using hm_nm1.mul hlog_lim
    have ht2 : Tendsto (fun n : ℕ =>
        |((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) - rCr p| *
          Real.log (1 + p / (1 - p))) atTop (𝓝 0) := by
      simpa using ((hm_nm1.sub (tendsto_const_nhds (x := rCr p))).abs).mul_const
        (Real.log (1 + p / (1 - p)))
    exact ((ht1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ / 8))).mono
      fun _ h => h.le).and ((ht2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ / 8))).mono
        fun _ h => h.le)
  have hmn_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ (m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ)) :=
    (hm_nm1.eventually (lt_mem_nhds hrcr_pos)).mono fun _ h => h.le
  have hd_gt1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (d n : ℝ) :=
    hd_atTop.eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hd_gt1, hpn_mem, hunif_ev, hmn_nn,
    eventually_ge_atTop (k + 1), eventually_ge_atTop 3] with n hd2 hpm hunif hmn0 hkn1 hn3
  intro S' hSn hSa hSb
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by linarith
  have hd_ge1 : 1 ≤ d n := by exact_mod_cast (show (1 : ℝ) ≤ (d n : ℝ) by linarith)
  have hld_pos : 0 < Real.log (d n : ℝ) := Real.log_pos (by linarith)
  set s := (S' : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hs_lo : a ≤ s := (le_div_iff₀ hn1_pos).mpr hSa
  have hs_hi : s ≤ b := (div_le_iff₀ hn1_pos).mpr hSb
  have hs_pos : 0 < s := lt_of_lt_of_le ha0 hs_lo
  have hG1 := modelRBG_le_pow (m := m n) (by omega : k ≤ n - 1) hSn (by omega) hd_ge1 hpm.1.le hpm.2
  have h1d_le1 : (1 - 1 / (d n : ℝ)) ^ (n - 1 - S') ≤ 1 :=
    pow_le_one₀ (by rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1)
      (by linarith [div_pos zero_lt_one hd_pos])
  have hch_le : (Nat.choose (n - 1) S' : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast (Finset.single_le_sum (f := fun j => Nat.choose (n - 1) j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hSn))).trans_eq
      (Nat.sum_range_choose (n - 1))
  have hlog_final :
      ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
          Real.log (1 + pn n / (1 - pn n) * s ^ k) ≤
        rCr p * Real.log (1 + p / (1 - p) * s ^ k) + c₀ / 4 := by
    have hstep1 :
        ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
            Real.log (1 + pn n / (1 - pn n) * s ^ k) ≤
          ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
            Real.log (1 + p / (1 - p) * s ^ k) + c₀ / 8 := by
      by_cases hcmp : pn n / (1 - pn n) ≤ p / (1 - p)
      · have hle : 1 + pn n / (1 - pn n) * s ^ k ≤ 1 + p / (1 - p) * s ^ k := by gcongr
        have hll := Real.log_le_log (by have := hpm.1; have := hpm.2; positivity) hle
        linarith [mul_le_mul_of_nonneg_left hll hmn0]
      · push Not at hcmp
        have hfrac : (1 + pn n / (1 - pn n) * s ^ k) / (1 + p / (1 - p) * s ^ k) ≤
            (1 + pn n / (1 - pn n)) / (1 + p / (1 - p)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsk : s ^ k ≤ 1 := pow_le_one₀ hs_pos.le (hs_hi.trans hb1)
          nlinarith
        have hll := Real.log_le_log (by have := hpm.1; have := hpm.2; positivity) hfrac
        rw [Real.log_div (by have := hpm.1; have := hpm.2; positivity) (by positivity)] at hll
        linarith [mul_le_mul_of_nonneg_left hll hmn0, hunif.1]
    have hstep2 :
        ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
            Real.log (1 + p / (1 - p) * s ^ k) ≤
          rCr p * Real.log (1 + p / (1 - p) * s ^ k) + c₀ / 8 := by
      have hlog_nn : 0 ≤ Real.log (1 + p / (1 - p) * s ^ k) :=
        Real.log_nonneg (by linarith [show 0 ≤ p / (1 - p) * s ^ k by positivity])
      have hlog_ub : Real.log (1 + p / (1 - p) * s ^ k) ≤ Real.log (1 + p / (1 - p)) := by
        refine Real.log_le_log (by positivity) ?_
        have hsk : s ^ k ≤ 1 := pow_le_one₀ hs_pos.le (hs_hi.trans hb1)
        nlinarith [div_pos hp0 h1mp]
      have hdiff : ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ)) - rCr p) *
          Real.log (1 + p / (1 - p) * s ^ k) ≤
          |((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) - rCr p| *
            Real.log (1 + p / (1 - p)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) hlog_nn).trans
          (mul_le_mul_of_nonneg_left hlog_ub (abs_nonneg _))
      linarith [hunif.2]
    linarith
  have hf_le : modelRBF k p (rCr p) s ≤ -c₀ :=
    (modelRBF_le_max_endpoints hk hp0 hp1 hkp hrcr_pos ha0.le hb1 hs_lo hs_hi).trans hmax
  have hpow_bound : (1 / (d n : ℝ)) ^ S' *
      (1 + pn n / (1 - pn n) * s ^ k) ^ (m n) ≤ ((d n : ℝ) ^ (-c₀ / 2)) ^ (n - 1) := by
    have hpos_base : 0 < 1 + pn n / (1 - pn n) * s ^ k := by
      have := hpm.1; have := hpm.2; positivity
    rw [one_div, inv_pow, ← Real.rpow_natCast (d n : ℝ) S', ← Real.rpow_neg hd_pos.le,
      ← Real.rpow_natCast (1 + pn n / (1 - pn n) * s ^ k) (m n),
      Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hpos_base, ← Real.exp_add,
      ← Real.rpow_natCast ((d n : ℝ) ^ (-c₀ / 2)) (n - 1), ← Real.rpow_mul hd_pos.le,
      Real.rpow_def_of_pos hd_pos]
    refine Real.exp_le_exp.mpr ?_
    have hS_eq : (S' : ℝ) = s * ((n - 1 : ℕ) : ℝ) := by simp only [s]; field_simp [hn1_pos.ne']
    have hm_eq : (m n : ℝ) = ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
        (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ)) := by field_simp [hn1_pos.ne', hld_pos.ne']
    have hLHS_rew : Real.log (d n : ℝ) * -(S' : ℝ) +
        Real.log (1 + pn n / (1 - pn n) * s ^ k) * (m n : ℝ) =
        (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ)) *
          (-s + ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
            Real.log (1 + pn n / (1 - pn n) * s ^ k)) := by
      rw [hS_eq]
      conv_lhs => rw [hm_eq]
      ring
    rw [hLHS_rew]
    have hinner : -s + ((m n : ℝ) / (((n - 1 : ℕ) : ℝ) * Real.log (d n : ℝ))) *
        Real.log (1 + pn n / (1 - pn n) * s ^ k) ≤ -c₀ / 2 := by
      simp only [modelRBF_eq] at hf_le; linarith
    linarith [mul_le_mul_of_nonneg_left hinner (mul_pos hn1_pos hld_pos).le]
  calc modelRBG (n - 1) (d n) k (m n) (pn n) S'
      ≤ (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - 1 - S') *
          (1 / (d n : ℝ)) ^ S' * (1 + pn n / (1 - pn n) * s ^ k) ^ (m n) := hG1
    _ ≤ (2 : ℝ) ^ (n - 1) * 1 *
          ((1 / (d n : ℝ)) ^ S' * (1 + pn n / (1 - pn n) * s ^ k) ^ (m n)) := by
        have hnn2 : 0 ≤ (1 / (d n : ℝ)) ^ S' * (1 + pn n / (1 - pn n) * s ^ k) ^ (m n) := by
          have := hpm.1; have := hpm.2; positivity
        have h1 : (Nat.choose (n - 1) S' : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - 1 - S') ≤
            (2 : ℝ) ^ (n - 1) * 1 :=
          mul_le_mul hch_le h1d_le1 (by
            have : 0 ≤ 1 - 1 / (d n : ℝ) := by
              rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1
            positivity) (by positivity)
        linarith [mul_le_mul_of_nonneg_right h1 hnn2]
    _ ≤ (2 : ℝ) ^ (n - 1) * ((d n : ℝ) ^ (-c₀ / 2)) ^ (n - 1) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow_bound (by positivity)
    _ = (2 * (d n : ℝ) ^ (-c₀ / 2)) ^ (n - 1) := by rw [mul_pow]

/-- Uniform Range-C decay bound for the conditional factor `F(j)` over all `h0` with
`(m n) - (3/2) * μ_n ≤ h0`. -/
theorem rangeC_factor_rpow (P : ModelRBParams) {ε₂ : ℝ} (hε₂_pos : 0 < ε₂)
    (hε₂_half : ε₂ < 1 / 2)
    (hε₂_small : 1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1) <
      omega P.α P.p P.k / (2 * P.α))
    {d m : ℕ → ℕ} {pn : ℕ → ℝ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (hp_lim : Tendsto pn atTop (𝓝 P.p))
    (hm_lim : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr P.p))) :
    ∀ᶠ n : ℕ in atTop, ∀ (h0 j : ℕ),
      (m n : ℝ) - (3 / 2 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) ≤ (h0 : ℝ) →
      j ≤ n - 1 → (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 - j : ℕ) : ℝ) →
      (Nat.choose (n - 1) j : ℝ) * ((d n : ℝ) - 1) ^ j *
        (1 - pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
          (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        ((d n : ℝ) ^ (omega P.α P.p P.k / (4 * P.α))) ^ j := by
  have hα_pos : 0 < P.α := P.alpha_pos
  have hω_neg : omega P.α P.p P.k < 0 := P.hω
  have hlogd_ge : ∀ᶠ n : ℕ in atTop, P.α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos P.α) hdn
    rwa [Real.log_rpow hn_pos] at hlog
  have hcoeff_ev : ∀ᶠ n : ℕ in atTop,
      1 / P.α + 1 - ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
        (1 - (3 / 2 : ℝ) * (P.k : ℝ) / (n : ℝ)) * pn n * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1) ≤
      omega P.α P.p P.k / (4 * P.α) := by
    have hfac : Tendsto (fun n : ℕ => 1 - (3 / 2 : ℝ) * (P.k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hlim : Tendsto (fun n : ℕ =>
        1 / P.α + 1 - ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
          (1 - (3 / 2 : ℝ) * (P.k : ℝ) / (n : ℝ)) * pn n * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1))
        atTop (𝓝 (1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1))) := by
      have h1 := (((hm_lim.mul hfac).mul hp_lim).mul_const (P.k : ℝ)).mul_const ((1 - ε₂) ^ (P.k -
        1))
      simpa using tendsto_const_nhds.sub h1
    have hlt : 1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1) <
        omega P.α P.p P.k / (4 * P.α) := by
      refine hε₂_small.trans ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact (hlim.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
  filter_upwards [hd_ge, hlogd_ge, hp_lim.eventually (lt_mem_nhds P.hp0),
    hp_lim.eventually (gt_mem_nhds P.hp1), hcoeff_ev,
    eventually_ge_atTop (2 * P.k), eventually_ge_atTop 3] with n hdn hld hp0' hp1' hcoeff h2kn hn3
  intro h0 j hh0 hjn hS_ge
  have hkn1 : P.k + 1 ≤ n := by have := P.hk; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
  have hd_ge1 : 1 ≤ d n := by
    exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hld_pos : 0 < Real.log (d n : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hld
  have hj_le : (j : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ ε₂ := by
    rw [div_le_iff₀ hn1_pos]
    have h1 : (1 - ε₂) * ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - (j : ℝ) := by
      rw [← Nat.cast_sub hjn]; exact hS_ge
    linarith
  have hq_le : (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ) ≤
      (1 - (j : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ P.k := by
    have h1 := choose_div_choose_le_pow (by omega : P.k ≤ n - 1) (Nat.sub_le (n - 1) j) (by omega)
    have h2 : ((n - 1 - j : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 - (j : ℝ) / ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjn]; field_simp [hn1_pos.ne']
    rwa [h2] at h1
  have h1mq_ge : (P.k : ℝ) * ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) * (1 - ε₂) ^ (P.k - 1) ≤
      1 - (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ) := by
    have hstep1 := one_sub_one_sub_pow_ge (by have := P.hk; omega : 1 ≤ P.k)
      (show 0 ≤ (j : ℝ) / ((n - 1 : ℕ) : ℝ) by positivity) (hj_le.trans (by linarith))
    have hstep2 : (1 - ε₂) ^ (P.k - 1) ≤ (1 - (j : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (P.k - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (P.k - 1)
    have hstep3 := mul_le_mul_of_nonneg_left hstep2
      (show 0 ≤ (P.k : ℝ) * ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) by positivity)
    linarith
  have hbase_nn : 0 ≤ 1 - pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
      (Nat.choose (n - 1) P.k : ℝ)) := by
    have hq0 : 0 ≤ (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ) := by positivity
    nlinarith [hp0', hp1']
  have hpow_exp :
      (1 - pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))) ^ h0 ≤
        Real.exp (-(h0 : ℝ) * pn n * (P.k : ℝ) * ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          (1 - ε₂) ^ (P.k - 1)) := by
    have h1 : 1 - pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ)) ≤
        Real.exp (-(pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
          (Nat.choose (n - 1) P.k : ℝ)))) := by
      linarith [Real.add_one_le_exp
        (-(pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) / (Nat.choose (n - 1) P.k : ℝ))))]
    calc _ ≤ (Real.exp (-(pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
            (Nat.choose (n - 1) P.k : ℝ))))) ^ h0 := pow_le_pow_left₀ hbase_nn h1 h0
      _ = Real.exp (-(h0 : ℝ) * (pn n * (1 - (Nat.choose (n - 1 - j) P.k : ℝ) /
            (Nat.choose (n - 1) P.k : ℝ)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
            linarith [mul_le_mul_of_nonneg_left h1mq_ge
              (mul_nonneg (Nat.cast_nonneg h0) hp0'.le)])
  have hch_nd : (Nat.choose (n - 1) j : ℝ) * ((d n : ℝ) - 1) ^ j ≤
      Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ))) := by
    have h1 : (Nat.choose (n - 1) j : ℝ) ≤ (n : ℝ) ^ j := by
      have h2 : Nat.choose (n - 1) j ≤ Nat.descFactorial (n - 1) j := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
      have h3 : Nat.descFactorial (n - 1) j ≤ (n - 1) ^ j := Nat.descFactorial_le_pow (n - 1) j
      have h4 : (n - 1) ^ j ≤ n ^ j := Nat.pow_le_pow_left (Nat.sub_le n 1) j
      exact_mod_cast (h2.trans h3).trans h4
    have hd1_le : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd_ge1
    have hd1_nn : (0 : ℝ) ≤ (d n : ℝ) - 1 := by linarith
    have h2 : ((d n : ℝ) - 1) ^ j ≤ (d n : ℝ) ^ j :=
      pow_le_pow_left₀ hd1_nn (by linarith) j
    calc _ ≤ (n : ℝ) ^ j * (d n : ℝ) ^ j :=
          mul_le_mul h1 h2 (pow_nonneg hd1_nn j) (by positivity)
      _ = ((n : ℝ) * (d n : ℝ)) ^ j := by rw [mul_pow]
      _ = Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ))) := by
          rw [← Real.exp_log (mul_pos hn_pos hd_pos), ← Real.exp_nat_mul,
            Real.log_mul hn_pos.ne' hd_pos.ne']
  have hratio_h0 :
      ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
          (1 - (3 / 2 : ℝ) * (P.k : ℝ) / (n : ℝ)) * Real.log (d n : ℝ) ≤
        (h0 : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    have hle1 : ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
        (1 - (3 / 2 : ℝ) * (P.k : ℝ) / (n : ℝ)) * Real.log (d n : ℝ) =
        ((m n : ℝ) - (3 / 2 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))) / (n : ℝ) := by
      field_simp [hn_pos.ne', hld_pos.ne']
    rw [hle1]
    have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hdiv1 : ((m n : ℝ) - (3 / 2 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))) / (n : ℝ) ≤
        (h0 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hh0 hn_pos.le
    have hdiv2 : (h0 : ℝ) / (n : ℝ) ≤ (h0 : ℝ) / ((n - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg h0) hn1_pos hnm1_le
    exact hdiv1.trans hdiv2
  calc _ ≤ Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ))) *
          Real.exp (-(h0 : ℝ) * pn n * (P.k : ℝ) * ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            (1 - ε₂) ^ (P.k - 1)) :=
        mul_le_mul hch_nd hpow_exp (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ) -
          ((h0 : ℝ) / ((n - 1 : ℕ) : ℝ)) * pn n * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1))) := by
        rw [← Real.exp_add]; congr 1; field_simp [hn1_pos.ne']; ring
    _ ≤ Real.exp ((j : ℝ) * (omega P.α P.p P.k / (4 * P.α) * Real.log (d n : ℝ))) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j))
        have hln : Real.log (n : ℝ) ≤ (1 / P.α) * Real.log (d n : ℝ) := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα_pos]; linarith
        have hmul_p :
            ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
              (1 - (3 / 2 : ℝ) * (P.k : ℝ) / (n : ℝ)) * Real.log (d n : ℝ) *
              (pn n * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1)) ≤
            ((h0 : ℝ) / ((n - 1 : ℕ) : ℝ)) * (pn n * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1)) :=
          mul_le_mul_of_nonneg_right hratio_h0 (by
            have := hp0'.le
            have : 0 ≤ 1 - ε₂ := by linarith
            positivity)
        have hcoeff_mul := mul_le_mul_of_nonneg_right hcoeff hld_pos.le
        linarith
    _ = ((d n : ℝ) ^ (omega P.α P.p P.k / (4 * P.α))) ^ j := by
        rw [Real.rpow_def_of_pos hd_pos, ← Real.exp_nat_mul]; congr 1; ring

/-! ### Shared Eventual Numeric Bounds for Range A -/

/-- Shared eventual numeric inequalities for Range-A variance and collision bounds. -/
theorem cond_rangeA_num_ev (P : ModelRBParams) {d : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1) / ((n - 1 : ℕ) : ℝ) ≤ 1 / 40 ∧
      (1 : ℝ) / Real.log (n : ℝ) ≤ 1 / 16 ∧
      (1 + Real.log 2) / Real.log (n : ℝ) ≤ 1 / 16 ∧
      (2 : ℝ) * (P.k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 2 ∧
      (25 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 2 ∧
      (d n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 ∧
      (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 ∧
      (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2 ∧
      (4 : ℝ) * (d n : ℝ) ^ (-(1 / 4 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) ∧
      (4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) ≤ 1 / (128 * (n : ℝ) ^ 2) ∧
      (16 : ℝ) * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (n : ℝ) * Real.log (n : ℝ) *
        ((2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ))) ≤ 1 / (256 * (n : ℝ) ^ 2) ∧
      (32 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) ≤
        1 / (64 * (n : ℝ) ^ 2) ∧
      (16 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
        (n : ℝ) ^ (-(45 : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) ∧
      (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) * Real.log (d n : ℝ) *
        (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (32 * (n : ℝ) ^ 2) := by
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hα_pos : 0 < P.α := P.alpha_pos
  have hαk_gt : 300 < P.α * (P.k : ℝ) := P.alpha_mul_k_gt
  have hlogd_ge : ∀ᶠ n : ℕ in atTop, P.α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos P.α) hdn
    rwa [Real.log_rpow hn_pos] at hlog
  have hlogd_atTop : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlogd_ge
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hα_pos)
  have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hd_ge ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop)
  have ht_sub : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn => by simp [Nat.cast_sub hn]; ring)
  have he1 : ∀ᶠ n : ℕ in atTop,
      (81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1) / ((n - 1 : ℕ) : ℝ) ≤ 1 / 40 :=
    ((tendsto_const_nhds.div_atTop ht_sub).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40))).mono fun _ h => h.le
  have he2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / Real.log (n : ℝ) ≤ 1 / 16 :=
    ((tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).mono fun _ h => h.le
  have he3 : ∀ᶠ n : ℕ in atTop, (1 + Real.log 2) / Real.log (n : ℝ) ≤ 1 / 16 :=
    ((tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).mono fun _ h => h.le
  have he4 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) * (P.k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 2 :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually
      (eventually_ge_atTop _)
  have he5 : ∀ᶠ n : ℕ in atTop, (25 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 2 :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually
      (eventually_ge_atTop _)
  have he6 : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hd_atTop).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have he7 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have he8 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2 :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have he9 : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) * (d n : ℝ) ^ (-(1 / 4 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdn_le : (d n : ℝ) ^ (-(1 / 4 : ℝ) * (P.k : ℝ)) ≤ (n : ℝ) ^ (-(75 : ℝ)) := by
      calc _ ≤ ((n : ℝ) ^ P.α) ^ (-(1 / 4 : ℝ) * (P.k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos P.α) hdn (by
              have := P.k_pos; linarith)
        _ = (n : ℝ) ^ (-(1 / 4 : ℝ) * (P.α * (P.k : ℝ))) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-(75 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have h75 : (4 : ℝ) * (n : ℝ) ^ (-(75 : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
      rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (75 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (73 : ℝ) by
        rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
          ← Real.rpow_add hn_pos]; norm_num]
      have h73 : (256 : ℝ) ≤ (n : ℝ) ^ (73 : ℝ) := by
        have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [show (n : ℝ) ^ (73 : ℝ) = (n : ℝ) ^ (73 : ℕ) from Real.rpow_natCast _ 73]
        calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
          _ ≤ (n : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2' 8
          _ ≤ (n : ℝ) ^ (73 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 : (4 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (73 : ℝ))⁻¹ ≤ (4 : ℝ) * ((n : ℝ) ^ 2 * 256)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith)) (by norm_num)
      have h2 : (4 : ℝ) * ((n : ℝ) ^ 2 * 256)⁻¹ = 1 / (64 * (n : ℝ) ^ 2) := by field_simp; ring
      linarith
    linarith
  have he10 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) ≤ 1 / (128 * (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 8] with n hn8
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn8' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
    rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 3 by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num]
    have h3 : (512 : ℝ) ≤ (n : ℝ) ^ 3 :=
      calc (512 : ℝ) = (8 : ℝ) ^ 3 := by norm_num
        _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn8' 3
    have h1 : (4 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ 3)⁻¹ ≤ (4 : ℝ) * ((n : ℝ) ^ 2 * 512)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith)) (by norm_num)
    have h2 : (4 : ℝ) * ((n : ℝ) ^ 2 * 512)⁻¹ = 1 / (128 * (n : ℝ) ^ 2) := by field_simp; ring
    linarith
  have he11 : ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (n : ℝ) * Real.log (n : ℝ) *
        ((2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ))) ≤ 1 / (256 * (n : ℝ) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-72 * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 72 (by norm_num)
    have h2 : Tendsto (fun n : ℕ =>
        (256 : ℝ) * (16 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (2 : ℝ) ^ (150 : ℕ)) *
          (Real.log (n : ℝ) * (n : ℝ) ^ (-(72 : ℝ)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-(72 : ℝ))) atTop (𝓝 0) := by
        refine (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        simp only [Function.comp_apply, Real.rpow_one]
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; congr 1; ring
      simpa using h3.const_mul _
    filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hlt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [le_div_iff₀ (by positivity)]
    have hp : (n : ℝ) * (n : ℝ) ^ (-(75 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (-(72 : ℝ)) := by
      have h2r : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by simp
      calc (n : ℝ) * (n : ℝ) ^ (-(75 : ℝ)) * (n : ℝ) ^ 2
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(75 : ℝ)) * (n : ℝ) ^ (2 : ℝ) := by
            rw [Real.rpow_one, h2r]
        _ = (n : ℝ) ^ ((1 : ℝ) + -(75 : ℝ) + (2 : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (-(72 : ℝ)) := by norm_num
    have hEq : (16 : ℝ) * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (n : ℝ) * Real.log (n : ℝ) *
        ((2 : ℝ) ^ (150 : ℕ) * (n : ℝ) ^ (-(75 : ℝ))) * (256 * (n : ℝ) ^ 2) =
        256 * (16 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (2 : ℝ) ^ (150 : ℕ)) *
          (Real.log (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(75 : ℝ)) * (n : ℝ) ^ 2)) := by ring
    rw [hEq, hp]; linarith
  have he12 : ∀ᶠ n : ℕ in atTop,
      (32 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) ≤
        1 / (64 * (n : ℝ) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-3 * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 3 (by norm_num)
    have h2 : Tendsto (fun n : ℕ =>
        (64 : ℝ) * (32 * (rCr P.p + 1) * (P.k : ℝ)) *
          (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ))) atTop (𝓝 0) := by
        refine (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        simp only [Function.comp_apply, Real.rpow_one]
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; congr 1; ring
      simpa using h3.const_mul _
    filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hlt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [le_div_iff₀ (by positivity)]
    have hp : (n : ℝ) ^ (-(5 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (-(3 : ℝ)) := by
      rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
        ← Real.rpow_add hn_pos]; norm_num
    have hEq : (32 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ)) *
        (64 * (n : ℝ) ^ 2) =
        64 * (32 * (rCr P.p + 1) * (P.k : ℝ)) *
          (Real.log (n : ℝ) * ((n : ℝ) ^ (-(5 : ℝ)) * (n : ℝ) ^ 2)) := by ring
    rw [hEq, hp]; linarith
  have he13 : ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
        (n : ℝ) ^ (-(45 : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-42 * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 42 (by norm_num)
    have h2 : Tendsto (fun n : ℕ =>
        (64 : ℝ) * (16 * (rCr P.p + 1) * (P.k : ℝ)) *
          (Real.log (n : ℝ) * (n : ℝ) ^ (-(42 : ℝ)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-(42 : ℝ))) atTop (𝓝 0) := by
        refine (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        simp only [Function.comp_apply, Real.rpow_one]
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; congr 1; ring
      simpa using h3.const_mul _
    filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hlt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [le_div_iff₀ (by positivity)]
    have hp : (n : ℝ) * (n : ℝ) ^ (-(45 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (-(42 : ℝ)) := by
      have h2r : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by simp
      calc (n : ℝ) * (n : ℝ) ^ (-(45 : ℝ)) * (n : ℝ) ^ 2
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(45 : ℝ)) * (n : ℝ) ^ (2 : ℝ) := by
            rw [Real.rpow_one, h2r]
        _ = (n : ℝ) ^ ((1 : ℝ) + -(45 : ℝ) + (2 : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (-(42 : ℝ)) := by norm_num
    have hEq : (16 : ℝ) * (rCr P.p + 1) * (P.k : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
        (n : ℝ) ^ (-(45 : ℝ)) * (64 * (n : ℝ) ^ 2) =
        64 * (16 * (rCr P.p + 1) * (P.k : ℝ)) *
          (Real.log (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(45 : ℝ)) * (n : ℝ) ^ 2)) := by ring
    rw [hEq, hp]; linarith
  have he14 : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) * Real.log (d n : ℝ) *
        (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (32 * (n : ℝ) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-((5 / 100 : ℝ) * (P.k : ℝ)) * x))
        atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (by have := P.k_pos; positivity)
    have h2 : ∀ᶠ n : ℕ in atTop,
        (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) *
          (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ))) ≤ 1 := by
      have h3 : Tendsto (fun n : ℕ =>
          (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) *
            (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)))) atTop (𝓝 0) := by
        have h4 : Tendsto (fun n : ℕ =>
            Real.log (d n : ℝ) * (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ))) atTop (𝓝 0) := by
          refine (h1.comp hlogd_atTop).congr' ?_
          filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
          have hd_pos : (0 : ℝ) < (d n : ℝ) :=
            lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
          simp only [Function.comp_apply, Real.rpow_one]
          rw [Real.rpow_def_of_pos hd_pos]; congr 1; congr 1; ring
        simpa using h4.const_mul _
      exact (h3.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    filter_upwards [h2, hd_ge, eventually_ge_atTop 2] with n h2' hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
    have hsplit : (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) =
        (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) * (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    have hd5 : (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) ≤ (n : ℝ) ^ (-(15 : ℝ)) := by
      calc _ ≤ ((n : ℝ) ^ P.α) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos P.α) hdn (by
              have := P.k_pos; linarith)
        _ = (n : ℝ) ^ (-(5 / 100 : ℝ) * (P.α * (P.k : ℝ))) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-(15 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have h15 : (n : ℝ) ^ (-(15 : ℝ)) ≤ 1 / (32 * (n : ℝ) ^ 2) := by
      rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (15 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (13 : ℝ) by
        rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
          ← Real.rpow_add hn_pos]; norm_num]
      have h13 : (32 : ℝ) ≤ (n : ℝ) ^ (13 : ℝ) := by
        have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [show (n : ℝ) ^ (13 : ℝ) = (n : ℝ) ^ (13 : ℕ) from Real.rpow_natCast _ 13]
        calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2' 5
          _ ≤ (n : ℝ) ^ (13 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : ((n : ℝ) ^ 2 * (n : ℝ) ^ (13 : ℝ))⁻¹ ≤ ((n : ℝ) ^ 2 * 32)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      refine h3.trans_eq ?_; field_simp
    rw [hsplit]
    have hnn : 0 ≤ (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) := Real.rpow_nonneg hd_pos.le _
    have hEq : (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) * Real.log (d n : ℝ) *
        ((d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) * (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ))) =
        ((4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) *
          (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)))) *
          (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) := by ring
    rw [hEq]
    calc _ ≤ 1 * (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) :=
          mul_le_mul_of_nonneg_right h2' hnn
      _ = (d n : ℝ) ^ (-(5 / 100 : ℝ) * (P.k : ℝ)) := one_mul _
      _ ≤ 1 / (32 * (n : ℝ) ^ 2) := hd5.trans h15
  filter_upwards [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14]
    with n a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩

end Papers.arxiv_2302_09512
