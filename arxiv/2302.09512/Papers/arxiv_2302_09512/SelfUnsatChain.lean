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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2302_09512.Moments
import Papers.arxiv_2302_09512.SelfUnsatCond

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Chain-Rule Eventual Bounds for Lemma 2.4 (`arXiv:2302.09512v9`)

## Main results

* `selfUnsat_chain_ev`: eventual chain-rule parameter inequalities (`1 ≤ q ≤ m`,
  `K ≤ d^k, t, d^k - t`,
  `E₀ / d^k ≤ d^(-0.15 k)`, `d^(0.60 k) / 4 ≤ E₀`, `exp(-K * ρ) ≤ 1 / (4 n^2)`).
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-- Pointwise `E₀` and `K` bounds for `selfUnsat_chain_ev`. -/
private theorem selfUnsat_chain_E0_K (P : ModelRBParams) {n d m t q : ℕ}
    (hn4 : 4 ≤ n) (hd_pos : (0 : ℝ) < (d : ℝ)) (hld_pos : 0 < Real.log (d : ℝ))
    (ht0 : 0 < t)
    (hEl : (d : ℝ) ^ n * ((t : ℝ) / ((d : ℝ) ^ P.k)) ^ m ≤ 1 / 2)
    (hEg : (3 / 8 : ℝ) < (d : ℝ) ^ n * ((t : ℝ) / ((d : ℝ) ^ P.k)) ^ m)
    (hp_lo : (7 / 8 : ℝ) * P.p ≤ 1 - (t : ℝ) / ((d : ℝ) ^ P.k))
    (hu_lo : (7 / 8 : ℝ) * (1 - P.p) ≤ (t : ℝ) / ((d : ℝ) ^ P.k))
    (hmn_l : (24 / 25 : ℝ) * rCr P.p < (m : ℝ) / ((n : ℝ) * Real.log (d : ℝ)))
    (hld_big : 20 / (rCr P.p * (P.k : ℝ)) ≤ Real.log (d : ℝ))
    (hql : (140 / P.p) * Real.log (n : ℝ) ≤ (q : ℝ))
    (hqu : (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)))
    (hqm : (q : ℝ) ≤ (m : ℝ))
    (hq_ge_r : (3 / 4 : ℝ) * ((m : ℝ) * (P.k : ℝ) / (n : ℝ)) - 1 ≤ (q : ℝ))
    (hlu : -Real.log ((t : ℝ) / ((d : ℝ) ^ P.k)) ≤ (17 / 16 : ℝ) * (-Real.log (1 - P.p)))
    (hll : (15 / 16 : ℝ) * (-Real.log (1 - P.p)) ≤ -Real.log ((t : ℝ) / ((d : ℝ) ^ P.k)))
    (hdk : ((q : ℝ) + 1) * (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ≤
      min (P.p / 8) ((1 - P.p) / 8)) :
    let u := (t : ℝ) / ((d : ℝ) ^ P.k)
    let E₀ := (d : ℝ) ^ n * u ^ (m - q)
    let K := ⌊E₀ / 4⌋₊
    1 ≤ q ∧ q ≤ m ∧
      E₀ = ((d : ℝ) ^ n * u ^ m) * u⁻¹ ^ q ∧
      E₀ / ((d : ℝ) ^ P.k) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ∧
      (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) / 4 ≤ E₀ ∧
      (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ∧
      (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) ≤ min (P.p / 8) ((1 - P.p) / 8) ∧
      (K : ℝ) ≤ (t : ℝ) ∧ (K : ℝ) ≤ ((d ^ P.k : ℕ) : ℝ) - (t : ℝ) ∧ K ≤ d ^ P.k := by
  intro u E₀ K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu_pos : 0 < u := div_pos (by exact_mod_cast ht0) (pow_pos hd_pos P.k)
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hlog_ne : Real.log (1 - P.p) ≠ 0 := by linarith [P.neg_log_one_sub_p_pos]
  have hcancel : rCr P.p * (-Real.log (1 - P.p)) = 1 := by
    simp only [rCr_eq]; field_simp [hlog_ne]
  have hq1 : 1 ≤ q := by
    have hln1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h4 : Real.exp 1 ≤ (n : ℝ) := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : (140 : ℝ) ≤ 140 / P.p := by rw [le_div_iff₀ P.hp0]; nlinarith [P.hp1]
      nlinarith
    exact_mod_cast h1
  have hqm' : q ≤ m := by exact_mod_cast hqm
  have hE₀_eq : E₀ = ((d : ℝ) ^ n * u ^ m) * u⁻¹ ^ q := by
    have hpow : u ^ m * u⁻¹ ^ q = u ^ (m - q) := by
      rw [inv_pow, ← div_eq_mul_inv]
      conv_lhs => rw [show m = (m - q) + q by omega]
      rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero q hu_pos.ne')]
    change (d : ℝ) ^ n * u ^ (m - q) = (d : ℝ) ^ n * u ^ m * u⁻¹ ^ q
    rw [mul_assoc, hpow]
  have hE₀_div : E₀ / ((d : ℝ) ^ P.k) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) := by
    have hinv_le : u⁻¹ ^ q ≤ (d : ℝ) ^ ((85 / 100 : ℝ) * (P.k : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast u q, ← Real.rpow_neg hu_pos.le,
        Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hd_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [show Real.log u * -(q : ℝ) = (q : ℝ) * (-Real.log u) by ring]
      have hmul := mul_le_mul hqu hlu
        ((mul_nonneg (by norm_num) P.neg_log_one_sub_p_pos.le).trans hll) (by positivity)
      have hrew : (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
          ((17 / 16 : ℝ) * (-Real.log (1 - P.p))) =
          (85 / 100 : ℝ) * (rCr P.p * (-Real.log (1 - P.p))) *
            ((P.k : ℝ) * Real.log (d : ℝ)) := by
        ring
      rw [hrew, hcancel, mul_one] at hmul; linarith
    have h1 : E₀ ≤ (d : ℝ) ^ ((85 / 100 : ℝ) * (P.k : ℝ)) := by
      rw [hE₀_eq]
      calc ((d : ℝ) ^ n * u ^ m) * u⁻¹ ^ q
          ≤ (1 / 2 : ℝ) * (d : ℝ) ^ ((85 / 100 : ℝ) * (P.k : ℝ)) :=
            mul_le_mul hEl hinv_le (pow_nonneg (inv_nonneg.mpr hu_pos.le) q) (by norm_num)
        _ ≤ (d : ℝ) ^ ((85 / 100 : ℝ) * (P.k : ℝ)) := by
            linarith [Real.rpow_nonneg hd_pos.le ((85 / 100 : ℝ) * (P.k : ℝ))]
    rw [div_le_iff₀ (pow_pos hd_pos P.k)]
    calc E₀ ≤ (d : ℝ) ^ ((85 / 100 : ℝ) * (P.k : ℝ)) := h1
      _ = (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) * (d : ℝ) ^ P.k := by
          rw [← Real.rpow_natCast (d : ℝ) P.k, ← Real.rpow_add hd_pos]; congr 1; ring
  have hE₀_lb : (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) / 4 ≤ E₀ := by
    have hinv_ge : (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) ≤ u⁻¹ ^ q := by
      rw [inv_pow, ← Real.rpow_natCast u q, ← Real.rpow_neg hu_pos.le,
        Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hd_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [show Real.log u * -(q : ℝ) = (q : ℝ) * (-Real.log u) by ring]
      have hmu_lo : (24 / 25 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) ≤
          (m : ℝ) * (P.k : ℝ) / (n : ℝ) := by
        have := (le_div_iff₀ (mul_pos hn_pos hld_pos)).mp hmn_l.le
        have hmul := mul_le_mul_of_nonneg_right this P.k_pos.le
        have hdiv := div_le_div_of_nonneg_right hmul hn_pos.le
        have hrew : (24 / 25 : ℝ) * rCr P.p * ((n : ℝ) * Real.log (d : ℝ)) * (P.k : ℝ) / (n : ℝ) =
            (24 / 25 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) := by
          field_simp [hn_pos.ne']
        linarith
      have hq_lo : (2 / 3 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) ≤ (q : ℝ) := by
        have h20 : (20 : ℝ) ≤ rCr P.p * (P.k : ℝ) * Real.log (d : ℝ) := by
          have := (div_le_iff₀ (mul_pos hrcr_pos P.k_pos)).mp hld_big; linarith
        linarith
      have hmul := mul_le_mul hq_lo hll
        (mul_nonneg (by norm_num) P.neg_log_one_sub_p_pos.le) (by positivity)
      have hrew : (2 / 3 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d : ℝ)) *
          ((15 / 16 : ℝ) * (-Real.log (1 - P.p))) =
          (5 / 8 : ℝ) * (rCr P.p * (-Real.log (1 - P.p))) * ((P.k : ℝ) * Real.log (d : ℝ)) := by
        ring
      rw [hrew, hcancel, mul_one] at hmul
      have : 0 ≤ (P.k : ℝ) * Real.log (d : ℝ) := by positivity
      linarith
    rw [hE₀_eq]
    calc (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) / 4
        ≤ (3 / 8 : ℝ) * (d : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) := by
          linarith [Real.rpow_nonneg hd_pos.le ((60 / 100 : ℝ) * (P.k : ℝ))]
      _ ≤ ((d : ℝ) ^ n * u ^ m) * u⁻¹ ^ q :=
          mul_le_mul hEg.le hinv_ge (Real.rpow_nonneg hd_pos.le _) (by linarith)
  have hK_div : (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) := by
    have hK_le : (K : ℝ) ≤ E₀ / 4 := Nat.floor_le (by positivity)
    push_cast
    exact (div_le_div_of_nonneg_right (by linarith) (pow_pos hd_pos P.k).le).trans hE₀_div
  have hK_div_small : (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) ≤ min (P.p / 8) ((1 - P.p) / 8) := by
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    have hdp : 0 ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) := Real.rpow_nonneg hd_pos.le _
    calc (K : ℝ) / ((d ^ P.k : ℕ) : ℝ)
        ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) := hK_div
      _ = 1 * (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) := (one_mul _).symm
      _ ≤ ((q : ℝ) + 1) * (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) :=
          mul_le_mul_of_nonneg_right hq1_r hdp
      _ ≤ min (P.p / 8) ((1 - P.p) / 8) := hdk
  have hK_le_t : (K : ℝ) ≤ (t : ℝ) := by
    have h1 : (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) ≤ u :=
      hK_div_small.trans ((min_le_right _ _).trans (by linarith [P.hp1]))
    have hpos : (0 : ℝ) < ((d ^ P.k : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (by exact_mod_cast hd_pos) P.k
    have h1' := (div_le_iff₀ hpos).mp h1
    have hrew : u * ((d ^ P.k : ℕ) : ℝ) = (t : ℝ) := by
      simp only [u]; push_cast; exact div_mul_cancel₀ _ (pow_pos hd_pos P.k).ne'
    linarith
  have hK_le_dt : (K : ℝ) ≤ ((d ^ P.k : ℕ) : ℝ) - (t : ℝ) := by
    have h1 : (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) ≤ 1 - u :=
      hK_div_small.trans ((min_le_left _ _).trans (by linarith [P.hp0]))
    have hpos : (0 : ℝ) < ((d ^ P.k : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (by exact_mod_cast hd_pos) P.k
    have h1' := (div_le_iff₀ hpos).mp h1
    have hrew : (1 - u) * ((d ^ P.k : ℕ) : ℝ) = ((d ^ P.k : ℕ) : ℝ) - (t : ℝ) := by
      simp only [u]; push_cast; field_simp [(pow_pos hd_pos P.k).ne']
    linarith
  have hK_le_dk : K ≤ d ^ P.k := by
    have : (K : ℝ) ≤ ((d ^ P.k : ℕ) : ℝ) := by
      linarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
    exact_mod_cast this
  exact ⟨hq1, hqm', hE₀_eq, hE₀_div, hE₀_lb, hK_div, hK_div_small, hK_le_t, hK_le_dt, hK_le_dk⟩

/-- Pointwise exponential tail bound `exp (-K * ρ) ≤ 1 / (4 * n^2)` for `selfUnsat_chain_ev`. -/
private theorem selfUnsat_chain_exp (P : ModelRBParams) {n d m t q : ℕ}
    (hn4 : 4 ≤ n) (hd_pos : (0 : ℝ) < (d : ℝ))
    (ht0 : 0 < t) (htl : t < d ^ P.k)
    (hEg : (3 / 8 : ℝ) < (d : ℝ) ^ n * ((t : ℝ) / ((d : ℝ) ^ P.k)) ^ m)
    (hp_lo : (7 / 8 : ℝ) * P.p ≤ 1 - (t : ℝ) / ((d : ℝ) ^ P.k))
    (hu_lo : (7 / 8 : ℝ) * (1 - P.p) ≤ (t : ℝ) / ((d : ℝ) ^ P.k))
    (hql : (140 / P.p) * Real.log (n : ℝ) ≤ (q : ℝ))
    (hdk : ((q : ℝ) + 1) * (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ≤
      min (P.p / 8) ((1 - P.p) / 8))
    (hq1 : 1 ≤ q)
    (hE₀_eq : (d : ℝ) ^ n * ((t : ℝ) / ((d : ℝ) ^ P.k)) ^ (m - q) =
      ((d : ℝ) ^ n * ((t : ℝ) / ((d : ℝ) ^ P.k)) ^ m) * ((t : ℝ) / ((d : ℝ) ^ P.k))⁻¹ ^ q)
    (hK_div : (⌊((d : ℝ) ^ n * ((t : ℝ) / ((d : ℝ) ^ P.k)) ^ (m - q)) / 4⌋₊ : ℝ) /
      ((d ^ P.k : ℕ) : ℝ) ≤ (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)))
    (hK_div_small : (⌊((d : ℝ) ^ n * ((t : ℝ) / ((d : ℝ) ^ P.k)) ^ (m - q)) / 4⌋₊ : ℝ) /
      ((d ^ P.k : ℕ) : ℝ) ≤ min (P.p / 8) ((1 - P.p) / 8)) :
    let u := (t : ℝ) / ((d : ℝ) ^ P.k)
    let E₀ := (d : ℝ) ^ n * u ^ (m - q)
    let K := ⌊E₀ / 4⌋₊
    let ρ := (q : ℝ) * (1 - u - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ)) *
      (u - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ)) ^ (q - 1)
    Real.exp (-(K : ℝ) * ρ) ≤ (1 : ℝ) / (4 * (n : ℝ) ^ 2) := by
  intro u E₀ K ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < P.p := P.hp0
  have hu_pos : 0 < u := div_pos (by exact_mod_cast ht0) (pow_pos hd_pos P.k)
  have hE₀_eq' : E₀ = ((d : ℝ) ^ n * u ^ m) * u⁻¹ ^ q := hE₀_eq
  have hu_ratio : (3 / 4 : ℝ) * u ^ (q - 1) ≤ (u - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ)) ^ (q - 1) := by
    have hbern : 1 - (q : ℝ) * ((K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) ≤
        (1 - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) ^ (q - 1) := by
      have hge_neg2 : (-2 : ℝ) ≤ -((K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) := by
        have h1 : (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) ≤ u :=
          hK_div_small.trans ((min_le_right _ _).trans (by linarith [P.hp1]))
        linarith [(div_le_one hu_pos).mpr h1]
      have hb := one_add_mul_le_pow hge_neg2 (q - 1)
      have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
      have hnn : 0 ≤ (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u := by positivity
      rw [show 1 + -((K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) =
          1 - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u by ring] at hb
      linarith [mul_le_mul_of_nonneg_right hq1_le hnn]
    have hsmall : (q : ℝ) * ((K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) ≤ 1 / 4 := by
      have h1 : (q : ℝ) * ((K : ℝ) / ((d ^ P.k : ℕ) : ℝ)) ≤ (1 - P.p) / 8 := by
        have hmul := mul_le_mul_of_nonneg_left hK_div (Nat.cast_nonneg q)
        have hq_le : (q : ℝ) * (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ≤
            ((q : ℝ) + 1) * (d : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd_pos.le _)
        exact hmul.trans (hq_le.trans (hdk.trans (min_le_right _ _)))
      rw [← mul_div_assoc, div_le_iff₀ hu_pos]; linarith [P.hp1]
    have hfactor : (u - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ)) ^ (q - 1) =
        u ^ (q - 1) * (1 - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) ^ (q - 1) := by
      rw [← mul_pow]; congr 1
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hu_pos.ne']
    have h34 : (3 / 4 : ℝ) ≤ (1 - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) ^ (q - 1) := by linarith
    rw [hfactor]
    calc (3 / 4 : ℝ) * u ^ (q - 1) = u ^ (q - 1) * (3 / 4 : ℝ) := mul_comm _ _
      _ ≤ u ^ (q - 1) * (1 - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) / u) ^ (q - 1) :=
        mul_le_mul_of_nonneg_left h34 (pow_pos hu_pos (q - 1)).le
  have hE₀_ge20 : (20 : ℝ) ≤ E₀ := by
    have hu_le_half : P.p / 2 ≤ -Real.log u := by
      have h1 : u ≤ 1 - P.p / 2 := by linarith [P.hp0]
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hq_p : (70 : ℝ) * Real.log (n : ℝ) ≤ (q : ℝ) * (-Real.log u) := by
      have hmul := mul_le_mul hql hu_le_half (by linarith [P.hp0]) (by positivity)
      have hrew : (140 / P.p) * Real.log (n : ℝ) * (P.p / 2) = 70 * Real.log (n : ℝ) := by
        have h : (140 / P.p) * Real.log (n : ℝ) * (P.p / 2) =
            (140 / P.p * P.p) * (Real.log (n : ℝ) / 2) := by ring
        rw [h, div_mul_cancel₀ _ P.hp0.ne']; ring
      linarith
    have huq_ge : (64 : ℝ) ≤ u⁻¹ ^ q := by
      rw [inv_pow, ← Real.rpow_natCast u q, ← Real.rpow_neg hu_pos.le,
        Real.rpow_def_of_pos hu_pos]
      have h64 : (64 : ℝ) ≤ (n : ℝ) ^ (70 : ℝ) := by
        have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        rw [show (n : ℝ) ^ (70 : ℝ) = (n : ℝ) ^ (70 : ℕ) from Real.rpow_natCast _ 70]
        calc (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (n : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hn4' 3
          _ ≤ (n : ℝ) ^ (70 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (64 : ℝ) ≤ (n : ℝ) ^ (70 : ℝ) := h64
        _ = Real.exp (70 * Real.log (n : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
        _ ≤ Real.exp (Real.log u * -(q : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc (20 : ℝ) ≤ (3 / 8 : ℝ) * (64 : ℝ) := by norm_num
      _ ≤ ((d : ℝ) ^ n * u ^ m) * u⁻¹ ^ q :=
          mul_le_mul hEg.le huq_ge (by norm_num) (by linarith)
      _ = E₀ := hE₀_eq.symm
  have hK_ge : E₀ / 5 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one (E₀ / 4); linarith
  have hKρ_ge : (5 : ℝ) * Real.log (n : ℝ) ≤ (K : ℝ) * ρ := by
    have hp_ge : (3 / 4 : ℝ) * P.p ≤ 1 - u - (K : ℝ) / ((d ^ P.k : ℕ) : ℝ) := by
      have := hK_div_small.trans (min_le_left _ _); linarith [P.hp0]
    have hρ_ge : (q : ℝ) * ((3 / 4 : ℝ) * P.p) * ((3 / 4 : ℝ) * u ^ (q - 1)) ≤ ρ := by
      have h1 := mul_le_mul_of_nonneg_left hp_ge (Nat.cast_nonneg q)
      exact mul_le_mul h1 hu_ratio (by positivity)
        (mul_nonneg (Nat.cast_nonneg q) (by linarith [hp0]))
    have hKρ1 : (E₀ / 5) * ((q : ℝ) * ((3 / 4 : ℝ) * P.p) * ((3 / 4 : ℝ) * u ^ (q - 1))) ≤
        (K : ℝ) * ρ := mul_le_mul hK_ge hρ_ge (by positivity) (by positivity)
    have hcancel : E₀ * u ^ (q - 1) = ((d : ℝ) ^ n * u ^ m) / u := by
      have hq_split : u ^ q = u ^ (q - 1) * u := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        rw [pow_add, pow_one]
      have hinv : u⁻¹ ^ q * u ^ (q - 1) = u⁻¹ := by
        rw [inv_pow, hq_split, mul_inv, mul_comm (u ^ (q - 1))⁻¹, mul_assoc,
          inv_mul_cancel₀ (pow_pos hu_pos (q - 1)).ne', mul_one]
      rw [hE₀_eq', mul_assoc, hinv, ← div_eq_mul_inv]
    have hEn_div : (3 / 8 : ℝ) ≤ ((d : ℝ) ^ n * u ^ m) / u := by
      have hle1 : u ≤ 1 := by
        rw [show u = (t : ℝ) / (d : ℝ) ^ P.k from rfl, div_le_one (pow_pos hd_pos P.k)]
        exact_mod_cast htl.le
      rw [le_div_iff₀ hu_pos]
      exact (mul_le_of_le_one_right (by norm_num) hle1).trans hEg.le
    have h2 : (27 / 640 : ℝ) * ((q : ℝ) * P.p) ≤
        (E₀ / 5) * ((q : ℝ) * ((3 / 4 : ℝ) * P.p) * ((3 / 4 : ℝ) * u ^ (q - 1))) := by
      have heq : (E₀ / 5) * ((q : ℝ) * ((3 / 4 : ℝ) * P.p) * ((3 / 4 : ℝ) * u ^ (q - 1))) =
          (9 / 80 : ℝ) * ((q : ℝ) * P.p) * (E₀ * u ^ (q - 1)) := by ring
      rw [heq, hcancel]
      have hmul := mul_le_mul_of_nonneg_left hEn_div
        (show 0 ≤ (9 / 80 : ℝ) * ((q : ℝ) * P.p) by positivity)
      linarith
    have h3 : (140 : ℝ) * Real.log (n : ℝ) ≤ (q : ℝ) * P.p := by
      have := mul_le_mul_of_nonneg_right hql P.hp0.le
      have hrew : (140 / P.p) * Real.log (n : ℝ) * P.p = 140 * Real.log (n : ℝ) := by
        have h : (140 / P.p) * Real.log (n : ℝ) * P.p = (140 / P.p * P.p) * Real.log (n : ℝ) := by
          ring
        rw [h, div_mul_cancel₀ _ P.hp0.ne']
      linarith
    linarith [hln_pos]
  have he : Real.exp (-(K : ℝ) * ρ) ≤ (n : ℝ) ^ (-(5 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hpow : (n : ℝ) ^ (-(5 : ℝ)) ≤ (1 : ℝ) / (4 * (n : ℝ) ^ 2) := by
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 3 by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num]
    have hn3 : (4 : ℝ) ≤ (n : ℝ) ^ 3 :=
      calc (4 : ℝ) ≤ (4 : ℝ) ^ 3 := by norm_num
        _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_ge4 3
    have h1 : ((n : ℝ) ^ 2 * (n : ℝ) ^ 3)⁻¹ ≤ ((n : ℝ) ^ 2 * 4)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have h2 : ((n : ℝ) ^ 2 * 4)⁻¹ = 1 / (4 * (n : ℝ) ^ 2) := by rw [one_div, mul_comm]
    linarith
  exact he.trans hpow

/-- Eventual hypergeometric chain-rule parameter and tail bounds for `lemma_selfunsat`. -/
theorem selfUnsat_chain_ev (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_le : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2)
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2)))
    (hmn_div_lim : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr P.p)))
    (hq_bounds : ∀ᶠ n : ℕ in atTop,
      let q := ⌊(3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))⌋₊
      (140 / P.p) * Real.log (n : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) ∧
      (q : ℝ) ≤ (m n : ℝ) ∧
      (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) - 1 ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      let pn := 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)
      let un := (t n : ℝ) / ((d n : ℝ) ^ P.k)
      let q := ⌊(3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))⌋₊
      let E₀ := (d n : ℝ) ^ n * un ^ (m n - q)
      let K := ⌊E₀ / 4⌋₊
      let ρ := (q : ℝ) * (pn - (K : ℝ) / ((d n ^ P.k : ℕ) : ℝ)) *
        (un - (K : ℝ) / ((d n ^ P.k : ℕ) : ℝ)) ^ (q - 1)
      1 ≤ q ∧ q ≤ m n ∧ K ≤ (d n) ^ P.k ∧ (K : ℝ) ≤ (t n : ℝ) ∧
        (K : ℝ) ≤ (((d n) ^ P.k : ℕ) : ℝ) - (t n : ℝ) ∧
        E₀ / ((d n : ℝ) ^ P.k) ≤ (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ∧
        (d n : ℝ) ^ ((60 / 100 : ℝ) * (P.k : ℝ)) / 4 ≤ E₀ ∧
        Real.exp (-(K : ℝ) * ρ) ≤ (1 : ℝ) / (4 * (n : ℝ) ^ 2) := by
  let un : ℕ → ℝ := fun n => (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let qn : ℕ → ℕ := fun n => ⌊(3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))⌋₊
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hα_pos : 0 < P.α := P.alpha_pos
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
  have hlog_un : Tendsto (fun n : ℕ => -Real.log (un n)) atTop (𝓝 (-Real.log (1 - P.p))) := by
    have h1 : Tendsto un atTop (𝓝 (1 - P.p)) := by
      refine (tendsto_const_nhds.sub hp_lim).congr' (Eventually.of_forall fun n => by
        simp only [un]; ring)
    exact ((Real.continuousAt_log h1mp.ne').tendsto.comp h1).neg
  have hlog_un_ub : ∀ᶠ n : ℕ in atTop,
      -Real.log (un n) ≤ (17 / 16 : ℝ) * (-Real.log (1 - P.p)) :=
    (hlog_un.eventually (gt_mem_nhds (show -Real.log (1 - P.p) <
      (17 / 16 : ℝ) * (-Real.log (1 - P.p)) by linarith [P.neg_log_one_sub_p_pos]))).mono
      fun _ h => h.le
  have hlog_un_lb : ∀ᶠ n : ℕ in atTop,
      (15 / 16 : ℝ) * (-Real.log (1 - P.p)) ≤ -Real.log (un n) :=
    (hlog_un.eventually (lt_mem_nhds (show (15 / 16 : ℝ) * (-Real.log (1 - P.p)) <
      -Real.log (1 - P.p) by linarith [P.neg_log_one_sub_p_pos]))).mono
      fun _ h => h.le
  have hdk_small : ∀ᶠ n : ℕ in atTop,
      ((qn n : ℝ) + 1) * ((d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ))) ≤
        min (P.p / 8) ((1 - P.p) / 8) := by
    have hlim :
        Tendsto (fun n : ℕ => Real.log (d n : ℝ) * (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-((15 / 100 : ℝ) * (P.k : ℝ)) * x))
          atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ((15 / 100 : ℝ) * (P.k : ℝ))
          (by have := P.k_pos; positivity)
      refine (h1.comp hlogd_atTop).congr' ?_
      filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
      have hd_pos : (0 : ℝ) < (d n : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
      simp only [Function.comp_apply, Real.rpow_one]
      rw [Real.rpow_def_of_pos hd_pos]; congr 1; congr 1; ring
    have h0 : Tendsto (fun n : ℕ => (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ))) atTop (𝓝 0) := by
      have hneg_eq : -((15 / 100 : ℝ) * (P.k : ℝ)) = -(15 / 100 : ℝ) * (P.k : ℝ) := by ring
      have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < (15 / 100 : ℝ) * (P.k : ℝ) by
        have := P.k_pos; positivity)).comp hd_atTop
      exact ht.congr fun n => by simp only [Function.comp_apply, hneg_eq]
    have htot : Tendsto (fun n : ℕ =>
        ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) *
          (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ))) +
          (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ))) atTop (𝓝 0) := by
      simpa using (hlim.const_mul ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ))).add h0
    have hmin_pos : 0 < min (P.p / 8) ((1 - P.p) / 8) := lt_min (by linarith [P.hp0]) (by linarith)
    filter_upwards [hq_bounds, htot.eventually (gt_mem_nhds hmin_pos),
      hd_ge, eventually_ge_atTop 2] with n ⟨_, hqu, _, _, _⟩ hlt hdn hn2
    have hd_pos : (0 : ℝ) < (d n : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
    have hdp : 0 ≤ (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) := Real.rpow_nonneg hd_pos.le _
    have h1 : (qn n : ℝ) * (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ)) ≤
        ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) *
          (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(15 / 100 : ℝ) * (P.k : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hqu hdp; linarith
    linarith
  filter_upwards [hq_bounds, hlog_un_ub, hlog_un_lb, hdk_small, hd_ge, ht_pos, ht_lt, hE_le,
    hE_lim.eventually (lt_mem_nhds (by norm_num : (3 / 8 : ℝ) < 1 / 2)),
    hp_lim.eventually (lt_mem_nhds (by linarith [P.hp0] : (7 / 8 : ℝ) * P.p < P.p)),
    (tendsto_const_nhds.sub hp_lim).eventually (lt_mem_nhds (by linarith :
      (7 / 8 : ℝ) * (1 - P.p) < 1 - P.p)),
    hmn_div_lim.eventually (lt_mem_nhds (by linarith : (24 / 25 : ℝ) * rCr P.p < rCr P.p)),
    hlogd_atTop.eventually (eventually_ge_atTop (20 / (rCr P.p * (P.k : ℝ)))),
    hlogd_ge, eventually_ge_atTop 4] with
      n ⟨hql, hqu, hqm, hq_ge_r, _⟩ hlu hll hdk hd_g ht0 htl hEl hEg hp_lo hu_lo hmn_l
      hld_big hld hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hd_g
  have hld_pos : 0 < Real.log (d n : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hld
  have hu_lo' : (7 / 8 : ℝ) * (1 - P.p) ≤ un n := by
    have : 1 - (1 - un n) = un n := by ring
    linarith
  obtain ⟨hq1, hqm', hE₀_eq, hE₀_div, hE₀_lb, hK_div, hK_div_small, hK_le_t, hK_le_dt, hK_le_dk⟩ :=
    selfUnsat_chain_E0_K P hn4 hd_pos hld_pos ht0 hEl hEg hp_lo.le hu_lo' hmn_l hld_big
      hql hqu hqm hq_ge_r hlu hll hdk
  have hexp := selfUnsat_chain_exp P hn4 hd_pos ht0 htl hEg hp_lo.le hu_lo' hql hdk hq1
    hE₀_eq hK_div hK_div_small
  exact ⟨hq1, hqm', hK_le_dk, hK_le_t, hK_le_dt, hE₀_div, hE₀_lb, hexp⟩

/-- Asymptotic limits, Chernoff degree tail, and threshold `q_n` bounds for Lemma 2.4. -/
theorem selfUnsat_asymptotics (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    (∀ᶠ n : ℕ in atTop, P.α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ)) ∧
    Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) atTop (𝓝 (rCr P.p)) ∧
    (∀ᶠ n : ℕ in atTop,
      -Real.log ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ≤ (17 / 16 : ℝ) * (-Real.log (1 - P.p))) ∧
    (∀ᶠ n : ℕ in atTop,
      (1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) / ((t n : ℝ) / ((d n : ℝ) ^ P.k)) <
        P.p / (1 - P.p) + 1) ∧
    (∀ᶠ n : ℕ in atTop,
      Real.exp (-((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) / 32) +
        Real.exp (-((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) / 12) ≤ (1 : ℝ) / (4 * (n : ℝ) ^ 2)) ∧
    (∀ᶠ n : ℕ in atTop,
      (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) ≤
        (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ))) ∧
    (∀ᶠ n : ℕ in atTop,
      let q : ℕ := ⌊(3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))⌋₊
      (140 / P.p) * Real.log (n : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) ∧
      (q : ℝ) ≤ (m n : ℝ) ∧
      (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) - 1 ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let un : ℕ → ℝ := fun n => (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let En : ℕ → ℝ := fun n => (d n : ℝ) ^ n * (un n) ^ (m n)
  let qn : ℕ → ℕ := fun n => ⌊(3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ))⌋₊
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hα_pos : 0 < P.α := P.alpha_pos
  have hαrk_gt : 200 / P.p < P.α * rCr P.p * (P.k : ℝ) := P.alpha_mul_rCr_mul_k_gt
  have hlogd_ge : ∀ᶠ n : ℕ in atTop, P.α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos P.α) hdn
    rwa [Real.log_rpow hn_pos] at hlog
  have hlogd_atTop : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlogd_ge
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
        hα_pos)
  have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hd_ge
      ((tendsto_rpow_atTop hα_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmn_div_lim : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr P.p)) := by
    have hlogE : Tendsto (fun n : ℕ => Real.log (En n)) atTop (𝓝 (Real.log (1 / 2))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp hE_lim
    have hlog1mp :
        Tendsto (fun n : ℕ => -Real.log (1 - pn n)) atTop (𝓝 (-Real.log (1 - P.p))) :=
      ((Real.continuousAt_log h1mp.ne').tendsto.comp (tendsto_const_nhds.sub hp_lim)).neg
    have hden_atTop : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (d n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀ hlogd_atTop
    have hnum : Tendsto (fun n : ℕ => 1 - Real.log (En n) / ((n : ℝ) * Real.log (d n : ℝ)))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hlogE.div_atTop hden_atTop)
    have hratio : Tendsto (fun n : ℕ =>
        (1 - Real.log (En n) / ((n : ℝ) * Real.log (d n : ℝ))) / (-Real.log (1 - pn n)))
        atTop (𝓝 (rCr P.p)) := by
      rw [rCr_eq]; exact hnum.div hlog1mp P.neg_log_one_sub_p_pos.ne'
    refine hratio.congr' ?_
    filter_upwards [ht_pos, ht_lt, hd_ge, eventually_ge_atTop 2] with n ht0 htl hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
    have hu_pos : 0 < un n := div_pos (by exact_mod_cast ht0) (pow_pos hd_pos P.k)
    have hu_lt : un n < 1 := by rw [div_lt_one (pow_pos hd_pos P.k)]; exact_mod_cast htl
    have h1mpn : 1 - pn n = un n := by simp only [pn, un]; ring
    have hlogEn : Real.log (En n) =
        (n : ℝ) * Real.log (d n : ℝ) + (m n : ℝ) * Real.log (1 - pn n) := by
      simp only [En, ← h1mpn]
      rw [Real.log_mul (pow_pos hd_pos n).ne'
        (pow_pos (by rw [h1mpn]; exact hu_pos) (m n)).ne', Real.log_pow, Real.log_pow]
    have hld_pos : 0 < Real.log (d n : ℝ) := by
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos P.α) hdn
      rw [Real.log_rpow hn_pos] at h1; linarith [mul_pos hα_pos hln]
    have hden_ne : (n : ℝ) * Real.log (d n : ℝ) ≠ 0 := (mul_pos hn_pos hld_pos).ne'
    have hlog_ne : Real.log (1 - pn n) ≠ 0 :=
      (Real.log_neg (by rw [h1mpn]; exact hu_pos) (by rw [h1mpn]; exact hu_lt)).ne
    rw [hlogEn]; field_simp [hden_ne, hlog_ne]; ring
  have hlog_un : Tendsto (fun n : ℕ => -Real.log (un n)) atTop (𝓝 (-Real.log (1 - P.p))) := by
    have h1 : Tendsto un atTop (𝓝 (1 - P.p)) :=
      (tendsto_const_nhds.sub hp_lim).congr'
        (Eventually.of_forall fun n => by simp only [un]; ring)
    exact ((Real.continuousAt_log h1mp.ne').tendsto.comp h1).neg
  have hlog_un_ub : ∀ᶠ n : ℕ in atTop,
      -Real.log (un n) ≤ (17 / 16 : ℝ) * (-Real.log (1 - P.p)) :=
    (hlog_un.eventually (gt_mem_nhds (show -Real.log (1 - P.p) <
      (17 / 16 : ℝ) * (-Real.log (1 - P.p)) by linarith [P.neg_log_one_sub_p_pos]))).mono
      fun _ h => h.le
  have hpn_ub : ∀ᶠ n : ℕ in atTop, pn n / un n < P.p / (1 - P.p) + 1 := by
    have h1 : Tendsto (fun n => pn n / un n) atTop (𝓝 (P.p / (1 - P.p))) := by
      have hsub : Tendsto (fun n => 1 - pn n) atTop (𝓝 (1 - P.p)) :=
        tendsto_const_nhds.sub hp_lim
      exact (hp_lim.div hsub h1mp.ne').congr'
        (Eventually.of_forall fun n => by
          dsimp only [Pi.div_apply, pn, un]
          rw [sub_sub_cancel])
    exact h1.eventually (gt_mem_nhds (show P.p / (1 - P.p) < P.p / (1 - P.p) + 1 by linarith))
  have hmu_ge : ∀ᶠ n : ℕ in atTop, (190 / P.p) * Real.log (n : ℝ) ≤
      (m n : ℝ) * (P.k : ℝ) / (n : ℝ) := by
    have hlim :
        Tendsto (fun n : ℕ => ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * P.α * (P.k : ℝ))
          atTop (𝓝 (rCr P.p * P.α * (P.k : ℝ))) :=
      (hmn_div_lim.mul_const P.α).mul_const (P.k : ℝ)
    have hgt : 190 / P.p < rCr P.p * P.α * (P.k : ℝ) := by
      have h1 : 190 / P.p < 200 / P.p := by rw [div_lt_div_iff_of_pos_right P.hp0]; norm_num
      linarith [h1, hαrk_gt]
    filter_upwards [hlim.eventually (lt_mem_nhds hgt), hlogd_ge,
      eventually_ge_atTop 2] with n hlt hld hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hld_pos : 0 < Real.log (d n : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hld
    have h1 : (190 / P.p) * Real.log (n : ℝ) ≤
        ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * (P.α * Real.log (n : ℝ)) * (P.k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hlt.le hln_pos.le; linarith
    have h2 : ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * (P.α * Real.log (n : ℝ)) * (P.k : ℝ)
        ≤ ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (d n : ℝ) * (P.k : ℝ) := by
      have hmn_nn : 0 ≤ (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hld hmn_nn) P.k_pos.le
    have hrew : ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (d n : ℝ) * (P.k : ℝ) =
        (m n : ℝ) * (P.k : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne', hld_pos.ne']
    linarith
  have hChernoff : ∀ᶠ n : ℕ in atTop,
      Real.exp (-((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) / 32) +
        Real.exp (-((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) / 12) ≤ (1 : ℝ) / (4 * (n : ℝ) ^ 2) := by
    filter_upwards [hmu_ge, eventually_ge_atTop 4] with n hmu hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h190 : 190 * Real.log (n : ℝ) ≤ (m n : ℝ) * (P.k : ℝ) / (n : ℝ) := by
      have : (190 : ℝ) ≤ 190 / P.p := by rw [le_div_iff₀ P.hp0]; nlinarith [P.hp1]
      nlinarith
    have he1 : Real.exp (-((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) / 32) ≤ (n : ℝ) ^ (-(5 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) / 12) ≤ (n : ℝ) ^ (-(5 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have hpow : (n : ℝ) ^ (-(5 : ℝ)) + (n : ℝ) ^ (-(5 : ℝ)) ≤ (1 : ℝ) / (4 * (n : ℝ) ^ 2) := by
      have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 3 by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num]
      have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 :=
        calc (8 : ℝ) ≤ (4 : ℝ) ^ 3 := by norm_num
          _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_ge4 3
      have h1 : ((n : ℝ) ^ 2 * (n : ℝ) ^ 3)⁻¹ ≤ ((n : ℝ) ^ 2 * 8)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have h2 : ((n : ℝ) ^ 2 * 8)⁻¹ + ((n : ℝ) ^ 2 * 8)⁻¹ = 1 / (4 * (n : ℝ) ^ 2) := by
        rw [show (n : ℝ) ^ 2 * 8 = 2 * (4 * (n : ℝ) ^ 2) by ring, mul_inv, one_div]; ring
      linarith
    linarith
  have h34mu_le : ∀ᶠ n : ℕ in atTop,
      (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) ≤
        (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) := by
    filter_upwards [hmn_div_lim.eventually (gt_mem_nhds (by
        linarith [P.rCr_pos] : rCr P.p < (16 / 15 : ℝ) * rCr P.p)),
      hlogd_ge, eventually_ge_atTop 2] with n hmn_u hld hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hld_pos : 0 < Real.log (d n : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hld
    have := (div_le_iff₀ (mul_pos hn_pos hld_pos)).mp hmn_u.le
    have hmul := mul_le_mul_of_nonneg_right this P.k_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul hn_pos.le
    have hrew2 :
        (16 / 15 : ℝ) * rCr P.p * ((n : ℝ) * Real.log (d n : ℝ)) * (P.k : ℝ) / (n : ℝ) =
        (16 / 15 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  have hq_bounds : ∀ᶠ n : ℕ in atTop,
      (140 / P.p) * Real.log (n : ℝ) ≤ (qn n : ℝ) ∧
      (qn n : ℝ) ≤ (4 / 5 : ℝ) * (rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) ∧
      (qn n : ℝ) ≤ (m n : ℝ) ∧
      (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) - 1 ≤ (qn n : ℝ) ∧
      (qn n : ℝ) ≤ (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) := by
    filter_upwards [hmu_ge, h34mu_le, eventually_ge_atTop P.k,
      eventually_ge_atTop 4] with n hmu h34u hkn hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq_le_raw : (qn n : ℝ) ≤ (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) :=
      Nat.floor_le (by positivity)
    have hq_ge_raw : (3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)) - 1 ≤ (qn n : ℝ) := by
      linarith [Nat.lt_floor_add_one ((3 / 4 : ℝ) * ((m n : ℝ) * (P.k : ℝ) / (n : ℝ)))]
    refine ⟨?_, by linarith, ?_, hq_ge_raw, hq_le_raw⟩
    · have hln1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h4 : Real.exp 1 ≤ (n : ℝ) := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
      have h2 : (1 : ℝ) ≤ (5 / 2 : ℝ) / P.p * Real.log (n : ℝ) := by
        have : (5 / 2 : ℝ) ≤ (5 / 2 : ℝ) / P.p := by rw [le_div_iff₀ P.hp0]; nlinarith [P.hp1]
        nlinarith
      have h34 : (140 / P.p) * Real.log (n : ℝ) + (5 / 2 : ℝ) / P.p * Real.log (n : ℝ) =
          (3 / 4 : ℝ) * ((190 / P.p) * Real.log (n : ℝ)) := by ring
      linarith
    · have hkn_r : (P.k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
      have h1 : (m n : ℝ) * (P.k : ℝ) / (n : ℝ) ≤ (m n : ℝ) := by
        have h2 : (m n : ℝ) * ((P.k : ℝ) / (n : ℝ)) ≤ (m n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hkn_r (Nat.cast_nonneg _)
        rw [mul_div_assoc]; exact h2.trans_eq (mul_one _)
      have hmn_nn : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
      linarith
  exact ⟨hlogd_ge, hlogd_atTop, hd_atTop, hmn_div_lim, hlog_un_ub, hpn_ub, hChernoff, h34mu_le,
    hq_bounds⟩

/-- Choice of Range-A/B/C parameters `ε₁, ε₂, c₀` for Lemma 2.4. -/
theorem selfUnsat_choose_params (P : ModelRBParams) :
    ∃ ε₁ ε₂ c₀ : ℝ,
      0 < ε₁ ∧ ε₁ < 1 / 2 ∧
      4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) ≤ 1 / 40 ∧
      0 < ε₂ ∧ ε₂ < 1 / 2 ∧
      1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1) <
        omega P.α P.p P.k / (2 * P.α) ∧
      0 < c₀ ∧
      max (modelRBF P.k P.p (rCr P.p) ε₁) (modelRBF P.k P.p (rCr P.p) (1 - ε₂)) ≤ -c₀ := by
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have hα_pos : 0 < P.α := P.alpha_pos
  obtain ⟨ε₁, hε₁_pos, hε₁_half, hε₁_small⟩ :
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 2 ∧
        4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * ε₁ ^ (P.k - 1) ≤ 1 / 40 := by
    let B := (1 / 40 : ℝ) / (8 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1))
    have hden_pos : 0 < 8 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) := by
      have := P.hp0; positivity
    have hB_pos : 0 < B := div_pos (by norm_num) hden_pos
    have hmin_pos : 0 < min (1 / 4) B := lt_min (by norm_num) hB_pos
    refine ⟨min (1 / 4) B, hmin_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have hpow : (min (1 / 4) B) ^ (P.k - 1) ≤ min (1 / 4) B := by
      conv_rhs => rw [← pow_one (min (1 / 4) B)]
      exact pow_le_pow_of_le_one hmin_pos.le ((min_le_left _ _).trans (by norm_num))
        (by have := P.hk; omega)
    calc 4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * (min (1 / 4) B) ^ (P.k - 1)
        ≤ 4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) * B :=
          mul_le_mul_of_nonneg_left (hpow.trans (min_le_right _ _)) (by have := P.hp0; positivity)
      _ = (1 / 40 : ℝ) / 2 := by
          simp only [B]
          rw [show 4 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1) *
              ((1 / 40 : ℝ) / (8 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1))) =
              ((1 / 40 : ℝ) / 2) *
                ((8 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1)) /
                  (8 * (rCr P.p + 1) * (P.p / (1 - P.p) + 1))) by ring,
            div_self hden_pos.ne', mul_one]
      _ ≤ 1 / 40 := by norm_num
  have hcont_C : ContinuousAt
      (fun x : ℝ => 1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) * (1 - x) ^ (P.k - 1)) 0 :=
    continuousAt_const.sub (continuousAt_const.mul
      ((continuousAt_const.sub continuousAt_id).pow (P.k - 1)))
  have hval_C : 1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) * (1 - (0 : ℝ)) ^ (P.k - 1) <
      omega P.α P.p P.k / (2 * P.α) := by
    simp only [sub_zero, one_pow, mul_one]
    have hrew : 1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) = omega P.α P.p P.k / P.α := by
      rw [omega_eq, show (1 + P.α * (1 - rCr P.p * P.p * (P.k : ℝ))) / P.α =
          1 / P.α + (P.α / P.α) * (1 - rCr P.p * P.p * (P.k : ℝ)) by ring,
        div_self hα_pos.ne']; ring
    rw [hrew, div_lt_div_iff₀ hα_pos (by positivity)]; nlinarith [P.hω]
  obtain ⟨ε₂, hε₂_pos, hε₂_half, hε₂_small⟩ :
      ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ < 1 / 2 ∧
        1 / P.α + 1 - rCr P.p * P.p * (P.k : ℝ) * (1 - ε₂) ^ (P.k - 1) <
          omega P.α P.p P.k / (2 * P.α) := by
    have hev := hcont_C.eventually (gt_mem_nhds hval_C)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    refine ⟨min (1 / 4) (δ / 2), lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), hδ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (by positivity))]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hf1 : modelRBF P.k P.p (rCr P.p) ε₁ < 0 :=
    modelRBF_neg_of_mem_Ioo P.hk P.hp0 P.hp1 P.hkp hrcr_pos le_rfl hε₁_pos (by linarith)
  have hf2 : modelRBF P.k P.p (rCr P.p) (1 - ε₂) < 0 :=
    modelRBF_neg_of_mem_Ioo P.hk P.hp0 P.hp1 P.hkp hrcr_pos le_rfl (by linarith) (by linarith)
  set c₀ := -max (modelRBF P.k P.p (rCr P.p) ε₁) (modelRBF P.k P.p (rCr P.p) (1 - ε₂))
  have hc₀_pos : 0 < c₀ := by simp only [c₀, neg_pos, max_lt_iff]; exact ⟨hf1, hf2⟩
  exact ⟨ε₁, ε₂, c₀, hε₁_pos, hε₁_half, hε₁_small, hε₂_pos, hε₂_half, hε₂_small, hc₀_pos,
    le_of_eq (neg_neg _).symm⟩

/-- Auxiliary eventual smallness inequalities used across Ranges A, B, and C in Lemma 2.4. -/
theorem selfUnsat_small_ev (P : ModelRBParams) {d : ℕ → ℕ} {c₀ : ℝ}
    (hc₀_pos : 0 < c₀)
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (hlogd_atTop : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop)
    (hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1))) ≤ 1 / (64 * (n : ℝ) ^ 2) ∧
      (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) ≤ (d n : ℝ) ∧
      2 * (d n : ℝ) ^ (-c₀ / 4) ≤ 1 / 2 ∧
      (2 * (P.k : ℝ) + 1 : ℝ) ≤ (c₀ / 4) * ((n - 1 : ℕ) : ℝ) ∧
      (d n : ℝ) ^ (omega P.α P.p P.k / (4 * P.α)) ≤ 1 / 2 ∧
      (d n : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) *
        Real.log (d n : ℝ)) ≤ 1 ∧
      (8 : ℝ) * (n : ℝ) ^ (-(9 / 2 : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 2) ∧
      (16 : ℝ) * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) ∧
      2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
        Real.log (d n : ℝ) * (d n : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) ≤
          1 / (64 * (n : ℝ) ^ 2) := by
  have hα_pos : 0 < P.α := P.alpha_pos
  have hαk_gt : 300 < P.α * (P.k : ℝ) := P.alpha_mul_k_gt
  have hrcr_pos : 0 < rCr P.p := P.rCr_pos
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have ht_sub : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn => by simp [Nat.cast_sub hn]; ring)
  have hs1 : ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1))) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
    have hlim : Tendsto (fun n : ℕ => (128 : ℝ) * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (n - 1))
        atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r := (1 / 2 : ℝ)) (by norm_num)
      have h2 : Tendsto (fun n : ℕ => (256 : ℝ) * ((n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n))
          atTop (𝓝 0) := by simpa using h1.const_mul 256
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_add, pow_one]
      rw [hpow]; ring
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop 1] with n hlt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [le_div_iff₀ (by positivity)]
    linarith [show 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (n - 1)) * (64 * (n : ℝ) ^ 2) =
      128 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (n - 1) by ring]
  have hs2 : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) ≤ (d n : ℝ) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(1 : ℝ) * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
    have h2 : Tendsto (fun n : ℕ =>
        (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) *
          (Real.log (d n : ℝ) * (d n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => Real.log (d n : ℝ) * (d n : ℝ)⁻¹) atTop (𝓝 0) := by
        refine (h1.comp hlogd_atTop).congr' ?_
        filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
        have hd_pos : (0 : ℝ) < (d n : ℝ) :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
        simp only [Function.comp_apply, Real.rpow_one, neg_one_mul, Real.exp_neg,
          Real.exp_log hd_pos]
      simpa using h3.const_mul ((4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)))
    filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), hd_ge,
      eventually_ge_atTop 2] with n hlt hdn hn2
    have hd_pos : (0 : ℝ) < (d n : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
    have hrew : (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ)) * (d n : ℝ)⁻¹ =
        (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ)) * (Real.log (d n : ℝ) * (d n : ℝ)⁻¹) := by
      ring
    have := (mul_inv_le_iff₀ hd_pos).mp (show (4 : ℝ) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) *
        Real.log (d n : ℝ)) * (d n : ℝ)⁻¹ ≤ 1 by linarith)
    linarith
  have hs3 : ∀ᶠ n : ℕ in atTop, 2 * (d n : ℝ) ^ (-c₀ / 4) ≤ 1 / 2 := by
    have ht := ((tendsto_rpow_neg_atTop
      (show (0 : ℝ) < c₀ / 4 by positivity)).comp hd_atTop).const_mul 2
    rw [mul_zero] at ht
    simpa [neg_div] using (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h => h.le
  have hs4 : ∀ᶠ n : ℕ in atTop, (2 * (P.k : ℝ) + 1 : ℝ) ≤ (c₀ / 4) * ((n - 1 : ℕ) : ℝ) :=
    (ht_sub.const_mul_atTop (by positivity : (0 : ℝ) < c₀ / 4)).eventually (eventually_ge_atTop _)
  have hs5 : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ (omega P.α P.p P.k / (4 * P.α)) ≤ 1 / 2 := by
    have hneg : 0 < -omega P.α P.p P.k / (4 * P.α) :=
      div_pos (by linarith [P.hω]) (by positivity)
    have ht := (tendsto_rpow_neg_atTop hneg).comp hd_atTop
    simpa [neg_div, neg_neg] using
      (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hs6 : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) * ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) *
        Real.log (d n : ℝ)) ≤ 1 := by
    have hneg : 0 < -omega P.α P.p P.k / (8 * P.α) :=
      div_pos (by linarith [P.hω]) (by positivity)
    have h1 :
        Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(-omega P.α P.p P.k / (8 * P.α)) * x))
        atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hneg
    have h2 : Tendsto (fun n : ℕ =>
        (d n : ℝ) ^ (omega P.α P.p P.k / (8 * P.α)) *
          ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ) * Real.log (d n : ℝ))) atTop (𝓝 0) := by
      have h3 := (h1.comp hlogd_atTop).const_mul ((4 / 5 : ℝ) * rCr P.p * (P.k : ℝ))
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
      have hd_pos : (0 : ℝ) < (d n : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
      simp only [Function.comp_apply, Real.rpow_one]
      rw [Real.rpow_def_of_pos hd_pos]; ring_nf
    exact (h2.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hs7 : ∀ᶠ n : ℕ in atTop, (8 : ℝ) * (n : ℝ) ^ (-(9 / 2 : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 128] with n hn128
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h128 : (128 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn128
    have hle1 : (n : ℝ) ^ (-(9 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4eq : (n : ℝ) ^ (-(4 : ℝ)) = ((n : ℝ) ^ 2 * (n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by
        rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
          ← Real.rpow_add hn_pos]; norm_num]
    have hn2_ge : (128 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : (8 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ 2)⁻¹ ≤ (8 : ℝ) * ((n : ℝ) ^ 2 * 128)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left hn2_ge (by positivity))) (by norm_num)
    have h2 : (8 : ℝ) * ((n : ℝ) ^ 2 * 128)⁻¹ = 1 / (16 * (n : ℝ) ^ 2) := by
      rw [show (n : ℝ) ^ 2 * 128 = 8 * (16 * (n : ℝ) ^ 2) by ring, mul_inv, one_div]; ring
    linarith
  have hs8 : ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdn_le : (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) ≤ (n : ℝ) ^ (-(30 : ℝ)) := by
      calc _ ≤ ((n : ℝ) ^ P.α) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos P.α) hdn
              (by have := P.k_pos; linarith)
        _ = (n : ℝ) ^ (-(10 / 100 : ℝ) * (P.α * (P.k : ℝ))) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-(30 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have h1024 : (16 : ℝ) * (n : ℝ) ^ (-(30 : ℝ)) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
      rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (30 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (28 : ℝ) by
        rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
          ← Real.rpow_add hn_pos]; norm_num]
      have h28 : (1024 : ℝ) ≤ (n : ℝ) ^ (28 : ℝ) := by
        have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [show (n : ℝ) ^ (28 : ℝ) = (n : ℝ) ^ (28 : ℕ) from Real.rpow_natCast _ 28]
        calc (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
          _ ≤ (n : ℝ) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2' 10
          _ ≤ (n : ℝ) ^ (28 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 : (16 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (28 : ℝ))⁻¹ ≤
          (16 : ℝ) * ((n : ℝ) ^ 2 * 1024)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith)) (by norm_num)
      have h2 : (16 : ℝ) * ((n : ℝ) ^ 2 * 1024)⁻¹ = 1 / (64 * (n : ℝ) ^ 2) := by
        rw [show (n : ℝ) ^ 2 * 1024 = 16 * (64 * (n : ℝ) ^ 2) by ring, mul_inv, one_div]; ring
      linarith
    linarith
  have hs9 : ∀ᶠ n : ℕ in atTop,
      2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
        Real.log (d n : ℝ) * (d n : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) ≤
          1 / (64 * (n : ℝ) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-((3 / 100 : ℝ) * (P.k : ℝ)) * x))
        atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (by have := P.k_pos; positivity)
    have h2 : ∀ᶠ n : ℕ in atTop,
        2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
          (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(3 / 100 : ℝ) * (P.k : ℝ))) ≤ 16 := by
      have h3 : Tendsto (fun n : ℕ =>
          2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
            (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(3 / 100 : ℝ) * (P.k : ℝ)))) atTop (𝓝 0) := by
        have h4 : Tendsto (fun n : ℕ =>
            Real.log (d n : ℝ) * (d n : ℝ) ^ (-(3 / 100 : ℝ) * (P.k : ℝ))) atTop (𝓝 0) := by
          refine (h1.comp hlogd_atTop).congr' ?_
          filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
          have hd_pos : (0 : ℝ) < (d n : ℝ) :=
            lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
          simp only [Function.comp_apply, Real.rpow_one]
          rw [Real.rpow_def_of_pos hd_pos]; congr 1; congr 1; ring
        simpa using h4.const_mul
          (2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)))
      exact (h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 16))).mono fun _ h => h.le
    filter_upwards [h2, hs8, hd_ge, eventually_ge_atTop 2] with n h2' h8' hdn hn2
    have hd_pos : (0 : ℝ) < (d n : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) P.α) hdn
    have hsplit : (d n : ℝ) ^ (-(13 / 100 : ℝ) * (P.k : ℝ)) =
        (d n : ℝ) ^ (-(3 / 100 : ℝ) * (P.k : ℝ)) * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    rw [hsplit]
    have hEq : 2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
        Real.log (d n : ℝ) *
        ((d n : ℝ) ^ (-(3 / 100 : ℝ) * (P.k : ℝ)) * (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ))) =
        (2 * ((81 / 100 : ℝ) * rCr P.p * (P.k : ℝ) * (P.p / (1 - P.p) + 1)) *
          (Real.log (d n : ℝ) * (d n : ℝ) ^ (-(3 / 100 : ℝ) * (P.k : ℝ)))) *
        (d n : ℝ) ^ (-(10 / 100 : ℝ) * (P.k : ℝ)) := by ring
    rw [hEq]
    have := mul_le_mul_of_nonneg_right h2'
      (Real.rpow_nonneg hd_pos.le (-(10 / 100 : ℝ) * (P.k : ℝ)))
    linarith
  filter_upwards [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9] with n a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

end Papers.arxiv_2302_09512
