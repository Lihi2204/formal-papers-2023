module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nguyen, "Polynomial formulations of
   Multivariable Arithmetic Progressions of Alternating Powers", arXiv:2312.00974,
   https://arxiv.org/abs/2312.00974. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00974.Asymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Joint Intended-Domain Non-Vacuity and Asymptotic Source Discrepancies

This module provides an explicit intended-domain non-vacuity witness for the hypotheses of the
repaired asymptotic theorems in `Papers.arxiv_2312_00974.Asymptotics` together with compiling
counterexamples documenting the statement discrepancies in Theorems 3 and 4 of
`main.tex`.

## Main declarations

- `intended_domain_joint_witness`: explicit joint witness in the intended non-integer domain
- `erratum_theorem4_prefactor_and_shift`, `erratum_theorem4_truncation`:
  counterexamples to the unamended asymptotic statement for `genEulerZetaCont`
- `erratum_theorem3_prefactor_and_remainder`, `erratum_theorem3_truncation_and_Nmin`:
  counterexamples to the unamended asymptotic statement for multivariable power sums

## Source correspondence

- `main.tex` (Section 1, lines 229–245; Section 4, lines 406–479):
  counterexamples verifying the discrepancies documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00974

open Asymptotics Complex Filter Finset Set
open scoped BigOperators Topology

/-! ### 1. Joint Intended-Domain Non-Vacuity and Source Discrepancy Counterexamples -/

section NonVacuityAndErrata

/-- Explicit witness in the intended non-integer domain jointly satisfying every hypothesis of
`theorem3_bound`, `theorem3_asymptotic`, `theorem4_bound`, and `theorem4_asymptotic`. -/
theorem intended_domain_joint_witness :
    let r : ℕ := 2
    let k : ℕ := 3
    let M : ℕ := 2
    let s : ℂ := 3 / 2
    let A : Fin 2 → ℕ := ![1, 2]
    let x : ℝ := 1 / 2
    0 < r ∧ 1 < k ∧ 1 ≤ M ∧ -1 < s.re ∧ s.re < (M : ℝ) ∧ (∀ n : ℤ, s ≠ (n : ℂ)) ∧
      (∀ p : Fin r, 0 < A p) ∧ (∀ p : Fin r, ¬ k ∣ A p) ∧ 0 < x ∧
      (ascPochhammer ℂ r).eval (s + 1) ≠ 0 ∧
      (k : ℝ) * ∑ p : Fin r, (A p : ℝ) < 10 := by
  intro r k M s A x
  have hs_re : s.re = 3 / 2 := by dsimp [s]; norm_num
  refine ⟨by decide, by decide, by decide, by rw [hs_re]; norm_num,
    by rw [hs_re]; norm_num, ?_, ?_, ?_, by dsimp [x]; norm_num, ?_, ?_⟩
  · intro n hn
    have hre := congrArg Complex.re hn
    rw [hs_re, Complex.intCast_re] at hre
    have hZ : (3 : ℤ) = 2 * n := by
      exact_mod_cast (by push_cast; linarith : (3 : ℝ) = ((2 * n : ℤ) : ℝ))
    omega
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · exact ascPochhammer_eval_add_one_ne_zero_of_neg_one_lt_re r (by rw [hs_re]; norm_num)
  · dsimp [r, k, A]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num

private lemma not_isBigO_nat_rpow_of_lt {α β : ℝ} (hαβ : α < β) {f : ℕ → ℂ}
    (hlow : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ β ≤ ‖f n‖) :
    ¬ Asymptotics.IsBigO Filter.atTop f (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  intro hbig
  obtain ⟨C, hC⟩ := hbig.bound
  obtain ⟨N₀, hN₀⟩ := hlow
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hC
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hba : 0 < β - α := sub_pos.mpr hαβ
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (N₀ : ℝ) (N₁ : ℝ)) (max 1 (C' ^ (β - α)⁻¹)))
  have hm1 : max (N₀ : ℝ) (N₁ : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hm2 : max 1 (C' ^ (β - α)⁻¹) < n := (le_max_right _ _).trans_lt hn
  have hx0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hm2.le)
  have h1 := hN₀ n (by exact_mod_cast ((le_max_left _ _).trans hm1.le : (N₀ : ℝ) ≤ n))
  have h2 := hN₁ n (by exact_mod_cast ((le_max_right _ _).trans hm1.le : (N₁ : ℝ) ≤ n))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at h2
  have h3 : (n : ℝ) ^ (β - α) * (n : ℝ) ^ α ≤ C' * (n : ℝ) ^ α := by
    rw [← Real.rpow_add hx0, sub_add_cancel]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (Real.rpow_nonneg hx0.le _)))
  have hC_lt : C' < (n : ℝ) ^ (β - α) := by
    calc C' = (C' ^ (β - α)⁻¹) ^ (β - α) := by
          rw [← Real.rpow_mul hC'.le, inv_mul_cancel₀ hba.ne', Real.rpow_one]
      _ < (n : ℝ) ^ (β - α) :=
          Real.rpow_lt_rpow (by positivity) ((le_max_right _ _).trans_lt hm2) hba
  exact absurd (le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hx0 α)) (not_le.mpr hC_lt)

private lemma not_isBigO_rpow_of_lt {α β : ℝ} (hαβ : α < β) {f : ℝ → ℂ}
    (hlow : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x ^ β ≤ ‖f x‖) :
    ¬ Asymptotics.IsBigO Filter.atTop f (fun x : ℝ ↦ x ^ α) := fun hbig ↦ by
  obtain ⟨X, hX⟩ := hlow
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge X
  exact not_isBigO_nat_rpow_of_lt hαβ
    ⟨N₀, fun n hn ↦ hX n (hN₀.trans (by exact_mod_cast hn))⟩
    (hbig.comp_tendsto tendsto_natCast_atTop_atTop)

private lemma twistedBernoulliStarSum_two_eval_five_halves (z : ℂ) :
    -((5 / 2 : ℂ) + 1)⁻¹ * twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 2 2 z ![1] =
      z ^ (5 / 2 : ℂ) + (15 / 4 : ℂ) * z ^ (3 / 2 : ℂ) := by
  have hs_ne : ∀ i ∈ Finset.range 1, (5 / 2 : ℂ) + 1 + (i : ℂ) ≠ 0 := fun i _ h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re,
      show (5 / 2 : ℂ).re = 5 / 2 by norm_num] at hre
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hbridge := twistedBernoulliStarSum_eq_taylorPoly (r := 1) (k := 2) (M := 2)
    (by decide) (by decide) (5 / 2 : ℂ) z (A := ![1]) (fun p ↦ by fin_cases p; decide) hs_ne
  have hc : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  have hA : (fun p : Fin 1 ↦ ((![1] p : ℤ) : ℂ)) = ![1] := by ext p; fin_cases p; simp
  have hy₀ : ((2 : ℕ) : ℂ) * ∑ p : Fin 1, ((![1] p : ℤ) : ℂ) = 2 := by simp
  have hpre : (2 : ℂ) ^ 1 / ((-(2 : ℕ) : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval ((5 / 2 : ℂ) + 1)) =
      -((5 / 2 : ℂ) + 1)⁻¹ := by simp [div_eq_mul_inv]; ring
  rw [hpre, show 2 + 1 - 1 = 2 by decide, Nat.cast_one] at hbridge
  rw [hbridge, hc, hy₀, hA, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Ring.choose_zero_right, Ring.choose_one_right,
    genEulerPoly_one_pi_I, Polynomial.eval_map, Polynomial.euler_zero, Polynomial.euler_one,
    Polynomial.eval₂_one, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  norm_num [show (5 / 2 : ℂ) - 1 = 3 / 2 by norm_num]

private lemma twistedBernoulliStarSum_three_eval_five_halves (z : ℂ) :
    -((5 / 2 : ℂ) + 1)⁻¹ * twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 3 2 z ![1] =
      z ^ (5 / 2 : ℂ) + (15 / 4 : ℂ) * z ^ (3 / 2 : ℂ) + (15 / 4 : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hs_ne : ∀ i ∈ Finset.range 1, (5 / 2 : ℂ) + 1 + (i : ℂ) ≠ 0 := fun i _ h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re,
      show (5 / 2 : ℂ).re = 5 / 2 by norm_num] at hre
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hbridge := twistedBernoulliStarSum_eq_taylorPoly (r := 1) (k := 2) (M := 3)
    (by decide) (by decide) (5 / 2 : ℂ) z (A := ![1]) (fun p ↦ by fin_cases p; decide) hs_ne
  have hc : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  have hA : (fun p : Fin 1 ↦ ((![1] p : ℤ) : ℂ)) = ![1] := by ext p; fin_cases p; simp
  have hy₀ : ((2 : ℕ) : ℂ) * ∑ p : Fin 1, ((![1] p : ℤ) : ℂ) = 2 := by simp
  have hpre : (2 : ℂ) ^ 1 / ((-(2 : ℕ) : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval ((5 / 2 : ℂ) + 1)) =
      -((5 / 2 : ℂ) + 1)⁻¹ := by simp [div_eq_mul_inv]; ring
  have hch2 : Ring.choose (5 / 2 : ℂ) 2 = 15 / 8 := by
    rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_right, descPochhammer_one,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one]
    norm_num
  have he2 : (Polynomial.euler 2).eval₂ (algebraMap ℚ ℂ) (2 : ℂ) = 2 := by
    rw [Polynomial.euler_two, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    norm_num
  rw [hpre, show 3 + 1 - 1 = 3 by decide, Nat.cast_one] at hbridge
  rw [hbridge, hc, hy₀, hA, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, Ring.choose_zero_right,
    Ring.choose_one_right, genEulerPoly_one_pi_I, Polynomial.eval_map, Polynomial.euler_zero,
    Polynomial.euler_one, Polynomial.eval₂_one, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C]
  rw [hch2, show (Polynomial.euler 2).eval₂ (algebraMap ℚ ℂ) (2 : ℂ) = 2 from he2]
  norm_num [show (5 / 2 : ℂ) - 1 = 3 / 2 by norm_num,
    show (5 / 2 : ℂ) - 2 = 1 / 2 by norm_num]

private lemma sub_rpow_five_halves_lower {x : ℝ} (hx : 8 ≤ x) :
    (25 / 24 : ℝ) * x ^ (3 / 2 : ℝ) ≤ (x - 1) ^ (5 / 2 : ℝ) - (x - 2) ^ (5 / 2 : ℝ) := by
  let a : ℝ := x - 2
  let b : ℝ := x - 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have ha5 : (a ^ (5 / 2 : ℝ)) ^ 2 = a ^ 5 := by
    rw [← Real.rpow_natCast (a ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul ha.le,
      show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  have hb5 : (b ^ (5 / 2 : ℝ)) ^ 2 = b ^ 5 := by
    rw [← Real.rpow_natCast (b ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hb.le,
      show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  have hb_le : b ≤ (5 / 4 : ℝ) * a := by dsimp [a, b]; linarith
  have hb_rpow_le : b ^ (5 / 2 : ℝ) ≤ 2 * a ^ (5 / 2 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
    rw [hb5, mul_pow, ha5]
    have hpow5 : b ^ 5 ≤ ((5 / 4 : ℝ) * a) ^ 5 :=
      pow_le_pow_left₀ hb.le hb_le 5
    have hnum : ((5 / 4 : ℝ) * a) ^ 5 ≤ (2 : ℝ) ^ 2 * a ^ 5 := by
      rw [mul_pow]; nlinarith [pow_nonneg ha.le 5]
    exact hpow5.trans hnum
  have hdiff5 : 5 * a ^ 4 ≤ b ^ 5 - a ^ 5 := by
    have hba : b = a + 1 := by dsimp [a, b]; ring
    rw [hba]
    have hpow : (a + 1) ^ 5 - a ^ 5 - 5 * a ^ 4 =
        10 * a ^ 3 + 10 * a ^ 2 + 5 * a + 1 := by ring
    nlinarith [pow_nonneg ha.le 3, pow_nonneg ha.le 2]
  have ha4 : a ^ 4 = a ^ (3 / 2 : ℝ) * a ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add ha, show (3 / 2 : ℝ) + 5 / 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have hprod : (5 / 3 : ℝ) * a ^ (3 / 2 : ℝ) * (3 * a ^ (5 / 2 : ℝ)) ≤
      (b ^ (5 / 2 : ℝ) - a ^ (5 / 2 : ℝ)) * (3 * a ^ (5 / 2 : ℝ)) := by
    calc (5 / 3 : ℝ) * a ^ (3 / 2 : ℝ) * (3 * a ^ (5 / 2 : ℝ))
        = 5 * (a ^ (3 / 2 : ℝ) * a ^ (5 / 2 : ℝ)) := by ring
      _ = 5 * a ^ 4 := by rw [← ha4]
      _ ≤ b ^ 5 - a ^ 5 := hdiff5
      _ = (b ^ (5 / 2 : ℝ)) ^ 2 - (a ^ (5 / 2 : ℝ)) ^ 2 := by rw [hb5, ha5]
      _ = (b ^ (5 / 2 : ℝ) - a ^ (5 / 2 : ℝ)) * (b ^ (5 / 2 : ℝ) + a ^ (5 / 2 : ℝ)) := by ring
      _ ≤ (b ^ (5 / 2 : ℝ) - a ^ (5 / 2 : ℝ)) * (3 * a ^ (5 / 2 : ℝ)) := by
          have hsub_nn : 0 ≤ b ^ (5 / 2 : ℝ) - a ^ (5 / 2 : ℝ) :=
            sub_nonneg.mpr (Real.rpow_le_rpow ha.le (by dsimp [a, b]; linarith) (by norm_num))
          exact mul_le_mul_of_nonneg_left (by linarith) hsub_nn
  have hstep1 : (5 / 3 : ℝ) * a ^ (3 / 2 : ℝ) ≤ b ^ (5 / 2 : ℝ) - a ^ (5 / 2 : ℝ) :=
    le_of_mul_le_mul_right hprod (by positivity)
  have h34_ge : (5 / 8 : ℝ) ≤ (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
    rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hxa : (3 / 4 : ℝ) * x ≤ a := by dsimp [a]; linarith
  have hstep2 : (25 / 24 : ℝ) * x ^ (3 / 2 : ℝ) ≤ (5 / 3 : ℝ) * a ^ (3 / 2 : ℝ) := by
    calc (25 / 24 : ℝ) * x ^ (3 / 2 : ℝ)
        = (5 / 3 : ℝ) * ((5 / 8 : ℝ) * x ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (5 / 3 : ℝ) * ((3 / 4 : ℝ) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ)) := by gcongr
      _ = (5 / 3 : ℝ) * (((3 / 4 : ℝ) * x) ^ (3 / 2 : ℝ)) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ (5 / 3 : ℝ) * a ^ (3 / 2 : ℝ) := by
          gcongr
  exact hstep2.trans hstep1

/-- Erratum counterexample for the Theorem 4 prefactor and shift: for `r = 1`, `k = 2`,
`A = ![1]`, `s = 5 / 2` (`q = 3 = ⌈Re(s)⌉`), all standing hypotheses hold, yet:
(a) the literal unamended Theorem 4 RHS leaves a discrepancy `≥ 4 * x ^ (5 / 2 : ℝ)` for large
    `x`, hence is not `O(x ^ (s.re - 3 + 2))`;
(b) even with the repaired prefactor and `M = 2`, replacing `(x - 2)` by `(x - 1)` leaves a
    discrepancy `≥ x ^ (3 / 2 : ℝ)` for large `x`, hence is not `O(x ^ (s.re - 2))`. -/
theorem erratum_theorem4_prefactor_and_shift :
    let s : ℂ := 5 / 2
    let A : Fin 1 → ℕ := ![1]
    (-1 < s.re) ∧ (∀ p : Fin 1, 0 < A p) ∧ (∀ p : Fin 1, ¬ 2 ∣ A p) ∧
      Int.ceil s.re = 3 ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        4 * x ^ (5 / 2 : ℝ) ≤
          ‖genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] -
            2 / ((2 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (s + 2)) *
              twistedBernoulliStarSum (s + 1) 3 2 (((x - 1 : ℝ) : ℂ)) ![1]‖) ∧
      ¬ Asymptotics.IsBigO Filter.atTop
          (fun x : ℝ ↦
            genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] -
              2 / ((2 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (s + 2)) *
                twistedBernoulliStarSum (s + 1) 3 2 (((x - 1 : ℝ) : ℂ)) ![1])
          (fun x : ℝ ↦ x ^ (s.re - 3 + 2)) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        x ^ (3 / 2 : ℝ) ≤
          ‖genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] -
            (2 : ℂ) ^ 1 / ((-(2 : ℂ)) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1)) *
              twistedBernoulliStarSum (s + 1) 2 2 (((x - 1 : ℝ) : ℂ)) ![1]‖) ∧
      ¬ Asymptotics.IsBigO Filter.atTop
          (fun x : ℝ ↦
            genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] -
              (2 : ℂ) ^ 1 / ((-(2 : ℂ)) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1)) *
                twistedBernoulliStarSum (s + 1) 2 2 (((x - 1 : ℝ) : ℂ)) ![1])
          (fun x : ℝ ↦ x ^ (s.re - 2)) := by
  intro s A
  have hs_re : s.re = 5 / 2 := by dsimp [s]; norm_num
  have hceil : Int.ceil s.re = 3 := by
    rw [hs_re, Int.ceil_eq_iff]; constructor <;> norm_num
  obtain ⟨C3, hC3_pos, hC3⟩ := theorem4_bound (r := 1) (k := 2) (M := 3) (by decide) (by decide)
    (s := s) (by rw [hs_re]; norm_num) (by rw [hs_re]; norm_num) (A := A)
    (fun p ↦ by fin_cases p; decide) (fun p ↦ by fin_cases p; decide)
  let C2 : ℝ := C3 + 15 / 4
  have hC2_pos : 0 < C2 := by dsimp [C2]; linarith
  have hc : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  have hAR : (fun p : Fin 1 ↦ ((A p : ℕ) : ℝ)) = ![1] := by ext p; fin_cases p; simp [A]
  have hAZ : (fun p : Fin 1 ↦ ((A p : ℕ) : ℤ)) = ![1] := by ext p; fin_cases p; simp [A]
  have hy₀ : ((2 : ℕ) : ℝ) * ∑ p : Fin 1, ((A p : ℕ) : ℝ) = 2 := by simp [A]
  have hC2' : ∀ x : ℝ, 3 < x →
      ‖genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] -
        ((((x - 2 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
          (15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (3 / 2 : ℂ))‖ ≤
        C2 * (x - 2) ^ (1 / 2 : ℝ) := fun x hx ↦ by
    have hb := hC3 x (by rw [hy₀]; linarith)
    have hpre : (2 : ℂ) ^ 1 / ((-(2 : ℕ) : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1)) =
        -(s + 1)⁻¹ := by simp [div_eq_mul_inv]; ring
    rw [hc, hy₀, hAR, hAZ, hs_re, hpre] at hb
    dsimp [s] at hb ⊢
    rw [Nat.cast_one, twistedBernoulliStarSum_three_eval_five_halves] at hb
    have hxm2_ge1 : (1 : ℝ) ≤ x - 2 := by linarith
    have hpow_le : (x - 2) ^ ((5 / 2 : ℝ) - 3) ≤ (x - 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hxm2_ge1 (by norm_num)
    have hnorm12 : ‖(15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖ =
        (15 / 4 : ℝ) * (x - 2) ^ (1 / 2 : ℝ) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < x - 2),
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
        show (15 / 4 : ℂ) = ((15 / 4 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hsplit : genEulerZetaCont (-(5 / 2 : ℂ)) x (Real.pi * Complex.I) ![1] -
          ((((x - 2 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
            (15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (3 / 2 : ℂ)) =
        (genEulerZetaCont (-(5 / 2 : ℂ)) x (Real.pi * Complex.I) ![1] -
          ((((x - 2 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
            (15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (3 / 2 : ℂ) +
            (15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ))) +
        (15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by ring
    rw [hsplit]
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ C3 * (x - 2) ^ ((5 / 2 : ℝ) - 3) + (15 / 4 : ℝ) * (x - 2) ^ (1 / 2 : ℝ) := by
          rw [hnorm12]; linarith [hb]
      _ ≤ C3 * (x - 2) ^ (1 / 2 : ℝ) + (15 / 4 : ℝ) * (x - 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = C2 * (x - 2) ^ (1 / 2 : ℝ) := by dsimp [C2]; ring
  have hpart_a : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      4 * x ^ (5 / 2 : ℝ) ≤
        ‖genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] -
          2 / ((2 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (s + 2)) *
            twistedBernoulliStarSum (s + 1) 3 2 (((x - 1 : ℝ) : ℂ)) ![1]‖ := by
    let X := max 16 (C2 + 1)
    refine ⟨X, fun x hx ↦ ?_⟩
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
    have hxC : C2 + 1 ≤ x := (le_max_right _ _).trans hx
    have hx3 : 3 < x := by linarith
    have hx1 : (0 : ℝ) < x - 1 := by linarith
    have hxm2 : (0 : ℝ) < x - 2 := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    have hlit : 2 / ((2 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (s + 2)) *
        twistedBernoulliStarSum (s + 1) 3 2 (((x - 1 : ℝ) : ℂ)) ![1] =
        (-7 : ℂ) * ((((x - 1 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
          (15 / 4 : ℂ) * (((x - 1 : ℝ) : ℂ)) ^ (3 / 2 : ℂ) +
          (15 / 4 : ℂ) * (((x - 1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) := by
      have htb := congrArg (· * (-2 * ((5 / 2 : ℂ) + 1)))
        (twistedBernoulliStarSum_three_eval_five_halves (((x - 1 : ℝ) : ℂ)))
      have hs0 : ((5 / 2 : ℂ) + 1) ≠ 0 := by norm_num
      have htb' : 2 * twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 3 2 (((x - 1 : ℝ) : ℂ)) ![1] =
          (-7 : ℂ) * ((((x - 1 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
            (15 / 4 : ℂ) * (((x - 1 : ℝ) : ℂ)) ^ (3 / 2 : ℂ) +
            (15 / 4 : ℂ) * (((x - 1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) := by
        calc 2 * twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 3 2 (((x - 1 : ℝ) : ℂ)) ![1]
            = (-((5 / 2 : ℂ) + 1)⁻¹ *
                twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 3 2 (((x - 1 : ℝ) : ℂ)) ![1]) *
                (-2 * ((5 / 2 : ℂ) + 1)) := by field_simp [hs0]
          _ = _ := by rw [htb]; ring
      dsimp [s]; simpa using htb'
    rw [hlit]
    let main : ℂ := (((x - 2 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
      (15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (3 / 2 : ℂ)
    let rhs : ℂ := (-7 : ℂ) * ((((x - 1 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
      (15 / 4 : ℂ) * (((x - 1 : ℝ) : ℂ)) ^ (3 / 2 : ℂ) +
      (15 / 4 : ℂ) * (((x - 1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ))
    have hdiff_real : main - rhs =
        ((((x - 2) ^ (5 / 2 : ℝ) + (15 / 4) * (x - 2) ^ (3 / 2 : ℝ) +
          7 * ((x - 1) ^ (5 / 2 : ℝ) + (15 / 4) * (x - 1) ^ (3 / 2 : ℝ) +
            (15 / 4) * (x - 1) ^ (1 / 2 : ℝ)) : ℝ) : ℂ)) := by
      dsimp only [main, rhs]
      push_cast
      rw [Complex.ofReal_cpow hxm2.le, Complex.ofReal_cpow hxm2.le,
        Complex.ofReal_cpow hx1.le, Complex.ofReal_cpow hx1.le,
        Complex.ofReal_cpow hx1.le]
      push_cast; ring
    have hlow_main : 8 * ((7 / 8 : ℝ) * x) ^ (5 / 2 : ℝ) ≤ ‖main - rhs‖ := by
      rw [hdiff_real, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ((7 / 8 : ℝ) * x) ^ (5 / 2 : ℝ) ≤ (x - 2) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : ((7 / 8 : ℝ) * x) ^ (5 / 2 : ℝ) ≤ (x - 1) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h3 : 0 ≤ (15 / 4 : ℝ) * (x - 2) ^ (3 / 2 : ℝ) := by positivity
      have h4 : 0 ≤ 7 * ((15 / 4 : ℝ) * (x - 1) ^ (3 / 2 : ℝ) +
          (15 / 4 : ℝ) * (x - 1) ^ (1 / 2 : ℝ)) := by positivity
      linarith
    have h78 : (5 / 8 : ℝ) ≤ (7 / 8 : ℝ) ^ (5 / 2 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
      rw [← Real.rpow_natCast ((7 / 8 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have h5x : 5 * x ^ (5 / 2 : ℝ) ≤ ‖main - rhs‖ := by
      calc 5 * x ^ (5 / 2 : ℝ)
          = 8 * ((5 / 8 : ℝ) * x ^ (5 / 2 : ℝ)) := by ring
        _ ≤ 8 * ((7 / 8 : ℝ) ^ (5 / 2 : ℝ) * x ^ (5 / 2 : ℝ)) := by gcongr
        _ = 8 * ((7 / 8 : ℝ) * x) ^ (5 / 2 : ℝ) := by
            rw [← Real.mul_rpow (by norm_num) hx0.le]
        _ ≤ ‖main - rhs‖ := hlow_main
    have herr : C2 * (x - 2) ^ (1 / 2 : ℝ) ≤ x ^ (5 / 2 : ℝ) := by
      have hxm_le : (x - 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hxm2.le (by linarith) (by norm_num)
      have hxp : x * x ^ (1 / 2 : ℝ) ≤ x * x ^ (3 / 2 : ℝ) := by
        have : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        gcongr
      have hx52 : x * x ^ (3 / 2 : ℝ) = x ^ (5 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      calc C2 * (x - 2) ^ (1 / 2 : ℝ)
          ≤ C2 * x ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ x * x ^ (1 / 2 : ℝ) := by gcongr; linarith
        _ ≤ x * x ^ (3 / 2 : ℝ) := hxp
        _ = x ^ (5 / 2 : ℝ) := hx52
    have htri := norm_sub_norm_le (main - rhs)
      (main - genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1])
    have hrew : (main - rhs) - (main - genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1]) =
        genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] - rhs := by ring
    rw [hrew, norm_sub_rev main (genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1])] at htri
    linarith [hC2' x hx3]
  have hpart_b : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      x ^ (3 / 2 : ℝ) ≤
        ‖genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] -
          (2 : ℂ) ^ 1 / ((-(2 : ℂ)) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1)) *
            twistedBernoulliStarSum (s + 1) 2 2 (((x - 1 : ℝ) : ℂ)) ![1]‖ := by
    let X := max 8 (24 * C2 + 1)
    refine ⟨X, fun x hx ↦ ?_⟩
    have hx8 : 8 ≤ x := (le_max_left _ _).trans hx
    have hxC : 24 * C2 + 1 ≤ x := (le_max_right _ _).trans hx
    have hx3 : 3 < x := by linarith
    have hx1 : (0 : ℝ) < x - 1 := by linarith
    have hxm2 : (0 : ℝ) < x - 2 := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    have hpre : (2 : ℂ) ^ 1 / ((-(2 : ℂ)) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1)) = -(s + 1)⁻¹ := by
      simp [div_eq_mul_inv]; ring
    rw [hpre]
    dsimp [s]
    rw [twistedBernoulliStarSum_two_eval_five_halves]
    let main : ℂ := (((x - 2 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
      (15 / 4 : ℂ) * (((x - 2 : ℝ) : ℂ)) ^ (3 / 2 : ℂ)
    let rhs : ℂ := (((x - 1 : ℝ) : ℂ)) ^ (5 / 2 : ℂ) +
      (15 / 4 : ℂ) * (((x - 1 : ℝ) : ℂ)) ^ (3 / 2 : ℂ)
    have hdiff_real : rhs - main =
        (((((x - 1) ^ (5 / 2 : ℝ) - (x - 2) ^ (5 / 2 : ℝ)) +
          (15 / 4) * ((x - 1) ^ (3 / 2 : ℝ) - (x - 2) ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) := by
      dsimp only [main, rhs]
      push_cast
      rw [Complex.ofReal_cpow hxm2.le, Complex.ofReal_cpow hxm2.le,
        Complex.ofReal_cpow hx1.le, Complex.ofReal_cpow hx1.le]
      push_cast; ring
    have h32_nn : 0 ≤ (x - 1) ^ (3 / 2 : ℝ) - (x - 2) ^ (3 / 2 : ℝ) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hxm2.le (by linarith) (by norm_num))
    have h52_low := sub_rpow_five_halves_lower hx8
    have hlow_main : (25 / 24 : ℝ) * x ^ (3 / 2 : ℝ) ≤ ‖rhs - main‖ := by
      rw [hdiff_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [h52_low, h32_nn, Real.rpow_nonneg hx0.le (3 / 2 : ℝ)])]
      linarith
    have herr : C2 * (x - 2) ^ (1 / 2 : ℝ) ≤ (1 / 24 : ℝ) * x ^ (3 / 2 : ℝ) := by
      have hxm_le : (x - 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hxm2.le (by linarith) (by norm_num)
      have hx32 : x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      calc C2 * (x - 2) ^ (1 / 2 : ℝ)
          ≤ C2 * x ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ ((1 / 24 : ℝ) * x) * x ^ (1 / 2 : ℝ) := by gcongr; linarith
        _ = (1 / 24 : ℝ) * (x * x ^ (1 / 2 : ℝ)) := by ring
        _ = (1 / 24 : ℝ) * x ^ (3 / 2 : ℝ) := by rw [hx32]
    have htri := norm_sub_norm_le (rhs - main)
      (genEulerZetaCont (-((5 / 2 : ℂ))) x (Real.pi * Complex.I) ![1] - main)
    have hrew : (rhs - main) -
        (genEulerZetaCont (-((5 / 2 : ℂ))) x (Real.pi * Complex.I) ![1] - main) =
        rhs - genEulerZetaCont (-((5 / 2 : ℂ))) x (Real.pi * Complex.I) ![1] := by ring
    rw [hrew,
      norm_sub_rev rhs (genEulerZetaCont (-((5 / 2 : ℂ))) x (Real.pi * Complex.I) ![1])] at htri
    have hC2_x : ‖genEulerZetaCont (-((5 / 2 : ℂ))) x (Real.pi * Complex.I) ![1] - main‖ ≤
        C2 * (x - 2) ^ (1 / 2 : ℝ) := by
      simpa [s, main] using hC2' x hx3
    linarith
  refine ⟨by rw [hs_re]; norm_num, fun p ↦ by fin_cases p; decide,
    fun p ↦ by fin_cases p; decide, hceil, hpart_a, ?_, hpart_b, ?_⟩
  · refine not_isBigO_rpow_of_lt (by rw [hs_re]; norm_num : s.re - 3 + 2 < 5 / 2) ?_
    obtain ⟨X, hX⟩ := hpart_a
    exact ⟨max X 0, fun x hx ↦ (by
      have : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg ((le_max_right X 0).trans hx) _
      linarith [hX x ((le_max_left X 0).trans hx)])⟩
  · refine not_isBigO_rpow_of_lt (by rw [hs_re]; norm_num : s.re - 2 < 3 / 2) ?_
    exact hpart_b

private lemma twistedBernoulliStarSum_dim2_one_eval_half (z : ℂ) :
    (2 : ℂ) ^ 2 / ((-(2 : ℂ)) ^ 2 * (ascPochhammer ℂ 2).eval ((1 / 2 : ℂ) + 1)) *
        twistedBernoulliStarSum ((1 / 2 : ℂ) + 2) 2 2 z ![1, 1] =
      z ^ (1 / 2 : ℂ) := by
  have hs_ne : ∀ i ∈ Finset.range 2, (1 / 2 : ℂ) + 1 + (i : ℂ) ≠ 0 := fun i _ h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re,
      show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hre
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hbridge := twistedBernoulliStarSum_eq_taylorPoly (r := 2) (k := 2) (M := 1)
    (by decide) (by decide) (1 / 2 : ℂ) z (A := ![1, 1]) (fun p ↦ by fin_cases p <;> decide)
    hs_ne
  have hc : (2 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I := by ring
  have hy₀ : (2 : ℂ) * ∑ p : Fin 2, ((![1, 1] p : ℤ) : ℂ) = 4 := by
    simp [Fin.sum_univ_two]; norm_num
  have hA : (fun p : Fin 2 ↦ ((![1, 1] p : ℤ) : ℂ)) = ![1, 1] := by
    ext p; fin_cases p <;> simp
  have hE0 : (genEulerPoly (Real.pi * Complex.I) ![1, 1] 0).eval 4 = 1 := by
    rw [genEulerPoly_zero, Polynomial.eval_C, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      Complex.exp_pi_mul_I]
    norm_num
  rw [Nat.cast_ofNat] at hbridge
  rw [hbridge, hc, hy₀, hA, Finset.sum_range_one, hE0]
  simp

/-- Erratum counterexample for the Theorem 4 truncation at `q = ⌈Re(s)⌉`: for `r = 2`, `k = 2`,
`A = ![1, 1]`, `s = 1 / 2` (`q = 1 = ⌈Re(s)⌉`), `twistedBernoulliStarSum (s + 2) 1 2 z ![1, 1]`
vanishes identically for all `z`, while `‖ζ_E(-s, x, π i; ![1, 1])‖ ≥ (1 / 2) * x ^ (1 / 2)` for
all large `x`. -/
theorem erratum_theorem4_truncation :
    let s : ℂ := 1 / 2
    let A : Fin 2 → ℕ := ![1, 1]
    (-1 < s.re) ∧ (∀ p : Fin 2, 0 < A p) ∧ (∀ p : Fin 2, ¬ 2 ∣ A p) ∧
      Int.ceil s.re = 1 ∧
      (∀ z : ℂ, twistedBernoulliStarSum (s + 2) 1 2 z ![1, 1] = 0) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) ≤
          ‖genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1, 1]‖) := by
  intro s A
  have hs_re : s.re = 1 / 2 := by dsimp [s]; norm_num
  have hceil : Int.ceil s.re = 1 := by
    rw [hs_re, Int.ceil_eq_iff]; constructor <;> norm_num
  have hzero : ∀ z : ℂ, twistedBernoulliStarSum (s + 2) 1 2 z ![1, 1] = 0 := fun z ↦ by
    rw [twistedBernoulliStarSum_def, Finset.sum_range_succ, Finset.sum_range_one]
    rw [mvTwistedBernoulliStar_eq_zero_of_lt (r := 2) (j := 0) (by decide),
      mvTwistedBernoulliStar_eq_zero_of_lt (r := 2) (j := 1) (by decide)]
    simp
  obtain ⟨C, hC0, hC⟩ := theorem4_bound (r := 2) (k := 2) (M := 1) (by decide) (by decide)
    (s := s) (by rw [hs_re]; norm_num) (by rw [hs_re]; norm_num) (A := A)
    (fun p ↦ by fin_cases p <;> decide) (fun p ↦ by fin_cases p <;> decide)
  have hc : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  have hAR : (fun p : Fin 2 ↦ ((A p : ℕ) : ℝ)) = ![1, 1] := by
    ext p; fin_cases p <;> simp [A]
  have hAZ : (fun p : Fin 2 ↦ ((A p : ℕ) : ℤ)) = ![1, 1] := by
    ext p; fin_cases p <;> simp [A]
  have hy₀ : ((2 : ℕ) : ℝ) * ∑ p : Fin 2, ((A p : ℕ) : ℝ) = 4 := by simp [A]; norm_num
  refine ⟨by rw [hs_re]; norm_num, fun p ↦ by fin_cases p <;> decide,
    fun p ↦ by fin_cases p <;> decide, hceil, hzero, ?_⟩
  let X : ℝ := max 8 (2 * (8 * C) ^ 2 + 8)
  refine ⟨X, fun x hx ↦ ?_⟩
  have hx8 : 8 ≤ x := (le_max_left _ _).trans hx
  have hxC : 2 * (8 * C) ^ 2 + 8 ≤ x := (le_max_right _ _).trans hx
  have hxm4 : 4 < x := by linarith
  have hxm4_pos : 0 < x - 4 := by linarith
  have hx0 : 0 < x := by linarith
  have hb := hC x (by rwa [hy₀])
  rw [hc, hy₀, hAR, hAZ, hs_re] at hb
  dsimp [s] at hb
  simp only [Nat.cast_one] at hb
  rw [twistedBernoulliStarSum_dim2_one_eval_half,
    show (((x - 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (((x - 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow hxm4_pos.le]; push_cast; rfl] at hb
  have hnorm_main : ‖(((x - 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = (x - 4) ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hxm4_pos.le _)]
  have htri := norm_sub_norm_le ((((x - 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    (genEulerZetaCont (-((1 / 2 : ℂ))) x (Real.pi * Complex.I) ![1, 1])
  rw [norm_sub_rev ((((x - 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)), hnorm_main] at htri
  have herr_le : C * (x - 4) ^ ((1 / 2 : ℝ) - 1) ≤ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) := by
    have hhalf_x : x / 2 ≤ x - 4 := by linarith
    have hpow_neg : (x - 4) ^ ((1 / 2 : ℝ) - 1) ≤ (x / 2) ^ (-(1 / 2 : ℝ)) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_x (by norm_num)
    have hsq : (8 * C) ^ 2 ≤ x / 2 := by linarith
    have h8C_le : 8 * C ≤ (x / 2) ^ (1 / 2 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
      rw [← Real.rpow_natCast ((x / 2) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      exact hsq
    have hinv_le : C * (x / 2) ^ (-(1 / 2 : ℝ)) ≤ (1 / 8 : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      linarith
    have hx_ge1 : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc C * (x - 4) ^ ((1 / 2 : ℝ) - 1)
        ≤ C * (x / 2) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ 1 / 8 := hinv_le
      _ = (1 / 8 : ℝ) * 1 := by ring
      _ ≤ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) := by gcongr
  have hmain_ge : (5 / 8 : ℝ) * x ^ (1 / 2 : ℝ) ≤ (x - 4) ^ (1 / 2 : ℝ) := by
    have hhalf_x : x / 2 ≤ x - 4 := by linarith
    have h1 : (x / 2) ^ (1 / 2 : ℝ) ≤ (x - 4) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hhalf_x (by norm_num)
    have h58 : (5 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      norm_num
    calc (5 / 8 : ℝ) * x ^ (1 / 2 : ℝ)
        ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by gcongr
      _ = (x / 2) ^ (1 / 2 : ℝ) := by
          rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hx0.le]
      _ ≤ (x - 4) ^ (1 / 2 : ℝ) := h1
  dsimp [s]
  linarith [hb]

/-- Erratum counterexample for the Theorem 3 prefactor and remainder: for `r = 1`, `k = 2`,
`A = ![1]`, `s = 5 / 2` (`q = 3`), `x = 1`, along `N n = ![n]`, the difference between the true
alternating power sum and the literal unamended Theorem 3 RHS exceeds `2 * (n : ℝ) ^ (5 / 2 : ℝ)`
for large `n`, hence is not `O((n : ℝ) ^ (s.re - 3 + 2))`. -/
theorem erratum_theorem3_prefactor_and_remainder :
    let s : ℂ := 5 / 2
    let A : Fin 1 → ℕ := ![1]
    let x : ℝ := 1
    let sumN : ℕ → ℂ := fun n ↦
      ∑ Midx ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (n + 1)),
        ((∑ l : Fin 1, (A l : ℝ) * (Midx l : ℝ)) + x : ℂ) ^ s *
          Complex.exp ((2 * Real.pi * Complex.I / 2) * ∑ l : Fin 1, (A l : ℂ) * (Midx l : ℂ))
    let litRHS : ℕ → ℂ := fun n ↦
      (1 / ((2 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (s + 2))) *
        ((-1 : ℂ) ^ 1 * Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1)) *
          twistedBernoulliStarSum (s + 1) 3 2 (((n : ℝ) + 1 : ℝ) : ℂ) ![1]) +
        (2 : ℂ)⁻¹ ^ 1 * genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1]
    (-1 < s.re) ∧ (∀ p : Fin 1, 0 < A p) ∧ (∀ p : Fin 1, ¬ 2 ∣ A p) ∧ 0 < x ∧
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 2 * (n : ℝ) ^ (5 / 2 : ℝ) ≤ ‖sumN n - litRHS n‖) ∧
      ¬ Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ sumN n - litRHS n)
          (fun n : ℕ ↦ (n : ℝ) ^ (s.re - 3 + 2)) := by
  intro s A x sumN litRHS
  have hs_re : s.re = 5 / 2 := by dsimp [s]; norm_num
  obtain ⟨C3, hC3_pos, hC3⟩ := theorem3_bound (r := 1) (k := 2) (M := 3) (by decide) (by decide)
    (by decide) (s := s) (by rw [hs_re]; norm_num) (by rw [hs_re]; norm_num) (A := A)
    (fun p ↦ by fin_cases p; decide) (fun p ↦ by fin_cases p; decide) (x := x) (by norm_num)
  have hmain_part : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      2 * (n : ℝ) ^ (5 / 2 : ℝ) ≤ ‖sumN n - litRHS n‖ := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 2 C3)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := Nat.cast_le (α := ℝ).mp
      ((le_trans (le_max_left _ _) hN₀).trans (Nat.cast_le.mpr hn))
    have hnC : C3 ≤ (n : ℝ) := (le_trans (le_max_right _ _) hN₀).trans (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := by positivity
    let N : Fin 1 → ℕ := ![n]
    have hN_pos : ∀ l : Fin 1, 0 < N l := fun l ↦ by fin_cases l; dsimp [N]; omega
    have h3 := hC3 N hN_pos
    have hc : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
    have hAR : (fun p : Fin 1 ↦ ((A p : ℕ) : ℝ)) = ![1] := by ext p; fin_cases p; simp [A]
    have hAZ : (fun p : Fin 1 ↦ ((A p : ℕ) : ℤ)) = ![1] := by ext p; fin_cases p; simp [A]
    have hy₀ : ((2 : ℕ) : ℝ) * ∑ p : Fin 1, ((A p : ℕ) : ℝ) = 2 := by simp [A]
    have hNmin : Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ N = n := by simp [N]
    have hfilt :
        Finset.univ.filter (fun S : Finset (Fin 1) ↦ S.Nonempty) = {({0} : Finset (Fin 1))} := by
      decide
    have hsumN_eq : sumN n =
        ∑ Midx ∈ Fintype.piFinset (fun l : Fin 1 ↦ Finset.range (N l + 1)),
          ((∑ l : Fin 1, (A l : ℝ) * (Midx l : ℝ)) + x : ℂ) ^ s *
            Complex.exp ((2 * Real.pi * Complex.I / (2 : ℕ)) *
              ∑ l : Fin 1, (A l : ℂ) * (Midx l : ℂ)) := by
      dsimp only [sumN, N]
      refine Finset.sum_congr ?_ fun Midx _ ↦ by norm_num
      ext Midx; simp [Fintype.mem_piFinset, Fin.forall_fin_one]
    have hpre_true : ((-(2 : ℕ) : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1))⁻¹ =
        -((5 / 2 : ℂ) + 1)⁻¹ * (2 : ℂ)⁻¹ := by
      dsimp [s]; simp [mul_comm]
    have hexp_n : Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1)) = (-1 : ℂ) ^ (n + 1) := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
        mul_comm (Real.pi * Complex.I), Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hsign_n : (-1 : ℂ) ^ (1 : ℕ) *
        Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1)) = (-1 : ℂ) ^ n := by
      rw [hexp_n, pow_one, pow_succ]; ring
    let approxN : ℂ :=
      (((-(2 : ℕ) : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1))⁻¹ *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 1) ↦ S.Nonempty),
          (-1 : ℂ) ^ S.card *
            Complex.exp ((2 * Real.pi * Complex.I / (2 : ℕ)) *
              ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) *
            twistedBernoulliStarSum (s + 1) (3 + 1 - 1) 2
              (((x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) -
                (2 : ℕ) * ∑ p : Fin 1, (A p : ℝ) : ℝ) : ℂ)) (fun p ↦ (A p : ℤ)) +
        (2 : ℂ)⁻¹ ^ 1 * genEulerZetaCont (-s) x (2 * Real.pi * Complex.I / (2 : ℕ))
          (fun p ↦ (A p : ℝ)))
    have happrox_val : approxN - litRHS n =
        (-1 : ℂ) ^ n *
          ((1 / 2 : ℂ) * (((n : ℝ) : ℂ) ^ (5 / 2 : ℂ) +
              (15 / 4 : ℂ) * ((n : ℝ) : ℂ) ^ (3 / 2 : ℂ) +
              (15 / 4 : ℂ) * ((n : ℝ) : ℂ) ^ (1 / 2 : ℂ)) +
            (7 / 2 : ℂ) * ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (5 / 2 : ℂ) +
              (15 / 4 : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (3 / 2 : ℂ) +
              (15 / 4 : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ))) := by
      dsimp only [approxN, litRHS]
      rw [hfilt, Finset.sum_singleton, Finset.card_singleton, hc, hy₀,
        hAR, hAZ, show (3 + 1 - 1 : ℕ) = 3 by decide]
      simp only [Finset.sum_singleton, Matrix.cons_val_zero, A, N, x, Nat.cast_one, one_mul]
      have harg : (((1 + ((n : ℝ) + 1) - 2 : ℝ) : ℂ)) = ((n : ℝ) : ℂ) := by
        congr 1; ring
      have hlit_fac : (1 / ((2 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (s + 2))) = 1 := by simp
      have htb_n := twistedBernoulliStarSum_three_eval_five_halves ((n : ℝ) : ℂ)
      have htb_np1 := congrArg (· * (-((5 / 2 : ℂ) + 1)))
        (twistedBernoulliStarSum_three_eval_five_halves (((n : ℝ) + 1 : ℝ) : ℂ))
      have hs0 : ((5 / 2 : ℂ) + 1) ≠ 0 := by norm_num
      have htb_np1' : twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 3 2 (((n : ℝ) + 1 : ℝ) : ℂ)
          ![1] = (-((5 / 2 : ℂ) + 1)) * ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (5 / 2 : ℂ) +
            (15 / 4 : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (3 / 2 : ℂ) +
            (15 / 4 : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
        calc twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 3 2 (((n : ℝ) + 1 : ℝ) : ℂ) ![1]
            = (-((5 / 2 : ℂ) + 1)⁻¹ * twistedBernoulliStarSum ((5 / 2 : ℂ) + 1) 3 2
                (((n : ℝ) + 1 : ℝ) : ℂ) ![1]) * (-((5 / 2 : ℂ) + 1)) := by
              field_simp [hs0]
          _ = _ := by rw [htb_np1]; ring
      rw [harg, hlit_fac, hpre_true, one_mul, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℂ)) by
        push_cast; ring]
      have hexp' : Complex.exp (Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) = (-1 : ℂ) ^ (n + 1) := by
        rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hsgn : (-1 : ℂ) ^ 1 * (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ n := by
        rw [pow_one, pow_succ]; ring
      rw [hexp', hsgn]
      dsimp only [s]
      rw [htb_np1']
      linear_combination (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ * htb_n
    have hlow_approx : 4 * (n : ℝ) ^ (5 / 2 : ℝ) ≤ ‖approxN - litRHS n‖ := by
      rw [happrox_val, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hnp1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hreal : (1 / 2 : ℂ) * (((n : ℝ) : ℂ) ^ (5 / 2 : ℂ) +
              (15 / 4 : ℂ) * ((n : ℝ) : ℂ) ^ (3 / 2 : ℂ) +
              (15 / 4 : ℂ) * ((n : ℝ) : ℂ) ^ (1 / 2 : ℂ)) +
            (7 / 2 : ℂ) * ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (5 / 2 : ℂ) +
              (15 / 4 : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (3 / 2 : ℂ) +
              (15 / 4 : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
          ((((1 / 2 : ℝ) * ((n : ℝ) ^ (5 / 2 : ℝ) + (15 / 4) * (n : ℝ) ^ (3 / 2 : ℝ) +
              (15 / 4) * (n : ℝ) ^ (1 / 2 : ℝ)) +
            (7 / 2 : ℝ) * (((n : ℝ) + 1) ^ (5 / 2 : ℝ) + (15 / 4) * ((n : ℝ) + 1) ^ (3 / 2 : ℝ) +
              (15 / 4) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) : ℝ) : ℂ)) := by
        push_cast
        rw [Complex.ofReal_cpow hn0.le, Complex.ofReal_cpow hn0.le,
          Complex.ofReal_cpow hn0.le, Complex.ofReal_cpow hnp1.le,
          Complex.ofReal_cpow hnp1.le, Complex.ofReal_cpow hnp1.le]
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : (n : ℝ) ^ (5 / 2 : ℝ) ≤ ((n : ℝ) + 1) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow hn0.le (by linarith) (by norm_num)
      nlinarith [Real.rpow_nonneg hn0.le (3 / 2 : ℝ), Real.rpow_nonneg hn0.le (1 / 2 : ℝ),
        Real.rpow_nonneg hnp1.le (3 / 2 : ℝ), Real.rpow_nonneg hnp1.le (1 / 2 : ℝ)]
    have h3' : ‖sumN n - approxN‖ ≤ C3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hsumN_eq]; dsimp only [approxN]
      simpa [hNmin, N, hs_re, show (5 / 2 : ℝ) - 3 = -(1 / 2 : ℝ) by norm_num] using h3
    have herr_le : C3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
      have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have h2 : (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]; congr 1; norm_num
      calc C3 * (n : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := mul_le_mul hnC h1 (by positivity) hn0.le
        _ = (n : ℝ) ^ (5 / 2 : ℝ) := h2
        _ ≤ 2 * (n : ℝ) ^ (5 / 2 : ℝ) := by linarith [Real.rpow_nonneg hn0.le (5 / 2 : ℝ)]
    have htri := norm_sub_norm_le (approxN - litRHS n) (approxN - sumN n)
    have hrew : (approxN - litRHS n) - (approxN - sumN n) = sumN n - litRHS n := by ring
    rw [hrew, norm_sub_rev approxN (sumN n)] at htri
    linarith
  refine ⟨by rw [hs_re]; norm_num, fun p ↦ by fin_cases p; decide,
    fun p ↦ by fin_cases p; decide, by norm_num, hmain_part, ?_⟩
  refine not_isBigO_nat_rpow_of_lt (by rw [hs_re]; norm_num : s.re - 3 + 2 < 5 / 2) ?_
  obtain ⟨N₀, hN₀⟩ := hmain_part
  exact ⟨max N₀ 1, fun n hn ↦ by
    have hn0 : 0 ≤ (n : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith [hN₀ n ((le_max_left N₀ 1).trans hn)]⟩

/-- Erratum counterexample for the Theorem 3 truncation and $N_{\min}$ remainder: for
`r = 2`, `k = 2`, `A = ![1, 1]`, `s = 1 / 2` (`q = 1`), `x = 1`, along `N n = ![2 * n, 2]`
(`N_min = 2` constant for `n ≥ 1`), `twistedBernoulliStarSum (s + 2) 1 2 z ![1, 1]` vanishes
identically, while `‖sum(N n) - 4⁻¹ ζ_E(-s, 1, π i; ![1, 1])‖ ≥ (1 / 4) * (2 * n) ^ (1 / 2)`
for all large `n`, contradicting `O(N_min ^ (Re(s) - 1 + 2)) = O(1)`. -/
theorem erratum_theorem3_truncation_and_Nmin :
    let s : ℂ := 1 / 2
    let A : Fin 2 → ℕ := ![1, 1]
    let x : ℝ := 1
    let N : ℕ → Fin 2 → ℕ := fun n ↦ ![2 * n, 2]
    let Nmin : (Fin 2 → ℕ) → ℕ :=
      fun Midx ↦ Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ Midx
    let sumN : ℕ → ℂ := fun n ↦
      ∑ Midx ∈ Fintype.piFinset (fun l : Fin 2 ↦ Finset.range (N n l + 1)),
        ((∑ l : Fin 2, (A l : ℝ) * (Midx l : ℝ)) + x : ℂ) ^ s *
          Complex.exp ((2 * Real.pi * Complex.I / 2) * ∑ l : Fin 2, (A l : ℂ) * (Midx l : ℂ))
    (-1 < s.re) ∧ (∀ p : Fin 2, 0 < A p) ∧ (∀ p : Fin 2, ¬ 2 ∣ A p) ∧ 0 < x ∧
      (∀ n : ℕ, 1 ≤ n → Nmin (N n) = 2) ∧
      (∀ z : ℂ, twistedBernoulliStarSum (s + 2) 1 2 z ![1, 1] = 0) ∧
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (1 / 4 : ℝ) * (2 * (n : ℝ)) ^ (1 / 2 : ℝ) ≤
          ‖sumN n - (2 : ℂ)⁻¹ ^ 2 * genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1, 1]‖) ∧
      ¬ Asymptotics.IsBigO Filter.atTop
          (fun n : ℕ ↦
            sumN n - (2 : ℂ)⁻¹ ^ 2 * genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1, 1])
          (fun n : ℕ ↦ (Nmin (N n) : ℝ) ^ (s.re - 1 + 2)) := by
  intro s A x N Nmin sumN
  have hs_re : s.re = 1 / 2 := by dsimp [s]; norm_num
  have hNmin_eq : ∀ n : ℕ, 1 ≤ n → Nmin (N n) = 2 := fun n hn ↦ by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun l _ ↦ by
      fin_cases l <;> dsimp [N] <;> omega)
    exact (Finset.inf'_le (N n) (Finset.mem_univ (1 : Fin 2))).trans (by dsimp [N]; omega)
  have hzero : ∀ z : ℂ, twistedBernoulliStarSum (s + 2) 1 2 z ![1, 1] = 0 := fun z ↦ by
    rw [twistedBernoulliStarSum_def, Finset.sum_range_succ, Finset.sum_range_one,
      mvTwistedBernoulliStar_eq_zero_of_lt (r := 2) (j := 0) (by decide),
      mvTwistedBernoulliStar_eq_zero_of_lt (r := 2) (j := 1) (by decide)]
    simp
  obtain ⟨C4, hC4_pos, hC4⟩ := theorem4_bound (r := 2) (k := 2) (M := 1) (by decide) (by decide)
    (s := s) (by rw [hs_re]; norm_num) (by rw [hs_re]; norm_num) (A := A)
    (fun p ↦ by fin_cases p <;> decide) (fun p ↦ by fin_cases p <;> decide)
  have hc : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  have hAR : (fun p : Fin 2 ↦ ((A p : ℕ) : ℝ)) = ![1, 1] := by
    ext p; fin_cases p <;> simp [A]
  have hAZ : (fun p : Fin 2 ↦ ((A p : ℕ) : ℤ)) = ![1, 1] := by
    ext p; fin_cases p <;> simp [A]
  have hy₀ : ((2 : ℕ) : ℝ) * ∑ p : Fin 2, ((A p : ℕ) : ℝ) = 4 := by simp [A]; norm_num
  have hC4' : ∀ y : ℝ, 4 < y →
      ‖genEulerZetaCont (-s) y (Real.pi * Complex.I) ![1, 1] -
        (((y - 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖ ≤ C4 * (y - 4) ^ (-(1 / 2 : ℝ)) := fun y hy ↦ by
    have hb := hC4 y (by rwa [hy₀])
    rw [hc, hy₀, hAR, hAZ, hs_re] at hb
    dsimp [s] at hb ⊢
    simp only [Nat.cast_one] at hb
    rw [twistedBernoulliStarSum_dim2_one_eval_half,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hb
    exact hb
  let C₁ : ℝ := ‖genEulerZetaCont (-s) 4 (Real.pi * Complex.I) ![1, 1]‖
  let K₀ : ℝ := (1 / 4 : ℝ) * (C₁ + 2 * C4)
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀, C₁]; positivity
  have hmain_part : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (1 / 4 : ℝ) * (2 * (n : ℝ)) ^ (1 / 2 : ℝ) ≤
        ‖sumN n - (2 : ℂ)⁻¹ ^ 2 * genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1, 1]‖ := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 2 (32 * K₀ ^ 2 + 1))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := Nat.cast_le (α := ℝ).mp
      ((le_trans (le_max_left _ _) hN₀).trans (Nat.cast_le.mpr hn))
    have hnK : 32 * K₀ ^ 2 + 1 ≤ (n : ℝ) :=
      (le_trans (le_max_right _ _) hN₀).trans (by exact_mod_cast hn)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hAR_pos : ∀ p : Fin 2, 0 < ((A p : ℕ) : ℝ) := fun p ↦ by fin_cases p <;> norm_num [A]
    have hc_re : (Real.pi * Complex.I).re ≤ 0 := by simp
    have hc_ne : ∀ p : Fin 2, Complex.exp ((((A p : ℕ) : ℝ) : ℂ) * (Real.pi * Complex.I)) ≠ 1 :=
      fun p ↦ by fin_cases p <;> simp [A] <;> norm_num
    have hpie := genEulerZetaCont_pie_identity (N n) (by norm_num : 0 < x) hc_re hAR_pos hc_ne (-s)
    have hsumN_eq : sumN n =
        ∑ Midx ∈ Fintype.piFinset (fun l : Fin 2 ↦ Finset.range (N n l + 1)),
          Complex.exp (Real.pi * Complex.I *
            ∑ l : Fin 2, (((A l : ℕ) : ℝ) : ℂ) * (Midx l : ℂ)) /
            ((∑ l : Fin 2, ((A l : ℕ) : ℝ) * (Midx l : ℝ)) + x : ℂ) ^ (-s) := by
      dsimp only [sumN]
      refine Finset.sum_congr rfl fun Midx _ ↦ ?_
      have hden_pos : 0 < (∑ l : Fin 2, (A l : ℝ) * (Midx l : ℝ)) + x := by
        have : 0 ≤ ∑ l : Fin 2, (A l : ℝ) * (Midx l : ℝ) :=
          Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      have hden_ne : ((∑ l : Fin 2, (A l : ℝ) * (Midx l : ℝ)) + x : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
      rw [Complex.cpow_neg, div_inv_eq_mul, mul_comm,
        show (2 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I by ring]
      simp [A]
    rw [hsumN_eq, hpie]
    let term : Finset (Fin 2) → ℂ := fun S ↦ (-1 : ℂ) ^ S.card *
      Complex.exp (Real.pi * Complex.I * ∑ l ∈ S, (((A l : ℕ) : ℝ) : ℂ) * ((N n l : ℂ) + 1)) *
      genEulerZetaCont (-s) (x + ∑ l ∈ S, ((A l : ℕ) : ℝ) * ((N n l : ℝ) + 1))
        (Real.pi * Complex.I) (fun p ↦ (A p : ℝ))
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Finset (Fin 2))))
      (f := term) (a := ∅) (Finset.mem_univ ∅)
    have hzero_t : term ∅ = genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1, 1] := by
      simp [term, hAR]
    have herase : (Finset.univ : Finset (Finset (Fin 2))).erase ∅ = {({0} : Finset (Fin 2)),
        ({1} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))} := by decide
    change ‖(2 : ℂ)⁻¹ ^ 2 * ∑ S, term S -
        (2 : ℂ)⁻¹ ^ 2 * genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1, 1]‖ ≥ _
    rw [← hsplit, hzero_t, mul_add, add_sub_cancel_left, herase,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have ht0 :
        term {0} = genEulerZetaCont (-s) (2 * (n : ℝ) + 2) (Real.pi * Complex.I) ![1, 1] := by
      simp only [term, Finset.card_singleton, Finset.sum_singleton, N, A, Matrix.cons_val_zero,
        Nat.cast_one, Complex.ofReal_one, one_mul, hAR, x]
      have hexp1 : Complex.exp (Real.pi * Complex.I * (((2 * n : ℕ) : ℂ) + 1)) = -1 := by
        rw [show (((2 * n : ℕ) : ℂ) + 1) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
          mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_add, pow_mul]
        norm_num
      rw [show (1 : ℝ) + (((2 * n : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 2 by push_cast; ring,
        hexp1, pow_one, neg_one_mul, neg_neg, one_mul]
    have ht1 : ‖term {1}‖ = C₁ := by
      simp only [term, Finset.card_singleton, Finset.sum_singleton, N, A, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_one, one_mul, hAR, x]
      have hexp3 : Complex.exp (Real.pi * Complex.I * ((2 : ℂ) + 1)) = -1 := by
        rw [show (2 : ℂ) + 1 = ((3 : ℕ) : ℂ) by norm_num, mul_comm, Complex.exp_nat_mul,
          Complex.exp_pi_mul_I]
        norm_num
      rw [show (1 : ℝ) + ((2 : ℝ) + 1) = 4 by norm_num, hexp3, pow_one, neg_one_mul, neg_neg,
        one_mul]
    have ht01 : term {0, 1} =
        genEulerZetaCont (-s) (2 * (n : ℝ) + 5) (Real.pi * Complex.I) ![1, 1] := by
      simp only [term, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),
        Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), N, A, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one, Nat.cast_ofNat,
        Complex.ofReal_one, one_mul, hAR, x]
      have hexp4 : Complex.exp (Real.pi * Complex.I * ((((2 * n : ℕ) : ℂ) + 1) + (2 + 1))) = 1 := by
        rw [show ((((2 * n : ℕ) : ℂ) + 1) + (2 + 1)) = ((2 * n + 4 : ℕ) : ℂ) by push_cast; ring,
          mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_add, pow_mul]
        norm_num
      rw [show (1 : ℝ) + ((((2 * n : ℕ) : ℝ) + 1) + (2 + 1)) = 2 * (n : ℝ) + 5 by push_cast; ring,
        hexp4, mul_one]
      norm_num
    let main : ℂ := (((2 * (n : ℝ) - 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) +
      (((2 * (n : ℝ) + 1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
    have h2n2 : (2 : ℝ) ≤ 2 * (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have h2n1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
    have hZ0 := hC4' (2 * (n : ℝ) + 2) (by linarith)
    have hZ01 := hC4' (2 * (n : ℝ) + 5) (by linarith)
    rw [show 2 * (n : ℝ) + 2 - 4 = 2 * (n : ℝ) - 2 by ring] at hZ0
    rw [show 2 * (n : ℝ) + 5 - 4 = 2 * (n : ℝ) + 1 by ring] at hZ01
    have hZ0_le : C4 * (2 * (n : ℝ) - 2) ^ (-(1 / 2 : ℝ)) ≤ C4 := by
      have h1 : (2 * (n : ℝ) - 2) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)
      rw [Real.one_rpow] at h1; exact mul_le_of_le_one_right hC4_pos.le h1
    have hZ01_le : C4 * (2 * (n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ C4 := by
      have h1 : (2 * (n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one h2n1 (by norm_num)
      rw [Real.one_rpow] at h1; exact mul_le_of_le_one_right hC4_pos.le h1
    have herr_sum :
        ‖(2 : ℂ)⁻¹ ^ 2 * (term {0} + (term {1} + term {0, 1})) - (2 : ℂ)⁻¹ ^ 2 * main‖ ≤ K₀ := by
      rw [← mul_sub, norm_mul, show ‖(2 : ℂ)⁻¹ ^ 2‖ = (1 / 4 : ℝ) by norm_num, ht0, ht01]
      have hsplit_err : genEulerZetaCont (-s) (2 * (n : ℝ) + 2) (Real.pi * Complex.I) ![1, 1] +
            (term {1} + genEulerZetaCont (-s) (2 * (n : ℝ) + 5) (Real.pi * Complex.I) ![1, 1]) -
            main =
          (genEulerZetaCont (-s) (2 * (n : ℝ) + 2) (Real.pi * Complex.I) ![1, 1] -
              (((2 * (n : ℝ) - 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) + term {1} +
            (genEulerZetaCont (-s) (2 * (n : ℝ) + 5) (Real.pi * Complex.I) ![1, 1] -
              (((2 * (n : ℝ) + 1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) := by
        dsimp only [main]; ring
      rw [hsplit_err]
      calc (1 / 4 : ℝ) * ‖_ + _ + _‖
          ≤ (1 / 4 : ℝ) * (‖_ + _‖ + ‖_‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (1 / 4 : ℝ) * (‖_‖ + ‖term {1}‖ + ‖_‖) := by gcongr; exact norm_add_le _ _
        _ ≤ K₀ := by rw [ht1]; dsimp only [K₀]; linarith [hZ0.trans hZ0_le, hZ01.trans hZ01_le]
    have hmain_low : (3 / 8 : ℝ) * (2 * (n : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖(2 : ℂ)⁻¹ ^ 2 * main‖ := by
      have hreal : main =
          ((((2 * (n : ℝ) - 2) ^ (1 / 2 : ℝ) + (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
        dsimp only [main]
        push_cast
        rw [Complex.ofReal_cpow (by linarith), Complex.ofReal_cpow (by linarith)]
        push_cast; rfl
      rw [norm_mul, show ‖(2 : ℂ)⁻¹ ^ 2‖ = (1 / 4 : ℝ) by norm_num, hreal, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hle_a : (1 / 2 : ℝ) * (2 * (n : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (n : ℝ) - 2) ^ (1 / 2 : ℝ) := by
        have h1 : (n : ℝ) ≤ 2 * (n : ℝ) - 2 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          linarith
        have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
          refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
          norm_num
        calc (1 / 2 : ℝ) * (2 * (n : ℝ)) ^ (1 / 2 : ℝ)
            ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (2 * (n : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
          _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
          _ ≤ (2 * (n : ℝ) - 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hn_pos.le h1 (by norm_num)
      have hle_b : (2 * (n : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      linarith
    have hK₀_le : K₀ ≤ (1 / 8 : ℝ) * (2 * (n : ℝ)) ^ (1 / 2 : ℝ) := by
      have hsq : (8 * K₀) ^ 2 ≤ 2 * (n : ℝ) := by linarith
      have h8K : 8 * K₀ ≤ (2 * (n : ℝ)) ^ (1 / 2 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
        rw [← Real.rpow_natCast ((2 * (n : ℝ)) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        exact hsq
      linarith
    have htri := norm_sub_norm_le ((2 : ℂ)⁻¹ ^ 2 * main)
      ((2 : ℂ)⁻¹ ^ 2 * main - (2 : ℂ)⁻¹ ^ 2 * (term {0} + (term {1} + term {0, 1})))
    rw [sub_sub_cancel, norm_sub_rev ((2 : ℂ)⁻¹ ^ 2 * main)] at htri
    linarith
  refine ⟨by rw [hs_re]; norm_num, fun p ↦ by fin_cases p <;> decide,
    fun p ↦ by fin_cases p <;> decide, by norm_num, hNmin_eq, hzero, hmain_part, ?_⟩
  intro hbig
  obtain ⟨N₀, hN₀⟩ := hmain_part
  have hbig' : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (4 : ℂ) *
        (sumN n - (2 : ℂ)⁻¹ ^ 2 * genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1, 1]))
      (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
    refine (hbig.const_mul_left (4 : ℂ)).trans (Asymptotics.IsBigO.of_bound (2 ^ (3 / 2 : ℝ)) ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hNmin_eq n hn, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), Real.rpow_zero, mul_one, hs_re]
    norm_num
  refine not_isBigO_nat_rpow_of_lt (by norm_num : (0 : ℝ) < 1 / 2) ?_ hbig'
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
  have h2 := hN₀ n ((le_max_left N₀ 1).trans hn)
  rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  linarith

end NonVacuityAndErrata

end Papers.arxiv_2312_00974
