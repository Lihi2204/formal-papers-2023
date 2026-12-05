module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "A note on a generalized
   double series", arXiv:2309.03342 (v1), https://arxiv.org/abs/2309.03342. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03342.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Quotient Gamma Products, Table 1, Gosper Relation, and Tangent Ratios

Formalizes Example 5.9 and Section 6 Table 1 and
Examples 6.1–6.3 of `arXiv:2309.03342v1` under standard
Lean axioms: `gamma_double_prod_repaired`, `real_gamma_double_prod_even`,
`real_gamma_double_prod_odd`, `table1_row1`, `table1_row2`, `table1_row3`, `table1_row4`,
`table1_row5`, `table1_row6_repaired`, `table1_row7`, `table1_row8`, `table1_row9`, `table1_row10`,
`gosper_trig_eq`, `hasProd_gosper_ten`, `tprod_gosper_ten`,
`gosper_relation`, `lerchZeta_tan_quotient_double_prod`,
`lerchZeta_tan_quotient_double_prod_ofReal`, and `lerchZeta_tan_quotient_prod`.
-/

public section

namespace Papers.arxiv_2309_03342

open Complex Filter Set
open scoped Nat Topology

/-! ### Shared Helpers -/

private lemma log_div_of_same_im_sign {a b : ℂ}
    (h : (a.im < 0 ∧ b.im < 0) ∨ (0 < a.im ∧ 0 < b.im)) : log (a / b) = log a - log b := by
  have ha0 : a ≠ 0 := fun e ↦ by rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [e] at h'
  have hb0 : b ≠ 0 := fun e ↦ by rcases h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [e] at h'
  refine Complex.ext (by rw [sub_re, log_re, log_re, log_re, norm_div,
    Real.log_div (norm_pos_iff.mpr ha0).ne' (norm_pos_iff.mpr hb0).ne']) ?_
  rw [sub_im, log_im, log_im, log_im]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩; exacts [arg_div_of_im_neg ha hb, arg_div_of_im_pos ha hb]

private lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two

/-! ### 1. Double Finite Product of Quotient Gamma Functions (Example 5.9) -/

private lemma two_mul_add_one_ne_zero (z : ℕ) : (2 * (z : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (Nat.succ_pos (2 * z)).ne'

private lemma sum_neg_one_pow_Icc (z : ℕ) :
    (∑ j ∈ Finset.Icc 1 z, (-1 : ℤ) ^ (j + z)) = if Even z then 0 else 1 := by
  induction z with
  | zero => simp
  | succ z ih =>
    simp_rw [show ∀ j, (-1 : ℤ) ^ (j + (z + 1)) = -((-1 : ℤ) ^ (j + z)) from
      fun j ↦ by rw [← add_assoc, pow_succ]; ring, Finset.sum_neg_distrib,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ z + 1), ih, show z + 1 + z = 2 * z + 1 by omega,
      Odd.neg_one_pow (⟨z, rfl⟩ : Odd (2 * z + 1))]
    by_cases hz : Even z <;> simp [hz, Nat.even_add_one]

private lemma phase_cpow_prod_eq_one {w : ℂ} (hw : w ≠ 0) (z : ℕ) :
    w ^ (((-1 : ℂ) ^ z - 1) / 2) * (∏ j ∈ Finset.Icc 1 z, w ^ ((-1 : ℂ) ^ (j + z))) = 1 := by
  simp_rw [show ∀ j : ℕ, (-1 : ℂ) ^ (j + z) = (((-1 : ℤ) ^ (j + z) : ℤ) : ℂ) from
    fun _ ↦ by push_cast; rfl, ← TauCeti.cpow_sum hw, ← cpow_add _ _ hw, ← Int.cast_sum,
    sum_neg_one_pow_Icc]
  rcases Nat.even_or_odd z with hz | hz
  · simp [hz, hz.neg_one_pow]
  · simp [hz.neg_one_pow, Nat.not_even_iff_odd.mpr hz]; norm_num

private lemma gamma_quarter_div_three_quarters :
    Gamma (1 / 4) / Gamma (3 / 4) = 3 * Gamma (-3 / 4) / Gamma (-1 / 4) := by
  have hg : Gamma (-1 / 4) ≠ 0 := Gamma_ne_zero fun m hm ↦ by
    have hr := congrArg re hm; rcases m with _ | m <;> norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (1 / 4 : ℂ) = -3 / 4 + 1 by ring, show (3 / 4 : ℂ) = -1 / 4 + 1 by ring,
    Gamma_add_one _ (by norm_num), Gamma_add_one _ (by norm_num)]; field_simp [hg]

private lemma complex_gamma_prod_single (z : ℕ) :
    (∏ j ∈ Finset.Icc 1 z,
        ((Complex.Gamma ((-2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4)) *
            Complex.Gamma ((j : ℂ) / (4 * z + 2) + 3 / 4)) /
          (Complex.Gamma ((-2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)) *
            Complex.Gamma ((j : ℂ) / (4 * z + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + z))) =
      ((2 * (z : ℝ) + 1 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
        (3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^ ((-1 : ℤ) ^ z - 1) := by
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  have hq_ne := two_mul_add_one_ne_zero z
  have ha0 : ∀ l : ℕ, (2 * (z : ℂ) + 1) * 0 + (2 * (l : ℂ) + 1) ≠ 0 :=
    fun l ↦ by exact_mod_cast (Nat.succ_pos (2 * l)).ne'
  obtain ⟨ha₁, ha₂, ha₃, _⟩ := lerchZeta_third_arg_ne_zero ha0
  let Φ := lerchZetaDeriv (-1) 0; let Γ₀ := 3 * Gamma (-3 / 4) / Gamma (-1 / 4)
  have h0 := deriv_lerchZeta_double_sum 0 0 0 0 z (by simpa using neg_one_not_mem_ofReal_Ici_one)
    (fun _ _ ↦ by simpa using neg_one_not_mem_ofReal_Ici_one) ha0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, cpow_zero, mul_zero,
    zero_mul, zero_div, exp_zero, mul_one, one_mul, log_one, zero_sub, neg_zero] at h0
  rw [lerchZeta_zero_snd neg_one_not_mem_ofReal_Ici_one (by simpa using ha₁ 0),
    show (1 - (-1 : ℂ))⁻¹ = (1 / 2 : ℂ) by norm_num, one_div (2 * (z : ℂ) + 1),
    log_inv _ (by rw [show (2 * (z : ℂ) + 1) = ((2 * (z : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      arg_ofReal_of_nonneg hq_pos.le]; exact Real.pi_pos.ne)] at h0
  let T (j : ℕ) : ℂ := Φ ((1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) + Φ ((j : ℂ) / (2 * z + 1) + 1 / 2)
  have hsum : ((1 - (-1 : ℤ) ^ z : ℤ) : ℂ) * Φ (1 / 2) +
      ∑ j ∈ Finset.Icc 1 z, -(((-1 : ℤ) ^ (j + z) : ℤ) : ℂ) * T j =
      -(1 / 2 : ℂ) * log (2 * (z : ℂ) + 1) := by
    change ((-1 : ℂ) ^ (z + 1) + 1) * -Φ (1 / 2) +
      ∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ (j + z + 1) * -(T j) = _ at h0
    rw [show ((-1 : ℂ) ^ (z + 1) + 1) * -Φ (1 / 2) = -(((1 - (-1 : ℤ) ^ z : ℤ) : ℂ) * Φ (1 / 2))
        by rw [pow_succ]; push_cast; ring,
      show (∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ (j + z + 1) * -(T j)) =
        -(∑ j ∈ Finset.Icc 1 z, -(((-1 : ℤ) ^ (j + z) : ℤ) : ℂ) * T j) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; push_cast; ring] at h0
    linear_combination -h0
  have hexp := congrArg exp hsum; rw [exp_add, exp_sum] at hexp
  let G (j : ℕ) : ℂ := (Gamma ((-2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4)) *
    Gamma ((j : ℂ) / (4 * z + 2) + 3 / 4)) / (Gamma ((-2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)) *
    Gamma ((j : ℂ) / (4 * z + 2) + 1 / 4))
  have hT_exp (j : ℕ) (hj : j ∈ Finset.Icc 1 z) : exp (-(T j)) = 2 * G j := by
    have hjz : (j : ℝ) ≤ z := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hg_pos {r : ℝ} (hr : 0 < r) : Gamma (r : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa)
    have hg1 := hg_pos (div_pos (by linarith : (0 : ℝ) < -2 * j + 2 * z + 1)
      (by positivity : (0 : ℝ) < 8 * z + 4))
    have hg2 := hg_pos (by positivity : (0 : ℝ) < j / (4 * z + 2) + 1 / 4)
    push_cast at hg1 hg2
    have h8 : 8 * (z : ℂ) + 4 = 4 * (2 * z + 1) := by ring
    have h4 : 4 * (z : ℂ) + 2 = 2 * (2 * z + 1) := by ring
    dsimp only [T, G, Φ]
    have ha₂' : ∀ l : ℕ, (1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 + l ≠ 0 := by
      simpa using ha₂ 0 j hj
    have ha₃' : ∀ l : ℕ, (j : ℂ) / (2 * z + 1) + 1 / 2 + l ≠ 0 := by
      simpa using ha₃ 0 j hj
    rw [exp_neg, exp_add, exp_lerchZetaDeriv_neg_one_zero ha₂',
      exp_lerchZetaDeriv_neg_one_zero ha₃',
      show ((1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) / 2 = (-2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)
        by rw [h8]; field_simp [hq_ne]; ring,
      show (((1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) + 1) / 2 = (-2 * (j : ℂ) + 6 * z + 3) /
        (8 * z + 4) by rw [h8]; field_simp [hq_ne]; ring,
      show ((j : ℂ) / (2 * z + 1) + 1 / 2) / 2 = (j : ℂ) / (4 * z + 2) + 1 / 4 by
        rw [h4]; field_simp [hq_ne]; ring,
      show (((j : ℂ) / (2 * z + 1) + 1 / 2) + 1) / 2 = (j : ℂ) / (4 * z + 2) + 3 / 4 by
        rw [h4]; field_simp [hq_ne]; ring]
    field_simp [sqrt2_ne, hg1, hg2]; rw [sqrt2_sq]
  have hsqrt_pow : ((Real.sqrt 2 : ℂ)⁻¹) ^ (1 - (-1 : ℤ) ^ z) *
      (2 : ℂ) ^ (if Even z then (0 : ℤ) else 1) = 1 := by
    rcases Nat.even_or_odd z with hz | hz
    · simp [hz, hz.neg_one_pow]
    · simp only [Nat.not_even_iff_odd.mpr hz, ↓reduceIte, hz.neg_one_pow,
        show (1 - -1 : ℤ) = (2 : ℕ) by rfl, zpow_one, zpow_natCast, inv_pow, sqrt2_sq]
      norm_num
  rw [show exp (((1 - (-1 : ℤ) ^ z : ℤ) : ℂ) * Φ (1 / 2)) = ((Real.sqrt 2 : ℂ)⁻¹) ^
      (1 - (-1 : ℤ) ^ z) * Γ₀ ^ (1 - (-1 : ℤ) ^ z) by rw [exp_int_mul,
      exp_lerchZetaDeriv_neg_one_zero (by simpa using ha₁ 0), show (1 / 2 : ℂ) / 2 = 1 / 4 by ring,
      show ((1 / 2 : ℂ) + 1) / 2 = 3 / 4 by ring, show Gamma (1 / 4) / ((Real.sqrt 2 : ℂ) *
        Gamma (3 / 4)) = (Real.sqrt 2 : ℂ)⁻¹ * (Gamma (1 / 4) / Gamma (3 / 4)) by ring,
      gamma_quarter_div_three_quarters, mul_zpow],
    show (∏ j ∈ Finset.Icc 1 z, exp (-(((-1 : ℤ) ^ (j + z) : ℤ) : ℂ) * T j)) = ((2 : ℂ) ^
      (∑ j ∈ Finset.Icc 1 z, (-1 : ℤ) ^ (j + z))) * ∏ j ∈ Finset.Icc 1 z, G j ^ ((-1 : ℤ) ^
      (j + z)) by rw [show ((2 : ℂ) ^ (∑ j ∈ Finset.Icc 1 z, (-1 : ℤ) ^ (j + z))) = ∏ j ∈
        Finset.Icc 1 z, (2 : ℂ) ^ ((-1 : ℤ) ^ (j + z)) from by simp_rw [← cpow_intCast]; rw
        [← TauCeti.cpow_sum two_ne_zero, ← Int.cast_sum], ← Finset.prod_mul_distrib]; exact
      Finset.prod_congr rfl fun j hj ↦ by rw [show -(((-1 : ℤ) ^ (j + z) : ℤ) : ℂ) * T j =
        (((-1 : ℤ) ^ (j + z) : ℤ) : ℂ) * -(T j) by ring, exp_int_mul, hT_exp j hj, mul_zpow],
    show exp (-(1 / 2 : ℂ) * log (2 * (z : ℂ) + 1)) = ((2 * (z : ℝ) + 1 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) by
      rw [show (2 * (z : ℂ) + 1) = ((2 * (z : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq_pos.ne')]; congr 1; ring,
    sum_neg_one_pow_Icc, mul_mul_mul_comm, hsqrt_pow, one_mul] at hexp
  have hrat_ne : Γ₀ ≠ 0 := by
    dsimp [Γ₀]; rw [← gamma_quarter_div_three_quarters]
    exact div_ne_zero (Gamma_ne_zero_of_re_pos (by norm_num))
      (Gamma_ne_zero_of_re_pos (by norm_num))
  have hcancel := congrArg (fun u ↦ Γ₀ ^ ((-1 : ℤ) ^ z - 1) * u) hexp
  rw [← mul_assoc, ← zpow_add₀ hrat_ne, show (-1 : ℤ) ^ z - 1 + (1 - (-1 : ℤ) ^ z) = 0 by ring,
    zpow_zero, one_mul] at hcancel; exact hcancel.trans (mul_comm _ _)

/-- Repaired double finite product of quotient complex Gamma functions, placing the outer phase
power `(I * (2 * z + 1) ^ p) ^ (((-1) ^ z - 1) / 2)` outside the inner `j`-product and including
the `(n + 1)` multiplicity in the right-hand exponent. -/
theorem gamma_double_prod_repaired (n z : ℕ) :
    (∏ p ∈ Finset.range (n + 1),
        (I * ((2 * (z : ℂ) + 1) ^ p)) ^ (((-1 : ℂ) ^ z - 1) / 2) *
          ∏ j ∈ Finset.Icc 1 z,
            (I * ((2 * (z : ℂ) + 1) ^ p)) ^ ((-1 : ℂ) ^ (j + z)) *
              ((Complex.Gamma ((-2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4)) *
                  Complex.Gamma ((j : ℂ) / (4 * z + 2) + 3 / 4)) /
                (Complex.Gamma ((-2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)) *
                  Complex.Gamma ((j : ℂ) / (4 * z + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + z))) =
      ((2 * (z : ℝ) + 1 : ℝ) : ℂ) ^ ((-(n : ℝ) - 1) / 2 : ℂ) *
        (3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^
          ((n + 1 : ℤ) * ((-1 : ℤ) ^ z - 1)) := by
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  rw [Finset.prod_congr rfl (fun p _ ↦ by rw [Finset.prod_mul_distrib, ← mul_assoc,
    phase_cpow_prod_eq_one (mul_ne_zero I_ne_zero (pow_ne_zero p (two_mul_add_one_ne_zero z))) z,
    one_mul, complex_gamma_prod_single]), Finset.prod_const, Finset.card_range, mul_pow]
  refine congrArg₂ (· * ·) ?_ (by rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq_pos.ne'), ← exp_nat_mul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq_pos.ne')]; congr 1; push_cast; ring

private lemma real_gamma_prod_single (z : ℕ) :
    (∏ j ∈ Finset.Icc 1 z,
        ((Real.Gamma ((-2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)) *
            Real.Gamma ((j : ℝ) / (4 * z + 2) + 3 / 4)) /
          (Real.Gamma ((-2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) *
            Real.Gamma ((j : ℝ) / (4 * z + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + z))) =
      (2 * (z : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        (3 * Real.Gamma (-3 / 4) / Real.Gamma (-1 / 4)) ^ ((-1 : ℤ) ^ z - 1) := by
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  apply ofReal_inj.mp; have h := complex_gamma_prod_single z
  simp only [ofReal_prod, ofReal_zpow, ofReal_div, ofReal_mul, ofReal_cpow hq_pos.le,
    ← Gamma_ofReal]; push_cast at h ⊢; simpa [neg_div] using h

/-- Real-valued double finite product of quotient Gamma functions for even `z`, where the phase
and quarter-integer Gamma powers cancel identically. -/
theorem real_gamma_double_prod_even (n : ℕ) {z : ℕ} (hz : Even z) :
    (∏ _p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        ((Real.Gamma ((-2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)) *
            Real.Gamma ((j : ℝ) / (4 * z + 2) + 3 / 4)) /
          (Real.Gamma ((-2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) *
            Real.Gamma ((j : ℝ) / (4 * z + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + z))) =
      (2 * (z : ℝ) + 1) ^ ((-(n : ℝ) - 1) / 2) := by
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  rw [Finset.prod_const, Finset.card_range, real_gamma_prod_single, hz.neg_one_pow, sub_self,
    zpow_zero, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring

/-- Real-valued double finite product of quotient Gamma functions for odd `z`, where the phase
powers cancel for every `p` and the quarter-integer Gamma ratio appears with exponent
`-2 * (n + 1)`. -/
theorem real_gamma_double_prod_odd (n : ℕ) {z : ℕ} (hz : Odd z) :
    (∏ _p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        ((Real.Gamma ((-2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)) *
            Real.Gamma ((j : ℝ) / (4 * z + 2) + 3 / 4)) /
          (Real.Gamma ((-2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) *
            Real.Gamma ((j : ℝ) / (4 * z + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + z))) =
      (2 * (z : ℝ) + 1) ^ ((-(n : ℝ) - 1) / 2) *
        (3 * Real.Gamma (-3 / 4) / Real.Gamma (-1 / 4)) ^ (-2 * (n + 1 : ℤ)) := by
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  rw [Finset.prod_const, Finset.card_range, real_gamma_prod_single, hz.neg_one_pow,
    show (-1 - 1 : ℤ) = -2 by ring, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
    ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring

/-! ### 2. Table of Quotient Gamma Functions (Section 6, Table 1) -/

/-- Quotient of four real Gamma values modulo `1/20` equal to `1 / √5` (`n = 0, z = 2`). -/
theorem table1_row1 :
    (Real.Gamma (3 / 20) * Real.Gamma (7 / 20) * Real.Gamma (11 / 20) * Real.Gamma (19 / 20)) /
        (Real.Gamma (1 / 20) * Real.Gamma (9 / 20) * Real.Gamma (13 / 20) *
          Real.Gamma (17 / 20)) =
      1 / Real.sqrt 5 := by
  have h := real_gamma_double_prod_even 0 (z := 2) (by decide)
  rw [zero_add, Finset.range_one, Finset.prod_singleton, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton] at h
  norm_num at h; rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_eq_one_div] at h
  simp only [div_mul_div_comm] at h; rw [← h]; congr 1 <;> ring

private lemma table1_z2_pow (k : ℕ) :
    (Real.Gamma (3 / 20) ^ k * Real.Gamma (7 / 20) ^ k * Real.Gamma (11 / 20) ^ k *
          Real.Gamma (19 / 20) ^ k) /
        (Real.Gamma (1 / 20) ^ k * Real.Gamma (9 / 20) ^ k * Real.Gamma (13 / 20) ^ k *
          Real.Gamma (17 / 20) ^ k) = (1 / Real.sqrt 5) ^ k := by
  simp only [← mul_pow, ← div_pow, table1_row1]

/-- Squared quotient of four real Gamma values modulo `1/20` equal to `1 / 5` (`n = 1, z = 2`). -/
theorem table1_row2 :
    (Real.Gamma (3 / 20) ^ 2 * Real.Gamma (7 / 20) ^ 2 * Real.Gamma (11 / 20) ^ 2 *
          Real.Gamma (19 / 20) ^ 2) /
        (Real.Gamma (1 / 20) ^ 2 * Real.Gamma (9 / 20) ^ 2 * Real.Gamma (13 / 20) ^ 2 *
          Real.Gamma (17 / 20) ^ 2) =
      1 / 5 := by rw [table1_z2_pow 2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma table1_z4_base :
    (Real.Gamma (1 / 12) * Real.Gamma (7 / 36) * Real.Gamma (11 / 36) * Real.Gamma (5 / 12) *
          Real.Gamma (19 / 36) * Real.Gamma (23 / 36) * Real.Gamma (31 / 36) *
          Real.Gamma (35 / 36)) /
        (Real.Gamma (1 / 36) * Real.Gamma (5 / 36) * Real.Gamma (13 / 36) * Real.Gamma (17 / 36) *
          Real.Gamma (7 / 12) * Real.Gamma (25 / 36) * Real.Gamma (29 / 36) *
          Real.Gamma (11 / 12)) = 1 / 3 := by
  have h := real_gamma_double_prod_even 0 (z := 4) (by decide)
  rw [zero_add, Finset.range_one, Finset.prod_singleton, show Finset.Icc 1 4 = {1, 2, 3, 4} by
      decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton] at h
  norm_num at h; simp only [div_mul_div_comm] at h; rw [← h]; congr 1 <;> ring

private lemma table1_z4_pow (k : ℕ) :
    (Real.Gamma (1 / 12) ^ k * Real.Gamma (7 / 36) ^ k * Real.Gamma (11 / 36) ^ k *
          Real.Gamma (5 / 12) ^ k * Real.Gamma (19 / 36) ^ k * Real.Gamma (23 / 36) ^ k *
          Real.Gamma (31 / 36) ^ k * Real.Gamma (35 / 36) ^ k) /
        (Real.Gamma (1 / 36) ^ k * Real.Gamma (5 / 36) ^ k * Real.Gamma (13 / 36) ^ k *
          Real.Gamma (17 / 36) ^ k * Real.Gamma (7 / 12) ^ k * Real.Gamma (25 / 36) ^ k *
          Real.Gamma (29 / 36) ^ k * Real.Gamma (11 / 12) ^ k) = (1 / 3 : ℝ) ^ k := by
  simp only [← mul_pow, ← div_pow, table1_z4_base]

/-- Squared quotient of eight real Gamma values modulo `1/36` equal to `1 / 9` (`n = 1, z = 4`). -/
theorem table1_row3 :
    (Real.Gamma (1 / 12) ^ 2 * Real.Gamma (7 / 36) ^ 2 * Real.Gamma (11 / 36) ^ 2 *
          Real.Gamma (5 / 12) ^ 2 * Real.Gamma (19 / 36) ^ 2 * Real.Gamma (23 / 36) ^ 2 *
          Real.Gamma (31 / 36) ^ 2 * Real.Gamma (35 / 36) ^ 2) /
        (Real.Gamma (1 / 36) ^ 2 * Real.Gamma (5 / 36) ^ 2 * Real.Gamma (13 / 36) ^ 2 *
          Real.Gamma (17 / 36) ^ 2 * Real.Gamma (7 / 12) ^ 2 * Real.Gamma (25 / 36) ^ 2 *
          Real.Gamma (29 / 36) ^ 2 * Real.Gamma (11 / 12) ^ 2) =
      1 / 9 := by rw [table1_z4_pow 2]; norm_num

/-- Cubed quotient of eight real Gamma values modulo `1/36` equal to `1 / 27` (`n = 2, z = 4`). -/
theorem table1_row4 :
    (Real.Gamma (1 / 12) ^ 3 * Real.Gamma (7 / 36) ^ 3 * Real.Gamma (11 / 36) ^ 3 *
          Real.Gamma (5 / 12) ^ 3 * Real.Gamma (19 / 36) ^ 3 * Real.Gamma (23 / 36) ^ 3 *
          Real.Gamma (31 / 36) ^ 3 * Real.Gamma (35 / 36) ^ 3) /
        (Real.Gamma (1 / 36) ^ 3 * Real.Gamma (5 / 36) ^ 3 * Real.Gamma (13 / 36) ^ 3 *
          Real.Gamma (17 / 36) ^ 3 * Real.Gamma (7 / 12) ^ 3 * Real.Gamma (25 / 36) ^ 3 *
          Real.Gamma (29 / 36) ^ 3 * Real.Gamma (11 / 12) ^ 3) =
      1 / 27 := by rw [table1_z4_pow 3]; norm_num

/-- Fourth-power quotient of eight real Gamma values modulo `1/36` equal to `1 / 81`
(`n = 3, z = 4`). -/
theorem table1_row5 :
    (Real.Gamma (1 / 12) ^ 4 * Real.Gamma (7 / 36) ^ 4 * Real.Gamma (11 / 36) ^ 4 *
          Real.Gamma (5 / 12) ^ 4 * Real.Gamma (19 / 36) ^ 4 * Real.Gamma (23 / 36) ^ 4 *
          Real.Gamma (31 / 36) ^ 4 * Real.Gamma (35 / 36) ^ 4) /
        (Real.Gamma (1 / 36) ^ 4 * Real.Gamma (5 / 36) ^ 4 * Real.Gamma (13 / 36) ^ 4 *
          Real.Gamma (17 / 36) ^ 4 * Real.Gamma (7 / 12) ^ 4 * Real.Gamma (25 / 36) ^ 4 *
          Real.Gamma (29 / 36) ^ 4 * Real.Gamma (11 / 12) ^ 4) =
      1 / 81 := by rw [table1_z4_pow 4]; norm_num

/-- Repaired quotient of six real Gamma values modulo `1/28` (`n = 0, z = 3`), omitting the
extraneous leading minus sign since every factor is strictly positive. -/
theorem table1_row6_repaired :
    (Real.Gamma (3 / 28) * Real.Gamma (11 / 28) * Real.Gamma (15 / 28) * Real.Gamma (19 / 28) *
          Real.Gamma (23 / 28) * Real.Gamma (27 / 28)) /
        (Real.Gamma (1 / 28) * Real.Gamma (5 / 28) * Real.Gamma (9 / 28) * Real.Gamma (13 / 28) *
          Real.Gamma (17 / 28) * Real.Gamma (25 / 28)) =
      Real.Gamma (-1 / 4) ^ 2 / (9 * Real.sqrt 7 * Real.Gamma (-3 / 4) ^ 2) := by
  have h := real_gamma_double_prod_odd 0 (z := 3) (by decide)
  rw [zero_add, Finset.range_one, Finset.prod_singleton, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at h
  norm_num at h; simp only [div_mul_div_comm] at h
  have hgn {r : ℝ} (h1 : 0 < r + 1) (hr : r ≠ 0) : Real.Gamma r ≠ 0 := fun e ↦ by
    have h0 := Real.Gamma_add_one hr; rw [e, mul_zero] at h0
    exact (Real.Gamma_pos_of_pos h1).ne' h0
  let G := Real.Gamma
  rw [show (G (3/28)*G (11/28)*G (15/28)*G (19/28)*G (23/28)*G (27/28)) /
      (G (1/28)*G (5/28)*G (9/28)*G (13/28)*G (17/28)*G (25/28)) =
    (G (19/28)*G (23/28)*(G (3/28)*G (11/28)*(G (15/28)*G (27/28)))) /
      (G (5/28)*G (9/28)*(G (17/28)*G (25/28)*(G (1/28)*G (13/28)))) by congr 1 <;> ring, h,
    Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (-(3 / 4) : ℝ) = -3 / 4 by ring,
    show (-(1 / 4) : ℝ) = -1 / 4 by ring]
  field_simp [hgn (by norm_num) (by norm_num : (-1 / 4 : ℝ) ≠ 0), hgn (by norm_num)
    (by norm_num : (-3 / 4 : ℝ) ≠ 0), (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)).ne']; ring

/-- Cubed quotient of four real Gamma values modulo `1/20` equal to `1 / (5 * √5)`
(`n = 2, z = 2`). -/
theorem table1_row7 :
    (Real.Gamma (3 / 20) ^ 3 * Real.Gamma (7 / 20) ^ 3 * Real.Gamma (11 / 20) ^ 3 *
          Real.Gamma (19 / 20) ^ 3) /
        (Real.Gamma (1 / 20) ^ 3 * Real.Gamma (9 / 20) ^ 3 * Real.Gamma (13 / 20) ^ 3 *
          Real.Gamma (17 / 20) ^ 3) =
      1 / (5 * Real.sqrt 5) := by
  rw [table1_z2_pow 3, div_pow, one_pow, show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5
    by ring, Real.sq_sqrt (by norm_num)]

/-- Fourth-power quotient of four real Gamma values modulo `1/20` equal to `1 / 25`
(`n = 3, z = 2`). -/
theorem table1_row8 :
    (Real.Gamma (3 / 20) ^ 4 * Real.Gamma (7 / 20) ^ 4 * Real.Gamma (11 / 20) ^ 4 *
          Real.Gamma (19 / 20) ^ 4) /
        (Real.Gamma (1 / 20) ^ 4 * Real.Gamma (9 / 20) ^ 4 * Real.Gamma (13 / 20) ^ 4 *
          Real.Gamma (17 / 20) ^ 4) =
      1 / 25 := by
  rw [table1_z2_pow 4, div_pow, one_pow, show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by norm_num)]; norm_num

/-- Fifth-power quotient of four real Gamma values modulo `1/20` equal to `1 / (25 * √5)`
(`n = 4, z = 2`). -/
theorem table1_row9 :
    (Real.Gamma (3 / 20) ^ 5 * Real.Gamma (7 / 20) ^ 5 * Real.Gamma (11 / 20) ^ 5 *
          Real.Gamma (19 / 20) ^ 5) /
        (Real.Gamma (1 / 20) ^ 5 * Real.Gamma (9 / 20) ^ 5 * Real.Gamma (13 / 20) ^ 5 *
          Real.Gamma (17 / 20) ^ 5) =
      1 / (25 * Real.sqrt 5) := by
  rw [table1_z2_pow 5, div_pow, one_pow, show Real.sqrt 5 ^ 5 = (Real.sqrt 5 ^ 2) ^ 2 * Real.sqrt 5
    by ring, Real.sq_sqrt (by norm_num)]; norm_num

/-- Sixth-power quotient of eight real Gamma values modulo `1/36` equal to `1 / 729`
(`n = 5, z = 4`). -/
theorem table1_row10 :
    (Real.Gamma (1 / 12) ^ 6 * Real.Gamma (7 / 36) ^ 6 * Real.Gamma (11 / 36) ^ 6 *
          Real.Gamma (5 / 12) ^ 6 * Real.Gamma (19 / 36) ^ 6 * Real.Gamma (23 / 36) ^ 6 *
          Real.Gamma (31 / 36) ^ 6 * Real.Gamma (35 / 36) ^ 6) /
        (Real.Gamma (1 / 36) ^ 6 * Real.Gamma (5 / 36) ^ 6 * Real.Gamma (13 / 36) ^ 6 *
          Real.Gamma (17 / 36) ^ 6 * Real.Gamma (7 / 12) ^ 6 * Real.Gamma (25 / 36) ^ 6 *
          Real.Gamma (29 / 36) ^ 6 * Real.Gamma (11 / 12) ^ 6) =
      1 / 729 := by rw [table1_z4_pow 6]; norm_num

/-! ### 3. Gosper's Infinite Product and Trigonometric Gamma Relation (Example 6.1) -/

/-- Exact trigonometric evaluation `sin (3 * π / 10) / (2 * sin (2 * π / 5) ^ 2) = 1 / √5`. -/
theorem gosper_trig_eq :
    Real.sin (3 * Real.pi / 10) / (2 * Real.sin (2 * Real.pi / 5) ^ 2) = 1 / Real.sqrt 5 := by
  have hsin_ne : Real.sin (2 * Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin_ne)) (Real.sqrt_pos.mpr (by
      norm_num)).ne', show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring,
    Real.sin_pi_div_two_sub, show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul,
    mul_pow, mul_pow, Real.sin_sq, Real.cos_pi_div_five]
  ring_nf; rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring,
    show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, Real.sq_sqrt (by norm_num)]; ring

private lemma gammaSeq_div_ten_mul_prod {k : ℝ} (hk : 0 < k) (N : ℕ) :
    Real.GammaSeq (k / 10) N * (∏ n ∈ Finset.range (N + 1), (10 * (n : ℝ) + k)) =
      (N : ℝ) ^ (k / 10) * (N ! : ℝ) * (10 : ℝ) ^ (N + 1) := by
  dsimp only [Real.GammaSeq]
  simp_rw [show ∀ n : ℕ, k / 10 + (n : ℝ) = (10 : ℝ)⁻¹ * (10 * n + k) from fun _ ↦ by ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, inv_pow]
  field_simp [(Finset.prod_pos fun n _ ↦ by positivity :
    0 < ∏ n ∈ Finset.range (N + 1), (10 * (n : ℝ) + k)).ne',
    pow_ne_zero (N + 1) (by norm_num : (10 : ℝ) ≠ 0)]

private lemma gamma_ten_ratio_eq_one_div_sqrt_five :
    (Real.Gamma (2 / 10) * Real.Gamma (4 / 10) * Real.Gamma (6 / 10) * Real.Gamma (8 / 10)) /
        (Real.Gamma (1 / 10) * Real.Gamma (3 / 10) * Real.Gamma (7 / 10) * Real.Gamma (9 / 10)) =
      1 / Real.sqrt 5 := by
  have hs {t : ℝ} (ht0 : 0 < t) (htp : t < Real.pi) : Real.sin t ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ht0 htp).ne'
  let G := Real.Gamma
  rw [show (G (2/10)*G (4/10)*G (6/10)*G (8/10)) / (G (1/10)*G (3/10)*G (7/10)*G (9/10)) =
      ((G (2/10)*G (1-2/10))*(G (4/10)*G (1-4/10))) /
        ((G (1/10)*G (1-1/10))*(G (3/10)*G (1-3/10))) by norm_num; ring,
    Real.Gamma_mul_Gamma_one_sub, Real.Gamma_mul_Gamma_one_sub, Real.Gamma_mul_Gamma_one_sub,
    Real.Gamma_mul_Gamma_one_sub, show Real.pi * (2/10:ℝ) = Real.pi/5 by ring,
    show Real.pi * (4/10:ℝ) = 2*Real.pi/5 by ring, show Real.pi * (1/10:ℝ) = Real.pi/10 by ring,
    show Real.pi * (3/10:ℝ) = 3*Real.pi/10 by ring, show Real.sin (Real.pi/5) =
      2 * Real.sin (Real.pi/10) * Real.sin (2*Real.pi/5) by rw [show Real.pi/5 = 2*(Real.pi/10)
        by ring, Real.sin_two_mul, show Real.pi/10 = Real.pi/2 - 2*Real.pi/5 by ring,
        Real.cos_pi_div_two_sub], ← gosper_trig_eq]
  field_simp [hs (t := Real.pi / 10) (by positivity) (by linarith [Real.pi_pos]),
    hs (t := 2 * Real.pi / 5) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    hs (t := 3 * Real.pi / 10) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.pi_ne_zero]

/-- Infinite product convergence of Gosper's modulo-`10` rational product to `1 / √5`. -/
theorem hasProd_gosper_ten :
    HasProd (fun n : ℕ ↦
      ((10 * (n : ℝ) + 1) * (10 * n + 3) * (10 * n + 7) * (10 * n + 9)) /
        ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8)))
      (1 / Real.sqrt 5) := by
  let f : ℕ → ℝ := fun n ↦ ((10 * (n : ℝ) + 1) * (10 * n + 3) * (10 * n + 7) * (10 * n + 9)) /
    ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8))
  have hf_bounds (n : ℕ) : 0 < f n ∧ f n < 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (sub_pos.mp (by ring_nf; positivity))⟩
  have hgs (k : ℝ) := Real.GammaSeq_tendsto_Gamma (k / 10)
  have hpartial_succ : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range (N + 1), f n) atTop
      (𝓝 (1 / Real.sqrt 5)) := by
    have hlim : Tendsto (fun N : ℕ ↦ (Real.GammaSeq (2/10) N * Real.GammaSeq (4/10) N *
        Real.GammaSeq (6/10) N * Real.GammaSeq (8/10) N) / (Real.GammaSeq (1/10) N *
        Real.GammaSeq (3/10) N * Real.GammaSeq (7/10) N * Real.GammaSeq (9/10) N)) atTop
        (𝓝 (1 / Real.sqrt 5)) := gamma_ten_ratio_eq_one_div_sqrt_five ▸ Tendsto.div
      ((((hgs 2).mul (hgs 4)).mul (hgs 6)).mul (hgs 8))
      ((((hgs 1).mul (hgs 3)).mul (hgs 7)).mul (hgs 9)) (by positivity)
    refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    let Γ (k : ℝ) : ℝ := Real.GammaSeq (k / 10) N
    let P (k : ℝ) : ℝ := ∏ n ∈ Finset.range (N + 1), (10 * (n : ℝ) + k)
    have hG4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
        (h20 : a + b + c + d = 20) : (Γ a * Γ b * Γ c * Γ d) * (P a * P b * P c * P d) =
        (N : ℝ) ^ (2 : ℝ) * ((N ! : ℝ) * (10 : ℝ) ^ (N + 1)) ^ 4 := by
      simp only [show (Γ a * Γ b * Γ c * Γ d) * (P a * P b * P c * P d) = (Γ a * P a) * (Γ b * P b)
        * (Γ c * P c) * (Γ d * P d) by ring, Γ, P, gammaSeq_div_ten_mul_prod, *]
      rw [show (N : ℝ)^(a/10)*(N ! : ℝ)*10^(N+1)*((N : ℝ)^(b/10)*(N ! : ℝ)*10^(N+1))*
        ((N : ℝ)^(c/10)*(N ! : ℝ)*10^(N+1))*((N : ℝ)^(d/10)*(N ! : ℝ)*10^(N+1)) = ((N : ℝ)^(a/10)*
        (N : ℝ)^(b/10)*(N : ℝ)^(c/10)*(N : ℝ)^(d/10))*((N ! : ℝ)*10^(N+1))^4 by ring]
      simp only [← Real.rpow_add hN_pos, show a / 10 + b / 10 + c / 10 + d / 10 = 2 by linarith]
    have hG4' := hG4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (1 : ℝ) + 3 + 7 + 9 = 20)
    have hG_ne : Γ 1 * Γ 3 * Γ 7 * Γ 9 ≠ 0 := (mul_ne_zero_iff.mp (hG4' ▸ (by positivity :
      (0 : ℝ) < (N : ℝ) ^ (2 : ℝ) * ((N ! : ℝ) * 10 ^ (N + 1)) ^ 4)).ne').1
    have hP_pos {k : ℝ} (hk : 0 < k) : 0 < P k := Finset.prod_pos fun _ _ ↦ by positivity
    rw [show (∏ n ∈ Finset.range (N + 1), f n) = (P 1 * P 3 * P 7 * P 9) / (P 2 * P 4 * P 6 * P 8)
      by dsimp only [f, P]; simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib],
      div_eq_div_iff hG_ne (mul_pos (mul_pos (mul_pos (hP_pos (by norm_num)) (hP_pos (by norm_num)))
        (hP_pos (by norm_num))) (hP_pos (by norm_num))).ne']
    linear_combination hG4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (2 : ℝ) + 4 + 6 + 8 = 20) - hG4'
  have hl_pos : (0 : ℝ) < 1 / Real.sqrt 5 := by positivity
  have hlog_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, -Real.log (f n)) atTop
      (𝓝 (-Real.log (1 / Real.sqrt 5))) := (((Real.continuousAt_log hl_pos.ne').tendsto.comp
    ((tendsto_add_atTop_iff_nat (f := fun N : ℕ ↦ ∏ n ∈ Finset.range N, f n) 1).mp
      hpartial_succ)).neg.congr fun N ↦ by dsimp only [Function.comp_def]; rw [Real.log_prod
    fun n _ ↦ (hf_bounds n).1.ne', Finset.sum_neg_distrib])
  have hsum := ((hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ neg_nonneg.mpr
    (Real.log_nonpos (hf_bounds n).1.le (hf_bounds n).2.le)) _).mpr hlog_tend).neg
  have hexp_prod := hsum.rexp; simp only [neg_neg] at hexp_prod
  rw [Real.exp_log hl_pos] at hexp_prod
  exact hexp_prod.congr_fun fun n ↦ (Real.exp_log (hf_bounds n).1).symm

/-- Value of Gosper's infinite `tprod` modulo `10` equal to `1 / √5`. -/
theorem tprod_gosper_ten :
    (∏' n : ℕ,
      ((10 * (n : ℝ) + 1) * (10 * n + 3) * (10 * n + 7) * (10 * n + 9)) /
        ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8))) =
      1 / Real.sqrt 5 :=
  hasProd_gosper_ten.tprod_eq

/-- Gosper's four-term relation equating the modulo-`10` infinite product, the trigonometric ratio
`sin (3 * π / 10) / (2 * sin (2 * π / 5) ^ 2)`, the modulo-`1/20` Gamma quotient, and `1 / √5`. -/
theorem gosper_relation :
    (∏' n : ℕ,
        ((10 * (n : ℝ) + 1) * (10 * n + 3) * (10 * n + 7) * (10 * n + 9)) /
          ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8))) =
      Real.sin (3 * Real.pi / 10) / (2 * Real.sin (2 * Real.pi / 5) ^ 2) ∧
    Real.sin (3 * Real.pi / 10) / (2 * Real.sin (2 * Real.pi / 5) ^ 2) =
      (Real.Gamma (3 / 20) * Real.Gamma (7 / 20) * Real.Gamma (11 / 20) * Real.Gamma (19 / 20)) /
        (Real.Gamma (1 / 20) * Real.Gamma (9 / 20) * Real.Gamma (13 / 20) *
          Real.Gamma (17 / 20)) ∧
    (Real.Gamma (3 / 20) * Real.Gamma (7 / 20) * Real.Gamma (11 / 20) * Real.Gamma (19 / 20)) /
        (Real.Gamma (1 / 20) * Real.Gamma (9 / 20) * Real.Gamma (13 / 20) *
          Real.Gamma (17 / 20)) =
      1 / Real.sqrt 5 :=
  ⟨tprod_gosper_ten.trans gosper_trig_eq.symm, gosper_trig_eq.trans table1_row1.symm, table1_row1⟩

/-! ### 4. Quotient Tangent Products of the Hurwitz–Lerch Transcendent (Examples 6.2 & 6.3) -/

private lemma neg_I_mul_tan_im_neg_of_abs_re_lt {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    (-I * tan ((2 * θ + Real.pi) / 4)).im < 0 := by
  let w : ℂ := exp (I * θ); let α : ℂ := (2 * θ + Real.pi) / 4
  have him : 0 < (I * w).im := by
    simp only [w, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))
  have hp_ne : 1 + I * w ≠ 0 := fun h0 ↦ by have := congrArg im h0; simp at him this; linarith
  have h1 : exp (α * I) * exp (α * I) = I * w := by
    rw [← exp_add, show α * I + α * I = I * θ + (Real.pi : ℂ) / 2 * I by dsimp [α]; ring,
      exp_add, exp_pi_div_two_mul_I, mul_comm]
  have h2 : exp (-(α * I)) * exp (α * I) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have htan : -I * tan α = (1 - I * w) / (1 + I * w) := by
    rw [tan_eq_sin_div_cos, Complex.sin, Complex.cos, show -α * I = -(α * I) by ring,
      div_div_div_cancel_right₀ two_ne_zero, mul_div_assoc', div_eq_div_iff (fun hc ↦ hp_ne <| by
        have hm := congrArg (· * exp (α * I)) hc; rwa [add_mul, h1, h2, zero_mul, add_comm] at hm)
      hp_ne]
    refine mul_right_cancel₀ (exp_ne_zero (α * I)) ?_
    rw [show -I * ((exp (-(α * I)) - exp (α * I)) * I) = exp (-(α * I)) - exp (α * I) by
      linear_combination -(exp (-(α * I)) - exp (α * I)) * I_sq]
    linear_combination ((1 + I * w) - (1 - I * w)) * h2 - ((1 + I * w) + (1 - I * w)) * h1
  change (-I * tan α).im < 0
  rw [htan, div_im, ← sub_div, show (1 - I * w).im * (1 + I * w).re - (1 - I * w).re *
    (1 + I * w).im = -2 * (I * w).im by simp [add_re, add_im, sub_re, sub_im]; ring]
  exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.mpr hp_ne)

private lemma exp_sub_lerchZeta_eq_tan_quotient_cpow {θ₁ θ₂ : ℂ}
    (h₁ : |θ₁.re| < Real.pi / 2) (h₂ : |θ₂.re| < Real.pi / 2) (c : ℂ) :
    tan ((Real.pi + 2 * θ₁) / 4) ≠ 0 ∧ tan ((Real.pi + 2 * θ₂) / 4) ≠ 0 ∧
      exp (-I * c *
          (exp (I * θ₁) * lerchZeta (-exp (2 * I * θ₁)) 1 (1 / 2) -
            exp (I * θ₂) * lerchZeta (-exp (2 * I * θ₂)) 1 (1 / 2))) =
        (tan ((Real.pi + 2 * θ₁) / 4) / tan ((Real.pi + 2 * θ₂) / 4)) ^ c := by
  let u₁ := -I * tan ((2 * θ₁ + Real.pi) / 4); let u₂ := -I * tan ((2 * θ₂ + Real.pi) / 4)
  have hu₁ := neg_I_mul_tan_im_neg_of_abs_re_lt h₁
  have hu₂ := neg_I_mul_tan_im_neg_of_abs_re_lt h₂
  have ht₁ : tan ((Real.pi + 2 * θ₁) / 4) ≠ 0 := by rw [add_comm]; exact fun h ↦ by simp [h] at hu₁
  have ht₂ : tan ((Real.pi + 2 * θ₂) / 4) ≠ 0 := by rw [add_comm]; exact fun h ↦ by simp [h] at hu₂
  refine ⟨ht₁, ht₂, ?_⟩
  rw [exp_mul_lerchZeta_one_one_half_eq_log_tan h₁, exp_mul_lerchZeta_one_one_half_eq_log_tan h₂]
  change exp (-I * c * (I * log u₁ - I * log u₂)) = _
  rw [show -I * c * (I * log u₁ - I * log u₂) = c * (log u₁ - log u₂) by
      linear_combination -c * (log u₁ - log u₂) * I_sq,
    ← log_div_of_same_im_sign (Or.inl ⟨hu₁, hu₂⟩),
    show u₁ / u₂ = tan ((Real.pi + 2 * θ₁) / 4) / tan ((Real.pi + 2 * θ₂) / 4) by
      dsimp [u₁, u₂]; rw [add_comm (2 * θ₁), add_comm (2 * θ₂)]; field_simp [I_ne_zero, ht₂],
    cpow_def_of_ne_zero (div_ne_zero ht₁ ht₂), mul_comm]

private lemma strip_bounds_for_prod {w : ℂ} {n z : ℕ}
    (hw : |w.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    |(w / (2 * (z : ℂ) + 1)).re| < Real.pi / 2 ∧
      ∀ p ≤ n, |(w * (2 * (z : ℂ) + 1) ^ p).re| < Real.pi / 2 := by
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  have hq_ge : (1 : ℝ) ≤ 2 * (z : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) z]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [show w / (2 * (z : ℂ) + 1) = w * (((2 * (z : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      re_mul_ofReal, abs_mul, abs_of_pos (inv_pos.mpr hq_pos)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hq_ge)).trans_lt
      (hw.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two
        (by nlinarith [one_le_pow₀ (a := 2 * (z : ℝ) + 1) (n := n) hq_ge])))
  · rw [show (2 * (z : ℂ) + 1) ^ p = (((2 * (z : ℝ) + 1) ^ p : ℝ) : ℂ) by push_cast; rfl,
      re_mul_ofReal, abs_mul, abs_of_pos (pow_pos hq_pos p)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_ge hp) (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hw (pow_pos hq_pos n)).trans_eq
        (by field_simp [(pow_pos hq_pos n).ne']))

/-- Double finite product of the exponential of the Hurwitz–Lerch transcendent and quotient
tangent powers on the vertical strip `|m.re|, |r.re| < π / (2 * (2 * z + 1) ^ n)`. -/
theorem lerchZeta_tan_quotient_double_prod (m r : ℂ) (n z : ℕ)
    (hm : |m.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n))
    (hr : |r.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    (∏ p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        Complex.exp (I * (-1 : ℂ) ^ (j + z) * ((1 + 2 * (z : ℂ)) ^ (-(p : ℤ))) *
          (Complex.exp (I * m * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 - 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * m * (1 + 2 * z) ^ p)) 1
              (1 / 2 - (j : ℂ) / (1 + 2 * z)) +
          Complex.exp (I * m * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 + 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * m * (1 + 2 * z) ^ p)) 1
              (1 / 2 + (j : ℂ) / (1 + 2 * z)) -
          Complex.exp (I * r * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 - 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * r * (1 + 2 * z) ^ p)) 1
              (1 / 2 - (j : ℂ) / (1 + 2 * z)) -
          Complex.exp (I * r * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 + 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * r * (1 + 2 * z) ^ p)) 1
              (1 / 2 + (j : ℂ) / (1 + 2 * z))))) *
      (∏ p ∈ Finset.range (n + 1),
        (Complex.tan ((Real.pi + 2 * m * (1 + 2 * z) ^ p) / 4) /
          Complex.tan ((Real.pi + 2 * r * (1 + 2 * z) ^ p) / 4)) ^
          (-(((-1 : ℂ) + (-1 : ℂ) ^ z) * ((1 + 2 * (z : ℂ)) ^ (-(p : ℤ)))))) =
      (Complex.tan ((2 * m + Real.pi + 2 * Real.pi * z) / (4 + 8 * z)) /
          Complex.tan ((Real.pi + 2 * r + 2 * Real.pi * z) / (4 + 8 * z))) ^
        (-1 - 2 * (z : ℂ)) *
      (Complex.tan ((Real.pi + 2 * m * (1 + 2 * z) ^ n) / 4) /
          Complex.tan ((Real.pi + 2 * r * (1 + 2 * z) ^ n) / 4)) ^
        ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) := by
  have hq_ne : (2 * (z : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_pos (2 * z)).ne'
  have h1q : 1 + 2 * (z : ℂ) = 2 * (z : ℂ) + 1 := by ring
  have ha0 : ∀ l : ℕ, (2 * (z : ℂ) + 1) * 0 + (2 * (l : ℂ) + 1) ≠ 0 :=
    fun l ↦ by exact_mod_cast (Nat.succ_pos (2 * l)).ne'
  obtain ⟨hm_bot, hm_pow⟩ := strip_bounds_for_prod hm
  obtain ⟨hr_bot, hr_pow⟩ := strip_bounds_for_prod hr
  have hexp := congrArg (fun u ↦ exp (-I * u)) (congrArg₂ (· - ·)
    (lerchZeta_double_sum_strip (-1) 0 m n z hm ha0)
    (lerchZeta_double_sum_strip (-1) 0 r n z hr ha0))
  simp only [neg_neg, zero_mul, zero_add, mul_zero, cpow_neg_one] at hexp
  rw [show ∀ a₁ a₂ b₁ b₂ : ℂ, -I * ((a₁ + a₂) - (b₁ + b₂)) = (-I * (a₁ - b₁)) + (-I * (a₂ - b₂))
      from fun _ _ _ _ ↦ by ring, exp_add] at hexp
  rw [mul_comm]; refine (congrArg₂ (· * ·) ?_ ?_).trans (hexp.trans ?_)
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have htan := (exp_sub_lerchZeta_eq_tan_quotient_cpow
      (hm_pow p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
      (hr_pow p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
      (-(((-1 : ℂ) + (-1 : ℂ) ^ z) * ((1 + 2 * (z : ℂ)) ^ (-(p : ℤ)))))).2.2
    simp only [← mul_assoc] at htan; simp_rw [← h1q] at htan; rw [← htan]; congr 1
    rw [h1q, zpow_neg, zpow_natCast, pow_succ (-1 : ℂ)]; ring
  · simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hT₂ (w : ℂ) : (-1 : ℂ) ^ (j + z + 1) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
        exp (I * w * (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
        (lerchZeta (-exp (2 * I * w * (2 * z + 1) ^ p)) 1 ((1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
          exp (4 * I * (j : ℂ) * w * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
            lerchZeta (-exp (2 * I * w * (2 * z + 1) ^ p)) 1 ((j : ℂ) / (2 * z + 1) + 1 / 2)) =
        -((-1 : ℂ) ^ (j + z) * ((1 + 2 * (z : ℂ)) ^ (-(p : ℤ))) *
          (exp (I * w * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) * (1 - 2 * (j : ℂ) + 2 * z)) *
            lerchZeta (-exp (2 * I * w * (1 + 2 * z) ^ p)) 1 (1 / 2 - (j : ℂ) / (1 + 2 * z)) +
          exp (I * w * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) * (1 + 2 * (j : ℂ) + 2 * z)) *
            lerchZeta (-exp (2 * I * w * (1 + 2 * z) ^ p)) 1 (1 / 2 + (j : ℂ) / (1 + 2 * z)))) := by
      rw [h1q, zpow_neg, zpow_natCast, pow_succ (-1 : ℂ),
        show I * w * (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
          I * w * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) * (1 - 2 * (j : ℂ) + 2 * z) by ring,
        show (1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 = 1 / 2 - (j : ℂ) / (2 * z + 1) by
          field_simp [hq_ne],
        show (j : ℂ) / (2 * z + 1) + 1 / 2 = 1 / 2 + (j : ℂ) / (2 * z + 1) by ring,
        mul_add, ← mul_assoc _ (exp _) (lerchZeta _ _ _), mul_assoc _ (exp _) (exp _), ← exp_add,
        show I * w * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) * (1 - 2 * (j : ℂ) + 2 * z) +
          4 * I * (j : ℂ) * w * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
          I * w * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) * (1 + 2 * (j : ℂ) + 2 * z) by ring]; ring
    rw [hT₂ m, hT₂ r]; congr 1; ring
  · have htan_top := (exp_sub_lerchZeta_eq_tan_quotient_cpow (hm_pow n le_rfl) (hr_pow n le_rfl)
      ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ)))).2.2
    have htan_bot := (exp_sub_lerchZeta_eq_tan_quotient_cpow hm_bot hr_bot (-1 - 2 * (z : ℂ))).2.2
    have h48 : 4 + 8 * (z : ℂ) = 4 * (2 * (z : ℂ) + 1) := by ring
    rw [show (Real.pi + 2 * (m / (2 * (z : ℂ) + 1))) / 4 =
          (2 * m + Real.pi + 2 * Real.pi * z) / (4 + 8 * z) by rw [h48]; field_simp [hq_ne]; ring,
      show (Real.pi + 2 * (r / (2 * (z : ℂ) + 1))) / 4 =
          (Real.pi + 2 * r + 2 * Real.pi * z) / (4 + 8 * z) by rw [h48]; field_simp [hq_ne]; ring]
      at htan_bot
    simp only [← mul_assoc] at htan_top; simp_rw [← h1q] at htan_top
    rw [← htan_bot, ← htan_top, ← exp_add]; congr 1
    rw [one_div (2 * (z : ℂ) + 1), inv_inv,
      show I * (m / (2 * (z : ℂ) + 1)) = I * m / (2 * z + 1) by ring,
      show 2 * I * (m / (2 * (z : ℂ) + 1)) = 2 * I * m / (2 * z + 1) by ring,
      show I * (r / (2 * (z : ℂ) + 1)) = I * r / (2 * z + 1) by ring,
      show 2 * I * (r / (2 * (z : ℂ) + 1)) = 2 * I * r / (2 * z + 1) by ring,
      h1q, zpow_neg, zpow_natCast]; ring_nf

/-- Real-parameter corollary of `lerchZeta_tan_quotient_double_prod` on `(-π/(2*(2z+1)^n),
π/(2*(2z+1)^n))`, where all tangent arguments lie in `(0, π/2)` and `Real.tan` factors remain
strictly positive. -/
theorem lerchZeta_tan_quotient_double_prod_ofReal (m r : ℝ) (n z : ℕ)
    (hm : |m| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n))
    (hr : |r| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    (∏ p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        Complex.exp (I * (-1 : ℂ) ^ (j + z) * ((1 + 2 * (z : ℂ)) ^ (-(p : ℤ))) *
          (Complex.exp (I * m * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 - 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * m * (1 + 2 * z) ^ p)) 1
              (1 / 2 - (j : ℂ) / (1 + 2 * z)) +
          Complex.exp (I * m * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 + 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * m * (1 + 2 * z) ^ p)) 1
              (1 / 2 + (j : ℂ) / (1 + 2 * z)) -
          Complex.exp (I * r * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 - 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * r * (1 + 2 * z) ^ p)) 1
              (1 / 2 - (j : ℂ) / (1 + 2 * z)) -
          Complex.exp (I * r * ((1 + 2 * (z : ℂ)) ^ ((p : ℤ) - 1)) *
              (1 + 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta (-Complex.exp (2 * I * r * (1 + 2 * z) ^ p)) 1
              (1 / 2 + (j : ℂ) / (1 + 2 * z))))) *
      (∏ p ∈ Finset.range (n + 1),
        (((Real.tan ((Real.pi + 2 * m * (1 + 2 * z) ^ p) / 4) /
          Real.tan ((Real.pi + 2 * r * (1 + 2 * z) ^ p) / 4) : ℝ) : ℂ)) ^
          (-(((-1 : ℂ) + (-1 : ℂ) ^ z) * ((1 + 2 * (z : ℂ)) ^ (-(p : ℤ)))))) =
      ((Real.tan ((2 * m + Real.pi + 2 * Real.pi * z) / (4 + 8 * z)) /
          Real.tan ((Real.pi + 2 * r + 2 * Real.pi * z) / (4 + 8 * z)) : ℝ) : ℂ) ^
        (-1 - 2 * (z : ℂ)) *
      ((Real.tan ((Real.pi + 2 * m * (1 + 2 * z) ^ n) / 4) /
          Real.tan ((Real.pi + 2 * r * (1 + 2 * z) ^ n) / 4) : ℝ) : ℂ) ^
        ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) := by
  convert lerchZeta_tan_quotient_double_prod (m : ℂ) (r : ℂ) n z (by simpa using hm)
    (by simpa using hr) using 4 <;> simp only [ofReal_div, ofReal_tan, ofReal_add, ofReal_mul,
      ofReal_pow, ofReal_natCast, ofReal_ofNat, ofReal_one]

/-- Single finite product of the exponential of the Hurwitz–Lerch transcendent and quotient
tangent functions on the vertical strip `|m.re|, |r.re| < π / 2`. -/
theorem lerchZeta_tan_quotient_prod (m r : ℂ) (z : ℕ)
    (hm : |m.re| < Real.pi / 2) (hr : |r.re| < Real.pi / 2) :
    (∏ j ∈ Finset.Icc 1 z,
        Complex.exp (I * (-1 : ℂ) ^ (j + z) *
          (Complex.exp (I * m * (1 - 2 * (j : ℂ) / (1 + 2 * z))) *
            Complex.lerchZeta (-Complex.exp (2 * I * m)) 1
              (1 / 2 - (j : ℂ) / (1 + 2 * z)) +
          Complex.exp (I * m * (1 + 2 * (j : ℂ) / (1 + 2 * z))) *
            Complex.lerchZeta (-Complex.exp (2 * I * m)) 1
              (1 / 2 + (j : ℂ) / (1 + 2 * z)) -
          Complex.exp (I * r * (1 - 2 * (j : ℂ) / (1 + 2 * z))) *
            Complex.lerchZeta (-Complex.exp (2 * I * r)) 1
              (1 / 2 - (j : ℂ) / (1 + 2 * z)) -
          Complex.exp (I * r * (1 + 2 * (j : ℂ) / (1 + 2 * z))) *
            Complex.lerchZeta (-Complex.exp (2 * I * r)) 1
              (1 / 2 + (j : ℂ) / (1 + 2 * z))))) =
      (Complex.tan ((2 * m + Real.pi) / 4) *
          (Complex.tan ((2 * m + Real.pi + 2 * Real.pi * z) / (4 + 8 * z)) /
            Complex.tan ((Real.pi + 2 * r + 2 * Real.pi * z) / (4 + 8 * z))) ^
          (-1 - 2 * (z : ℂ))) /
        (Complex.tan ((Real.pi + 2 * r) / 4) *
          (Complex.tan ((2 * m + Real.pi) / 4) / Complex.tan ((Real.pi + 2 * r) / 4)) ^
            (1 - (-1 : ℂ) ^ z)) := by
  have h1q_ne : (1 + 2 * (z : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 * z).ne'
  have h0 := lerchZeta_tan_quotient_double_prod m r 0 z (by simpa using hm) (by simpa using hr)
  simp only [zero_add, Finset.range_one, Finset.prod_singleton, CharP.cast_eq_zero, neg_zero,
    zpow_zero, mul_one, pow_zero, cpow_one, zero_sub, zpow_neg_one] at h0
  obtain ⟨ht_m, ht_r, _⟩ := exp_sub_lerchZeta_eq_tan_quotient_cpow hm hr 0
  rw [add_comm (Real.pi : ℂ) (2 * m)] at h0 ht_m
  have hpow_ne : (tan ((2 * m + Real.pi) / 4) / tan ((Real.pi + 2 * r) / 4)) ^
      (1 - (-1 : ℂ) ^ z) ≠ 0 :=
    (cpow_def_of_ne_zero (div_ne_zero ht_m ht_r) _).symm ▸ exp_ne_zero _
  simp_rw [show ∀ (w : ℂ) (j : ℕ), I * w * (1 - 2 * (j : ℂ) / (1 + 2 * z)) =
      I * w * (1 + 2 * (z : ℂ))⁻¹ * (1 - 2 * (j : ℂ) + 2 * z) from
      fun _ _ ↦ by field_simp [h1q_ne]; ring,
    show ∀ (w : ℂ) (j : ℕ), I * w * (1 + 2 * (j : ℂ) / (1 + 2 * z)) =
      I * w * (1 + 2 * (z : ℂ))⁻¹ * (1 + 2 * (j : ℂ) + 2 * z) from
      fun _ _ ↦ by field_simp [h1q_ne]; ring]
  rw [show -(-1 + (-1 : ℂ) ^ z) = 1 - (-1 : ℂ) ^ z by ring] at h0
  rw [eq_div_iff (mul_ne_zero ht_r hpow_ne), mul_left_comm, h0, mul_left_comm,
    mul_div_cancel₀ _ ht_r, mul_comm]


end Papers.arxiv_2309_03342
