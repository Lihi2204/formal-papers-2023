module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Papers.arxiv_2309_08502.Example2Structure
public import Papers.arxiv_2309_08502.Examples

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_08502.Example1Structure
import Papers.arxiv_2309_08502.Example2HigherOrder
import Papers.arxiv_2309_08502.Example2Resultant

/-!
# Case-Analysis Helpers for Full Higher-Order Example 2 Irreducibility

This internal support module provides root-modulus refinements, arithmetic bounds, `vP = 0` and
`vQ = 0` contradiction closures, and the shifted-polynomial (`X + 1`) Ostrowski valuation bound used
by `Papers.arxiv_2309_08502.Example2General`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

/-! ### Root-separation, arithmetic, and `p`-adic valuation helpers -/

lemma natDegree_comp_C_mul_X_eq {p a : ℕ} (hp : 1 ≤ p) {P hP : ℤ[X]}
    (hcomp : P.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a) * hP) (_hP0 : P ≠ 0) :
    hP.natDegree = P.natDegree := by
  have hpz : (p : ℤ) ≠ 0 := by omega
  have hpa : (p : ℤ) ^ a ≠ 0 := pow_ne_zero a hpz
  have hcoeff : ∀ i, hP.coeff i = 0 ↔ P.coeff i = 0 := by
    intro i
    have hi := congrArg (fun g : ℤ[X] ↦ g.coeff i) hcomp
    rw [coeff_C_mul] at hi
    have hcomp_c : (P.comp (C (p : ℤ) * X)).coeff i = (p : ℤ) ^ i * P.coeff i := by
      clear hi hcomp _hP0
      induction P using Polynomial.induction_on' with
      | add u v hu hv => rw [add_comp, coeff_add, coeff_add, hu, hv, mul_add]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
          mul_left_comm (C c), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        split_ifs with h
        · subst h; ring
        · simp
    rw [hcomp_c] at hi
    have hpi : (p : ℤ) ^ i ≠ 0 := pow_ne_zero i hpz
    constructor
    · intro h0; rw [h0, mul_zero] at hi; exact (mul_eq_zero.mp hi).resolve_left hpi
    · intro h0; rw [h0, mul_zero] at hi; exact (mul_eq_zero.mp hi.symm).resolve_left hpa
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    exact (hcoeff i).mpr (coeff_eq_zero_of_natDegree_lt hi)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    exact (hcoeff i).mp (coeff_eq_zero_of_natDegree_lt hi)

lemma norm_lt_c_in_of_two_mul_j_lt {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) (h2j : 2 * j < m) {θ : ℂ}
    (hθ : Polynomial.aeval θ (example2Poly p ℓ j m k d ε) = 0)
    (hlt : ‖θ‖ < 1 / (p : ℝ)) :
    ‖θ‖ < 1 / (p : ℝ) ^ 2 := by
  have hpow := norm_pow_inner_lt_example2Poly hp (by omega) hj hm hk hd1 hε hθ hlt
  have hp2 : 2 ≤ p := hp.two_le
  have hden : 2 * p ^ (m + 2 * j) ≤ p ^ (k - j) * d := by
    have hpow_le : p ^ (2 * m + 2 * ℓ) ≤ p ^ (k - j) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have h2_le : 2 ≤ p ^ 6 := by
      have := Nat.pow_le_pow_left hp2 6
      omega
    have hexp : m + 2 * j + 6 ≤ 2 * m + 2 * ℓ := by omega
    calc
      2 * p ^ (m + 2 * j) ≤ p ^ 6 * p ^ (m + 2 * j) := Nat.mul_le_mul_right _ h2_le
      _ = p ^ (m + 2 * j + 6) := by rw [← pow_add, Nat.add_comm 6]
      _ ≤ p ^ (2 * m + 2 * ℓ) := Nat.pow_le_pow_right hp.pos hexp
      _ ≤ p ^ (k - j) := hpow_le
      _ ≤ p ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
  have hden_r : 2 * (p : ℝ) ^ m * (p : ℝ) ^ (2 * j) ≤ (p : ℝ) ^ (k - j) * (d : ℝ) := by
    have : ((2 * p ^ (m + 2 * j) : ℕ) : ℝ) ≤ ((p ^ (k - j) * d : ℕ) : ℝ) := by
      exact_mod_cast hden
    push_cast at this
    rw [pow_add] at this
    linarith
  have hrhs_le : 2 * (p : ℝ) ^ m / ((p : ℝ) ^ (k - j) * (d : ℝ)) ≤ (1 / (p : ℝ) ^ 2) ^ j := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      2 * (p : ℝ) ^ m * (p : ℝ) ^ (2 * j) ≤ (p : ℝ) ^ (k - j) * (d : ℝ) := hden_r
      _ = 1 * ((p : ℝ) ^ (k - j) * (d : ℝ)) := by ring
  have hpow_lt : ‖θ‖ ^ j < (1 / (p : ℝ) ^ 2) ^ j := hpow.trans_le hrhs_le
  by_contra hge
  push Not at hge
  have hpow_ge : (1 / (p : ℝ) ^ 2) ^ j ≤ ‖θ‖ ^ j := pow_le_pow_left₀ (by positivity) hge j
  linarith

lemma norm_lt_one_eighth_of_p_two {ℓ j m k d : ℕ} {ε : ℤ}
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) (_h2j : 2 * j < m) (hk_lt : k - j - 1 < 3 * (m - j)) {θ : ℂ}
    (hθ : Polynomial.aeval θ (example2Poly 2 ℓ j m k d ε) = 0)
    (hlt : ‖θ‖ < (1 / 2 : ℝ)) :
    ‖θ‖ < (1 / 8 : ℝ) := by
  have hp : Nat.Prime 2 := by decide
  have hpow := norm_pow_inner_lt_example2Poly hp (by omega) hj hm hk hd1 hε hθ hlt
  have h3j : 3 * j + 2 * ℓ ≤ m := by omega
  have hden : 2 * 2 ^ (m + 3 * j) ≤ 2 ^ (k - j) * d := by
    have hpow_le : 2 ^ (2 * m + 2 * ℓ) ≤ 2 ^ (k - j) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hexp : m + 3 * j + 1 ≤ 2 * m + 2 * ℓ := by omega
    calc
      2 * 2 ^ (m + 3 * j) = 2 ^ (m + 3 * j + 1) := by rw [← pow_succ']
      _ ≤ 2 ^ (2 * m + 2 * ℓ) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ 2 ^ (k - j) := hpow_le
      _ ≤ 2 ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
  have hden_r : 2 * (2 : ℝ) ^ m * (8 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - j) * (d : ℝ) := by
    have : ((2 * 2 ^ (m + 3 * j) : ℕ) : ℝ) ≤ ((2 ^ (k - j) * d : ℕ) : ℝ) := by
      exact_mod_cast hden
    push_cast at this
    rw [pow_add] at this
    rw [show (8 : ℝ) ^ j = (2 : ℝ) ^ (3 * j) by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]]
    linarith
  have hrhs_le : 2 * (2 : ℝ) ^ m / ((2 : ℝ) ^ (k - j) * (d : ℝ)) ≤ (1 / 8 : ℝ) ^ j := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpow_lt : ‖θ‖ ^ j < (1 / 8 : ℝ) ^ j := hpow.trans_le hrhs_le
  by_contra hge
  push Not at hge
  have hpow_ge : (1 / 8 : ℝ) ^ j ≤ ‖θ‖ ^ j := pow_le_pow_left₀ (by positivity) hge j
  linarith

lemma norm_gt_p_pow_four_of_le_two_mul_j {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) (hm2j : m ≤ 2 * j) {θ : ℂ}
    (hθ : Polynomial.aeval θ (example2Poly p ℓ j m k d ε) = 0)
    (hgt : (p : ℝ) ^ 2 < ‖θ‖) :
    (p : ℝ) ^ 4 < ‖θ‖ := by
  have hpow := norm_pow_outer_gt_example2Poly hp (by omega) hj hm hk hd1 hε hθ hgt
  have hp2 : 2 ≤ p := hp.two_le
  have hnum : 2 * p ^ (4 * (m - j)) ≤ p ^ (k - j) * d := by
    have h2_le : 2 ≤ p ^ 6 := by
      have := Nat.pow_le_pow_left hp2 6
      omega
    have hexp : 4 * (m - j) + 6 ≤ k - j := by omega
    calc
      2 * p ^ (4 * (m - j)) ≤ p ^ 6 * p ^ (4 * (m - j)) := Nat.mul_le_mul_right _ h2_le
      _ = p ^ (4 * (m - j) + 6) := by rw [← pow_add, Nat.add_comm 6]
      _ ≤ p ^ (k - j) := Nat.pow_le_pow_right hp.pos hexp
      _ ≤ p ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
  have hnum_r : ((p : ℝ) ^ 4) ^ (m - j) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) := by
    have : ((2 * p ^ (4 * (m - j)) : ℕ) : ℝ) ≤ ((p ^ (k - j) * d : ℕ) : ℝ) := by
      exact_mod_cast hnum
    push_cast at this
    rw [← pow_mul]
    linarith
  have hpow_lt : ((p : ℝ) ^ 4) ^ (m - j) < ‖θ‖ ^ (m - j) := hnum_r.trans_lt hpow
  by_contra hle
  push Not at hle
  have hpow_le : ‖θ‖ ^ (m - j) ≤ ((p : ℝ) ^ 4) ^ (m - j) := pow_le_pow_left₀ (norm_nonneg _) hle _
  linarith

lemma norm_gt_eight_of_p_two {ℓ j m k d : ℕ} {ε : ℤ}
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) (hk3 : 3 * (m - j) ≤ k - j - 1) {θ : ℂ}
    (hθ : Polynomial.aeval θ (example2Poly 2 ℓ j m k d ε) = 0)
    (hgt : (4 : ℝ) < ‖θ‖) :
    (8 : ℝ) < ‖θ‖ := by
  have hp : Nat.Prime 2 := by decide
  have hgt' : (2 : ℝ) ^ 2 < ‖θ‖ := by norm_num at hgt ⊢; exact hgt
  have hpow := norm_pow_outer_gt_example2Poly hp (by omega) hj hm hk hd1 hε hθ hgt'
  have hnum : 2 * 2 ^ (3 * (m - j)) ≤ 2 ^ (k - j) * d := by
    have hkj : 1 ≤ k - j := by omega
    calc
      2 * 2 ^ (3 * (m - j)) ≤ 2 * 2 ^ (k - j - 1) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hk3)
      _ = 2 ^ (k - j - 1 + 1) := (pow_succ' 2 (k - j - 1)).symm
      _ = 2 ^ (k - j) := by rw [Nat.sub_add_cancel hkj]
      _ ≤ 2 ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
  have hnum_r : (8 : ℝ) ^ (m - j) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (k - j) * (d : ℝ) := by
    have : ((2 * 2 ^ (3 * (m - j)) : ℕ) : ℝ) ≤ ((2 ^ (k - j) * d : ℕ) : ℝ) := by
      exact_mod_cast hnum
    push_cast at this
    rw [show (8 : ℝ) ^ (m - j) = (2 : ℝ) ^ (3 * (m - j)) by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]]
    linarith
  have hpow_lt : (8 : ℝ) ^ (m - j) < ‖θ‖ ^ (m - j) := hnum_r.trans_lt hpow
  by_contra hle
  push Not at hle
  have hpow_le : ‖θ‖ ^ (m - j) ≤ (8 : ℝ) ^ (m - j) := pow_le_pow_left₀ (norm_nonneg _) hle _
  linarith

lemma c_out_real_properties {p ℓ j m k d : ℕ} (hp : p.Prime)
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d) :
    let c_out : ℝ := ((1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ)) ^ (((m - j : ℕ) : ℝ)⁻¹)
    (p : ℝ) ^ 2 ≤ c_out ∧
      c_out ^ (m - j) = (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) ∧
      c_out / 2 ≤ c_out - (p : ℝ) := by
  intro c_out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hbase_pos : 0 < (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) := by positivity
  have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by
    have : 0 < m - j := by omega
    exact_mod_cast this
  have hmj_ne : ((m - j : ℕ) : ℝ) ≠ 0 := hmj_pos.ne'
  have hpow_eq : c_out ^ (m - j) = (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) := by
    dsimp [c_out]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hmj_ne, Real.rpow_one]
  have hpsq_le : ((p : ℝ) ^ 2) ^ (m - j) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) := by
    have hnat : 2 * p ^ (2 * (m - j)) ≤ p ^ (k - j) * d := by
      have h2 : 2 ≤ p ^ 14 := by
        have := Nat.pow_le_pow_left hp2 14
        omega
      have hexp : 2 * (m - j) + 14 ≤ k - j := by omega
      calc
        2 * p ^ (2 * (m - j)) ≤ p ^ 14 * p ^ (2 * (m - j)) := Nat.mul_le_mul_right _ h2
        _ = p ^ (2 * (m - j) + 14) := by rw [← pow_add, Nat.add_comm 14]
        _ ≤ p ^ (k - j) := Nat.pow_le_pow_right hp.pos hexp
        _ ≤ p ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
    have hr : ((2 * p ^ (2 * (m - j)) : ℕ) : ℝ) ≤ ((p ^ (k - j) * d : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    rw [← pow_mul]
    linarith
  have hpsq_c : (p : ℝ) ^ 2 ≤ c_out := by
    by_contra hlt
    push Not at hlt
    have hc_nonneg : 0 ≤ c_out := Real.rpow_nonneg hbase_pos.le _
    have hpow_lt : c_out ^ (m - j) < ((p : ℝ) ^ 2) ^ (m - j) :=
      pow_lt_pow_left₀ hlt hc_nonneg (by omega)
    linarith
  have h2p_le : 2 * (p : ℝ) ≤ c_out := by
    have : 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    linarith
  exact ⟨hpsq_c, hpow_eq, by linarith⟩

private lemma pow_two_succ_le_pow_three : ∀ n : ℕ, 3 ≤ n → 2 ^ (n + 1) ≤ 3 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | n + 4, _ => by
    have ih := pow_two_succ_le_pow_three (n + 3) (by omega)
    calc
      2 ^ (n + 4 + 1) = 2 * 2 ^ (n + 3 + 1) := pow_succ' 2 (n + 3 + 1)
      _ ≤ 2 * 3 ^ (n + 3) := Nat.mul_le_mul_left 2 ih
      _ ≤ 3 * 3 ^ (n + 3) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 ^ (n + 4) := (pow_succ' 3 (n + 3)).symm

lemma pow_four_le_twentyOne_mul_two_pow : ∀ x : ℕ, x ^ 4 ≤ 21 * 2 ^ x
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | 5 => by norm_num
  | 6 => by norm_num
  | 7 => by norm_num
  | 8 => by norm_num
  | n + 9 => by
    have ih := pow_four_le_twentyOne_mul_two_pow (n + 8)
    have hlin : (n + 9) ^ 4 ≤ 2 * (n + 8) ^ 4 := by
      have h1 : 6 * (n + 9) ≤ 7 * (n + 8) := by omega
      have h2 := Nat.pow_le_pow_left h1 4
      rw [mul_pow, mul_pow] at h2
      have h64 : (6 : ℕ) ^ 4 = 1296 := by norm_num
      have h74 : (7 : ℕ) ^ 4 = 2401 := by norm_num
      rw [h64, h74] at h2
      omega
    have hpow : 2 ^ (n + 9) = 2 * 2 ^ (n + 8) := pow_succ' 2 (n + 8)
    omega

lemma thirtyTwo_mul_sub_sq_le_nine_mul_two_pow :
    ∀ E : ℕ, 3 ≤ E → 32 * (E - 1) ^ 2 ≤ 9 * 2 ^ (E + 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | 4, _ => by norm_num
  | E + 5, _ => by
    have ih := thirtyTwo_mul_sub_sq_le_nine_mul_two_pow (E + 4) (by omega)
    have hlin : (E + 4) ^ 2 ≤ 2 * (E + 3) ^ 2 := by nlinarith
    have hsub : E + 5 - 1 = E + 4 := by omega
    have hsub' : E + 4 - 1 = E + 3 := by omega
    rw [hsub'] at ih
    rw [hsub, pow_succ' 2 (E + 5)]
    nlinarith

lemma four_mul_add_two_mul_sub_le_two_pow :
    ∀ E : ℕ, 3 ≤ E → (4 * E + 2) * (E - 1) ≤ 2 * 2 ^ (E + 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | 4, _ => by norm_num
  | E + 5, _ => by
    have ih := four_mul_add_two_mul_sub_le_two_pow (E + 4) (by omega)
    have hlin : (4 * (E + 5) + 2) * (E + 4) ≤ 2 * ((4 * (E + 4) + 2) * (E + 3)) := by
      nlinarith
    have hsub : E + 5 - 1 = E + 4 := by omega
    have hsub' : E + 4 - 1 = E + 3 := by omega
    rw [hsub'] at ih
    rw [hsub, pow_succ' 2 (E + 5)]
    nlinarith

lemma two_mul_le_two_pow' : ∀ n : ℕ, 2 * n ≤ 2 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
    have ih := two_mul_le_two_pow' (n + 1)
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
    rw [pow_succ']
    omega

private lemma six_mul_le_three_pow_add_three' : ∀ n : ℕ, 6 * n ≤ 3 ^ n + 3
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
    have ih := six_mul_le_three_pow_add_three' (n + 1)
    have h4 : 9 ≤ 3 ^ (n + 2) :=
      (show 9 = 3 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at h4 ⊢
    omega

private lemma p_sub_two_mul_le_pow' {p : ℕ} (hp : 5 ≤ p) :
    ∀ v : ℕ, 1 ≤ v → (p - 2) * v + 2 ≤ p ^ v
  | 0, h => by omega
  | 1, _ => by simp; omega
  | v + 2, _ => by
    have ih := p_sub_two_mul_le_pow' hp (v + 1) (by omega)
    have h5n : 1 ≤ p ^ (v + 1) := Nat.one_le_pow (v + 1) p (by omega)
    have hsplit : p * p ^ (v + 1) = p ^ (v + 1) + (p - 1) * p ^ (v + 1) := by
      calc
        p * p ^ (v + 1) = (1 + (p - 1)) * p ^ (v + 1) := by congr 1; omega
        _ = p ^ (v + 1) + (p - 1) * p ^ (v + 1) := by ring
    have hmul : p - 2 ≤ (p - 1) * p ^ (v + 1) := by
      calc
        p - 2 ≤ p - 1 := by omega
        _ = (p - 1) * 1 := (mul_one _).symm
        _ ≤ (p - 1) * p ^ (v + 1) := Nat.mul_le_mul_left _ h5n
    have hmul2 : (p - 2) * (v + 2) = (p - 2) * (v + 1) + (p - 2) := by ring
    rw [pow_succ', hsplit]
    omega

lemma padicValNat_ell_and_tri {p ℓ : ℕ} (hp : p.Prime) (hℓ : 3 ≤ ℓ)
    (hp_sub : p.Coprime (ℓ - 1)) (hdvd_T : p ∣ ℓ * (ℓ - 1) / 2) :
    let E := padicValNat p (ℓ * (ℓ - 1) / 2)
    1 ≤ E ∧ p ∣ ℓ ∧ (p = 2 → 4 ≤ ℓ) ∧ p ^ E ≤ ℓ ∧
      (3 ≤ E → 2 ^ (E + 1) ≤ ℓ) ∧
      padicValNat p ℓ = (if p = 2 then E + 1 else E) := by
  intro E
  have heven : 2 ∣ ℓ * (ℓ - 1) := by
    rcases Nat.even_or_odd ℓ with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q - 1), by ring⟩
    · exact ⟨(2 * q + 1) * q, by rw [Nat.add_sub_cancel]; ring⟩
  have h2T : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' heven
  have hT_pos : 0 < ℓ * (ℓ - 1) / 2 := by
    have hℓ1 : 2 ≤ ℓ - 1 := by omega
    have hmul_pos : 2 ≤ ℓ * (ℓ - 1) := by nlinarith
    exact Nat.div_pos hmul_pos (by decide)
  have : Fact p.Prime := ⟨hp⟩
  have hE1 : 1 ≤ E := by
    dsimp [E]
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hT_pos.ne').mp (by simpa using hdvd_T)
  have hp_dvd_prod : p ∣ ℓ * (ℓ - 1) := hdvd_T.trans ⟨2, by linarith⟩
  have hp_dvd_ell : p ∣ ℓ := (hp.dvd_mul.mp hp_dvd_prod).resolve_right fun h ↦
    hp.not_dvd_one (hp_sub ▸ Nat.dvd_gcd (dvd_refl p) h)
  have hp2_four : p = 2 → 4 ≤ ℓ := by
    intro hp2
    subst hp2
    by_contra hlt4
    have hℓ3 : ℓ = 3 := by omega
    subst hℓ3
    norm_num at hdvd_T
  have hcop : Nat.Coprime p (ℓ - 1) := hp_sub
  have hval_sub0 : padicValNat p (ℓ - 1) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd fun h ↦
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_refl p) h)
  have hval_prod : padicValNat p (ℓ * (ℓ - 1)) = padicValNat p ℓ := by
    simp only [Nat.padicValNat_def] at hval_sub0 ⊢
    rw [Nat.multiplicity_mul (by omega) (by omega), hval_sub0, add_zero]
  have hval_ell : padicValNat p ℓ = if p = 2 then E + 1 else E := by
    have h2 : multiplicity p (2 * (ℓ * (ℓ - 1) / 2)) =
        multiplicity p 2 + E := by
      dsimp [E]
      rw [Nat.padicValNat_def]
      exact Nat.multiplicity_mul (by decide) hT_pos.ne'
    have hval_prod' : multiplicity p (ℓ * (ℓ - 1)) = multiplicity p ℓ := by
      simpa only [Nat.padicValNat_def] using hval_prod
    rw [h2T, hval_prod'] at h2
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte, Nat.padicValNat_def, Nat.multiplicity_self (by decide : 1 < 2)] at h2 ⊢
      omega
    · simp only [hp2, ↓reduceIte, Nat.padicValNat_def] at h2 ⊢
      have hv2 : multiplicity p 2 = 0 :=
        multiplicity_eq_zero_of_not_dvd fun h ↦ by
          have := hp.two_le
          have := Nat.le_of_dvd (by decide) h
          omega
      omega
  have hpE_dvd : p ^ E ∣ ℓ := by
    have hdiv : E ≤ padicValNat p ℓ := by rw [hval_ell]; split_ifs <;> omega
    have hfull : p ^ padicValNat p ℓ ∣ ℓ := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p ℓ
    exact (pow_dvd_pow p hdiv).trans hfull
  have hpE_le : p ^ E ≤ ℓ := Nat.le_of_dvd (by omega) hpE_dvd
  have h2E1_le : 3 ≤ E → 2 ^ (E + 1) ≤ ℓ := by
    intro hE3
    by_cases hp2 : p = 2
    · subst hp2
      have hdiv : E + 1 ≤ padicValNat 2 ℓ := by rw [hval_ell]; simp
      have hfull : 2 ^ padicValNat 2 ℓ ∣ ℓ := by
        rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 ℓ
      exact Nat.le_of_dvd (by omega) ((pow_dvd_pow 2 hdiv).trans hfull)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      calc
        2 ^ (E + 1) ≤ 3 ^ E := pow_two_succ_le_pow_three E hE3
        _ ≤ p ^ E := Nat.pow_le_pow_left hp3 E
        _ ≤ ℓ := hpE_le
  exact ⟨hE1, hp_dvd_ell, hp2_four, hpE_le, h2E1_le, hval_ell⟩

/-! ### Case 1 (`vP = 0`) and Case 2 (`vQ = 0`) -/

private lemma contra_vP_eq_zero_p3 {aP dP δP d : ℕ} (hp : Nat.Prime 3)
    (ha1 : 1 ≤ aP) (had : aP ≤ dP) (hd1 : 1 ≤ d) (hδP_d : δP ∣ d) (hpd : 1 + d ≤ 3)
    {P : ℤ[X]} (hP_deg : P.natDegree = dP) (hPlc : P.leadingCoeff.natAbs = 1)
    (hP0_ne : P.eval 0 ≠ 0) (hevP_0_r : |((P.eval 0 : ℤ) : ℝ)| = (3 : ℝ) ^ aP)
    (hevP_p_r : |((P.eval (3 : ℤ) : ℤ) : ℝ)| = (3 : ℝ) ^ aP * (δP : ℝ))
    (hsep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < 1 / (3 : ℝ) ∨ (3 : ℝ) ^ 2 < ‖θ‖) : False := by
  obtain ⟨r, s, hrs, hf2, hf1, _, _, hr0⟩ :=
    factor_root_product_bounds (by omega) hPlc hP0_ne hp hsep
      (by positivity) le_rfl (le_refl ((3 : ℝ) ^ 2)) hsep
  rw [hP_deg] at hrs
  have hr1 : 1 ≤ r := by
    by_contra hr0_neg
    have h_lt := hr0 (by omega)
    rw [hevP_0_r] at h_lt
    norm_num at h_lt
    have hs_ge : aP ≤ s := by omega
    have hpow_ge : (3 : ℝ) ^ (2 * aP) ≤ (9 : ℝ) ^ s := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_gt : (3 : ℝ) ^ aP < (3 : ℝ) ^ (2 * aP) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hδP_le : δP ≤ 2 := (Nat.le_of_dvd (by omega) hδP_d).trans (by omega)
  have hδP_le2 : (δP : ℝ) ≤ 2 := by exact_mod_cast hδP_le
  norm_num at hf1 hf2 hevP_p_r hevP_0_r
  rw [hevP_p_r] at hf2
  rw [hevP_p_r, hevP_0_r] at hf1
  have hf1' : (8 : ℝ) ^ r * (2 / 3 : ℝ) ^ s < 2 := by
    have hdiv : (8 : ℝ) ^ r * (2 / 3 : ℝ) ^ s * (3 : ℝ) ^ aP < 2 * (3 : ℝ) ^ aP := by
      calc
        (8 : ℝ) ^ r * (2 / 3 : ℝ) ^ s * (3 : ℝ) ^ aP < (3 : ℝ) ^ aP * (δP : ℝ) := hf1
        _ ≤ (3 : ℝ) ^ aP * 2 := by gcongr
        _ = 2 * (3 : ℝ) ^ aP := by ring
    exact lt_of_mul_lt_mul_right hdiv (by positivity)
  have hf2' : (8 / 3 : ℝ) ^ r * (6 : ℝ) ^ s < (3 : ℝ) ^ aP * 2 := by
    have : (3 : ℝ) ^ aP * (δP : ℝ) ≤ (3 : ℝ) ^ aP * 2 := by gcongr
    linarith
  have h4r_le_s : 4 * r ≤ s := by
    by_contra hlt
    have hs_le : s ≤ 4 * r - 1 := by omega
    have hf1_int : (2 : ℝ) ^ (3 * r + s) < (3 : ℝ) ^ s * 2 := by
      calc
        (2 : ℝ) ^ (3 * r + s) = (8 : ℝ) ^ r * (2 : ℝ) ^ s := by
          rw [pow_add, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
        _ = (8 : ℝ) ^ r * (2 / 3 : ℝ) ^ s * (3 : ℝ) ^ s := by rw [div_pow]; field_simp
        _ < 2 * (3 : ℝ) ^ s := by gcongr
        _ = (3 : ℝ) ^ s * 2 := by ring
    have hs_lt : (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ (4 * r - 1) ≤
        (2 : ℝ) ^ (3 * r + s) * (3 : ℝ) ^ (4 * r - 1 - s) := by
      have hpow_23 : (2 : ℝ) ^ (4 * r - 1) ≤ (2 : ℝ) ^ s * (3 : ℝ) ^ (4 * r - 1 - s) := by
        have h1 : (2 : ℝ) ^ (4 * r - 1 - s) ≤ (3 : ℝ) ^ (4 * r - 1 - s) := by gcongr; norm_num
        calc
          (2 : ℝ) ^ (4 * r - 1) = (2 : ℝ) ^ s * (2 : ℝ) ^ (4 * r - 1 - s) := by
            rw [← pow_add, Nat.add_sub_cancel' hs_le]
          _ ≤ (2 : ℝ) ^ s * (3 : ℝ) ^ (4 * r - 1 - s) := by gcongr
      rw [pow_add]
      calc
        (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ (4 * r - 1)
            ≤ (2 : ℝ) ^ (3 * r) * ((2 : ℝ) ^ s * (3 : ℝ) ^ (4 * r - 1 - s)) := by gcongr
        _ = (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ s * (3 : ℝ) ^ (4 * r - 1 - s) := by ring
    have hbad1 : (2 : ℝ) ^ (7 * r - 1) < (3 : ℝ) ^ (4 * r - 1) * 2 := by
      have h1 : (3 : ℝ) ^ s * (3 : ℝ) ^ (4 * r - 1 - s) = (3 : ℝ) ^ (4 * r - 1) := by
        rw [← pow_add, Nat.add_sub_cancel' hs_le]
      have h2 : (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ (4 * r - 1) = (2 : ℝ) ^ (7 * r - 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        (2 : ℝ) ^ (7 * r - 1) = (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ (4 * r - 1) := h2.symm
        _ ≤ (2 : ℝ) ^ (3 * r + s) * (3 : ℝ) ^ (4 * r - 1 - s) := hs_lt
        _ < (3 : ℝ) ^ s * 2 * (3 : ℝ) ^ (4 * r - 1 - s) := by gcongr
        _ = (3 : ℝ) ^ (4 * r - 1) * 2 := by rw [← h1]; ring
    have hbad2 : (3 : ℝ) ^ (4 * r - 1) * 2 ≤ (2 : ℝ) ^ (7 * r - 1) := by
      have h128 : ((3 : ℝ) ^ 4) ^ (r - 1) * 54 ≤ ((2 : ℝ) ^ 7) ^ (r - 1) * 64 := by
        have hpow : ((3 : ℝ) ^ 4) ^ (r - 1) ≤ ((2 : ℝ) ^ 7) ^ (r - 1) := by gcongr; norm_num
        exact mul_le_mul hpow (by norm_num) (by positivity) (by positivity)
      have hr4 : 4 * r - 1 = 4 * (r - 1) + 3 := by omega
      have hr7 : 7 * r - 1 = 7 * (r - 1) + 6 := by omega
      rw [hr4, hr7, pow_add, pow_add, pow_mul, pow_mul]
      norm_num at h128 ⊢
      linarith
    linarith
  have ha_le : aP ≤ r + s := by omega
  have hf2_contra : (3 : ℝ) ^ (r + s) * 2 ≤ (8 / 3 : ℝ) ^ r * (6 : ℝ) ^ s := by
    have hpow_6 : (6 : ℝ) ^ s = (3 : ℝ) ^ s * (2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
    have hpow_8 : (8 / 3 : ℝ) ^ r = (2 : ℝ) ^ (3 * r) / (3 : ℝ) ^ r := by
      rw [div_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    rw [hpow_6, hpow_8, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : (3 : ℝ) ^ (2 * r) * 2 ≤ (2 : ℝ) ^ (3 * r + s) := by
      have h9_16 : (3 : ℝ) ^ (2 * r) ≤ (2 : ℝ) ^ (4 * r) := by
        rw [pow_mul, pow_mul]; gcongr; norm_num
      have h2s : (2 : ℝ) ^ (4 * r + 1) ≤ (2 : ℝ) ^ (3 * r + s) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ (4 * r) * 2 = (2 : ℝ) ^ (4 * r + 1) := by rw [pow_succ]
      nlinarith
    calc
      (3 : ℝ) ^ (r + s) * 2 * (3 : ℝ) ^ r = (3 : ℝ) ^ (2 * r) * 2 * (3 : ℝ) ^ s := by
        rw [pow_add, two_mul, pow_add]; ring
      _ ≤ (2 : ℝ) ^ (3 * r + s) * (3 : ℝ) ^ s := by gcongr
      _ = (2 : ℝ) ^ (3 * r) * ((3 : ℝ) ^ s * (2 : ℝ) ^ s) := by rw [pow_add]; ring
  have hpow_a : (3 : ℝ) ^ aP * 2 ≤ (3 : ℝ) ^ (r + s) * 2 := by gcongr; norm_num
  linarith

private lemma contra_vP_eq_zero_p5 {p aP dP δP d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha1 : 1 ≤ aP) (had : aP ≤ dP) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p) (hδP_d : δP ∣ d)
    {P : ℤ[X]} (hP_deg : P.natDegree = dP) (hPlc : P.leadingCoeff.natAbs = 1)
    (hP0_ne : P.eval 0 ≠ 0) (hevP_0_r : |((P.eval 0 : ℤ) : ℝ)| = (p : ℝ) ^ aP)
    (hevP_p_r : |((P.eval (p : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ aP * (δP : ℝ))
    (hsep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖) : False := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨r, s, hrs, hf2, hf1, _, _, hr0⟩ :=
    factor_root_product_bounds (by omega) hPlc hP0_ne hp hsep
      (by positivity) le_rfl (le_refl ((p : ℝ) ^ 2)) hsep
  rw [hP_deg] at hrs
  have hr1 : 1 ≤ r := by
    by_contra hr0_neg
    have h_lt := hr0 (by omega)
    rw [hevP_0_r] at h_lt
    have hs_ge : aP ≤ s := by omega
    have hpow_ge : (p : ℝ) ^ (2 * aP) ≤ ((p : ℝ) ^ 2) ^ s := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
    have hpow_gt : (p : ℝ) ^ aP < (p : ℝ) ^ (2 * aP) :=
      pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt) (by omega)
    linarith
  rw [hevP_p_r] at hf2
  rw [hevP_p_r, hevP_0_r] at hf1
  have hpr : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hδP_le_r : (δP : ℝ) ≤ (p : ℝ) - 1 := by
    have h : δP + 1 ≤ p := by have := Nat.le_of_dvd hd1 hδP_d; omega
    have h' : (δP : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h
    linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hsub_in : ((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ)) = (p : ℝ) ^ 2 - 1 := by field_simp
  have hsub_in2 : (p : ℝ) - 1 / (p : ℝ) = ((p : ℝ) ^ 2 - 1) / (p : ℝ) := by field_simp
  have hsub_out : ((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2 = ((p : ℝ) - 1) / (p : ℝ) := by
    field_simp
  have hsub_out2 : (p : ℝ) ^ 2 - (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by ring
  have hf1_s : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ s < (p : ℝ) ^ s * (δP : ℝ) := by
    rw [hsub_in, hsub_out] at hf1
    have h0 : ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s < (δP : ℝ) := by
      have : ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s * (p : ℝ) ^ aP <
          (δP : ℝ) * (p : ℝ) ^ aP := by linarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)] at h0
    linarith
  have hs1 : 1 ≤ s := by
    by_contra hs0
    have hsq : (p : ℝ) ^ 2 - 1 ≤ ((p : ℝ) ^ 2 - 1) ^ r :=
      le_self_pow₀ (by nlinarith) (by omega)
    have h0 : s = 0 := by omega
    subst h0
    simp only [pow_zero, mul_one, one_mul] at hf1_s
    nlinarith
  have hpow_s : ((p : ℝ) - 1) ^ s = ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ]
  have hf1' : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) < (p : ℝ) ^ s := by
    rw [hpow_s] at hf1_s
    have hle : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1) <
        (p : ℝ) ^ s * ((p : ℝ) - 1) := by
      calc
        ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1)
            = ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1)) := by ring
        _ < (p : ℝ) ^ s * (δP : ℝ) := hf1_s
        _ ≤ (p : ℝ) ^ s * ((p : ℝ) - 1) := by gcongr
    exact lt_of_mul_lt_mul_right hle (by linarith)
  have hf2' : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s <
      (p : ℝ) ^ (r + aP) := by
    rw [hsub_in2, hsub_out2, div_pow, mul_pow] at hf2
    have hmul_r : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s *
          ((p : ℝ) - 1) < (p : ℝ) ^ (r + aP) * ((p : ℝ) - 1) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hf2
      calc
        ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s * ((p : ℝ) - 1)
            = ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ s * (((p : ℝ) - 1) ^ (s - 1) *
                ((p : ℝ) - 1))) := by ring
        _ = ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ s * ((p : ℝ) - 1) ^ s) := by rw [← hpow_s]
        _ < (p : ℝ) ^ aP * (δP : ℝ) * (p : ℝ) ^ r := hf2
        _ ≤ (p : ℝ) ^ aP * ((p : ℝ) - 1) * (p : ℝ) ^ r := by gcongr
        _ = (p : ℝ) ^ (r + aP) * ((p : ℝ) - 1) := by rw [pow_add]; ring
    exact lt_of_mul_lt_mul_right hmul_r (by linarith)
  have hp2_nn : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
  have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hprod : ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) - 1) ^ (2 * (s - 1)) * (p : ℝ) ^ s <
      (p : ℝ) ^ (r + aP + s) := by
    have h1_nn : 0 ≤ ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) :=
      mul_nonneg (pow_nonneg hp2_nn r) (pow_nonneg hpm1_nn (s - 1))
    have h2_nn : 0 ≤ ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s :=
      mul_nonneg h1_nn (by positivity)
    calc
      ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) - 1) ^ (2 * (s - 1)) * (p : ℝ) ^ s
          = (((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1)) *
              (((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s) := by
            rw [two_mul r, two_mul (s - 1), pow_add, pow_add]; ring
      _ < (p : ℝ) ^ s * (p : ℝ) ^ (r + aP) := mul_lt_mul'' hf1' hf2' h1_nn h2_nn
      _ = (p : ℝ) ^ (r + aP + s) := by rw [← pow_add]; congr 1; omega
  have hp2_sq : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ 2 - 1) ^ 2 := by nlinarith
  have hpm1_sq : (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hlhs_ge : (p : ℝ) ^ (3 * r + (s - 1) + s) ≤
      ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) - 1) ^ (2 * (s - 1)) * (p : ℝ) ^ s := by
    have h1 : (p : ℝ) ^ (3 * r) ≤ ((p : ℝ) ^ 2 - 1) ^ (2 * r) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hp2_sq r
    have h2 : (p : ℝ) ^ (s - 1) ≤ ((p : ℝ) - 1) ^ (2 * (s - 1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hpm1_sq (s - 1)
    have h12 : (p : ℝ) ^ (3 * r) * (p : ℝ) ^ (s - 1) ≤
        ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) - 1) ^ (2 * (s - 1)) :=
      mul_le_mul h1 h2 (by positivity) (pow_nonneg hp2_nn (2 * r))
    rw [pow_add, pow_add]
    exact mul_le_mul_of_nonneg_right h12 (by positivity)
  have hbad : (p : ℝ) ^ (3 * r + (s - 1) + s) < (p : ℝ) ^ (r + aP + s) := hlhs_ge.trans_lt hprod
  have hexp_lt : 3 * r + (s - 1) + s < r + aP + s :=
    (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hbad
  omega

private lemma contra_vP_eq_zero_p2 {ℓ j m k d aP dP : ℕ} {ε : ℤ} (hp : Nat.Prime 2)
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) (ha1 : 1 ≤ aP) (haℓ : aP < ℓ) (had : aP ≤ dP)
    {P hP hQ : ℤ[X]} (hP_deg : P.natDegree = dP) (hhP_deg : hP.natDegree = dP)
    (hPlc : P.leadingCoeff.natAbs = 1) (hP0_ne : P.eval 0 ≠ 0)
    (hP0 : (P.eval 0).natAbs = 2 ^ aP) (hPp : (P.eval (2 : ℤ)).natAbs = 2 ^ aP)
    (hcomp : P.comp (C (2 : ℤ) * X) = C ((2 : ℤ) ^ aP) * hP)
    (hhPQ : hP * hQ = example2ScaledPoly 2 ℓ j m k d ε)
    (hhP0 : (hP.coeff 0).natAbs = 1) (hgt : ∀ i, aP < i → (2 : ℤ) ∣ hP.coeff i)
    (hfa : ¬ (2 : ℤ) ∣ hP.coeff aP)
    (hsep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < 1 / (2 : ℝ) ∨ (2 : ℝ) ^ 2 < ‖θ‖)
    (hsepF : ∀ θ : ℂ, aeval θ P = 0 → aeval θ (example2Poly 2 ℓ j m k d ε) = 0) : False := by
  have hevP_p_r : |((P.eval ((2 : ℕ) : ℤ) : ℤ) : ℝ)| = (2 : ℝ) ^ aP := by
    rw [abs_intCast_eq_natAbs, show ((2 : ℕ) : ℤ) = 2 from rfl, hPp]; push_cast; rfl
  have hevP_0_r : |((P.eval 0 : ℤ) : ℝ)| = (2 : ℝ) ^ aP := by
    rw [abs_intCast_eq_natAbs, hP0]; push_cast; rfl
  by_cases hcond : m ≤ 2 * j ∨ 3 * (m - j) ≤ k - j - 1
  · have hc_out_sep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < (1 / 2 : ℝ) ∨ (8 : ℝ) < ‖θ‖ := by
      intro θ hθ
      rcases hsep θ hθ with hin | hout
      · exact Or.inl hin
      · right
        have hθF := hsepF θ hθ
        rcases hcond with hm2j | hk3
        · have hgt4 :=
            norm_gt_p_pow_four_of_le_two_mul_j hp hℓ hj (by omega) hk hd1 hε hm2j hθF hout
          norm_num at hgt4; linarith
        · have hout' : (4 : ℝ) < ‖θ‖ := by norm_num at hout ⊢; exact hout
          exact norm_gt_eight_of_p_two hℓ hj (by omega) hk hd1 hε hk3 hθF hout'
    obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
      factor_root_product_bounds (by omega) hPlc hP0_ne hp hsep
        (by norm_num) le_rfl (by norm_num) hc_out_sep
    rw [hevP_p_r] at hf2
    rw [hevP_p_r, hevP_0_r] at hf1
    norm_num at hf1 hf2
    have hf1' : (3 : ℝ) ^ (r + s) < (4 : ℝ) ^ s := by
      have h3 : (3 : ℝ) ^ r * (3 / 4 : ℝ) ^ s < 1 := hf1
      rw [div_pow, mul_div_assoc', div_lt_one (by positivity)] at h3
      rw [pow_add]; exact h3
    have hf2' : (3 : ℝ) ^ (r + s) < (4 : ℝ) ^ r := by
      have ha_le : (2 : ℝ) ^ aP ≤ (2 : ℝ) ^ (r + s) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : (3 / 2 : ℝ) ^ r * (6 : ℝ) ^ s < (2 : ℝ) ^ (r + s) := by linarith
      rw [div_pow, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)] at hmul
      have hlhs : (3 : ℝ) ^ (r + s) * (2 : ℝ) ^ s =
          (3 : ℝ) ^ r * ((3 : ℝ) ^ s * (2 : ℝ) ^ s) := by rw [pow_add]; ring
      have hrhs : (2 : ℝ) ^ (r + s) * (2 : ℝ) ^ r = (4 : ℝ) ^ r * (2 : ℝ) ^ s := by
        rw [pow_add, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, two_mul, pow_add]; ring
      rw [← hlhs, hrhs] at hmul
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have hprod : ((3 : ℝ) ^ (r + s)) ^ 2 < (4 : ℝ) ^ (r + s) := by
      calc
        ((3 : ℝ) ^ (r + s)) ^ 2 = (3 : ℝ) ^ (r + s) * (3 : ℝ) ^ (r + s) := by ring
        _ < (4 : ℝ) ^ s * (4 : ℝ) ^ r := mul_lt_mul'' hf1' hf2' (by positivity) (by positivity)
        _ = (4 : ℝ) ^ (r + s) := by rw [← pow_add, add_comm]
    have hbad : (4 : ℝ) ^ (r + s) ≤ ((3 : ℝ) ^ (r + s)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 3 ^ 2) (r + s)
    linarith
  · push Not at hcond
    obtain ⟨h2j, hk_lt⟩ := hcond
    have hc_in_sep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < (1 / 8 : ℝ) ∨ (4 : ℝ) < ‖θ‖ := by
      intro θ hθ
      rcases hsep θ hθ with hin | hout
      · left
        exact norm_lt_one_eighth_of_p_two hℓ hj (by omega) hk hd1 hε h2j hk_lt (hsepF θ hθ) hin
      · right; norm_num at hout ⊢; exact hout
    obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
      factor_root_product_bounds (by omega) hPlc hP0_ne hp hsep
        (by norm_num) (by norm_num) (by norm_num) hc_in_sep
    rw [hevP_p_r] at hf2
    rw [hevP_p_r, hevP_0_r] at hf1
    norm_num at hf1 hf2
    have hf2_4 : ((15 / 8 : ℝ) ^ 4) ^ r * ((2 : ℝ) ^ 4) ^ s < (2 : ℝ) ^ (4 * aP) := by
      have hpow4 := pow_lt_pow_left₀ hf2 (by positivity) (by decide : 4 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 4, pow_mul, mul_comm s 4,
        pow_mul] at hpow4
      rw [mul_comm 4 aP]; exact hpow4
    have h3d : 3 * dP < 4 * aP := by
      have h15 : (2 : ℝ) ^ 3 ≤ (15 / 8 : ℝ) ^ 4 := by norm_num
      have h16 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 4 := by norm_num
      have hlhs_lt : (2 : ℝ) ^ (3 * dP) < (2 : ℝ) ^ (4 * aP) := by
        calc
          (2 : ℝ) ^ (3 * dP) = ((2 : ℝ) ^ 3) ^ r * ((2 : ℝ) ^ 3) ^ s := by
            rw [← hP_deg, ← hrs, mul_add, pow_add, pow_mul, pow_mul]
          _ ≤ ((15 / 8 : ℝ) ^ 4) ^ r * ((2 : ℝ) ^ 4) ^ s := by gcongr
          _ < (2 : ℝ) ^ (4 * aP) := hf2_4
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlhs_lt
    have hf1' : 15 ^ r < 2 ^ s := by
      have h0 : (15 : ℝ) ^ r * (1 / 2 : ℝ) ^ s < 1 := hf1
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)] at h0
      exact_mod_cast h0
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      subst hr_eq
      have h2s : (2 : ℝ) ^ (4 * s) < (2 : ℝ) ^ (4 * aP) := by
        rw [pow_mul]; simpa using hf2_4
      have : 4 * s < 4 * aP := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2s
      omega
    have hℓ_4 : 4 ≤ ℓ := by
      by_cases hr_eq1 : r = 1
      · subst hr_eq1
        have hs4 : 4 ≤ s := by
          by_contra hlt4
          have hpow : 2 ^ s ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          have h15_lt : 15 < 2 ^ s := by simpa using hf1'
          linarith
        omega
      · have hr2 : 2 ≤ r := by omega
        have hpow3 : 2 ^ (3 * r) < 2 ^ s := by
          have h815 : 8 ^ r ≤ 15 ^ r := Nat.pow_le_pow_left (by decide) r
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul] at h815
          linarith
        have h3rs : 3 * r < s := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow3
        omega
    have hM_lb : 4 * ℓ + 3 ≤ m - ℓ := by omega
    exact contradiction_resultant_p_two (M := m - ℓ) (vP := 0) (dP := dP)
      hℓ_4 hj (by omega) hk (by omega) le_rfl hM_lb ha1 haℓ had
      h3d (by omega) hPlc hhP0 hhP_deg hcomp hhPQ hgt hfa (by simpa using hPp) hc_in_sep

lemma contra_vP_eq_zero {p ℓ j m k d aP dP δP : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1) (ha1 : 1 ≤ aP) (haℓ : aP < ℓ)
    (had : aP ≤ dP) (hδP_d : δP ∣ d) (hδP1 : 1 ≤ δP)
    {P hP hQ : ℤ[X]} (hP_deg : P.natDegree = dP) (hhP_deg : hP.natDegree = dP)
    (hPlc : P.leadingCoeff.natAbs = 1) (hP0_ne : P.eval 0 ≠ 0)
    (hP0 : (P.eval 0).natAbs = p ^ aP) (hPp : (P.eval (p : ℤ)).natAbs = p ^ aP * δP)
    (hcomp : P.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ aP) * hP)
    (hhPQ : hP * hQ = example2ScaledPoly p ℓ j m k d ε)
    (hhP0 : (hP.coeff 0).natAbs = 1) (hgt : ∀ i, aP < i → (p : ℤ) ∣ hP.coeff i)
    (hfa : ¬ (p : ℤ) ∣ hP.coeff aP)
    (hsep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖)
    (hsepF : ∀ θ : ℂ, aeval θ P = 0 → aeval θ (example2Poly p ℓ j m k d ε) = 0) :
    False := by
  have hevP_p_r : |((P.eval (p : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ aP * (δP : ℝ) := by
    rw [abs_intCast_eq_natAbs, hPp]; push_cast; rfl
  have hevP_0_r : |((P.eval 0 : ℤ) : ℝ)| = (p : ℝ) ^ aP := by
    rw [abs_intCast_eq_natAbs, hP0]; push_cast; rfl
  by_cases hp3 : p = 3
  · subst hp3
    exact contra_vP_eq_zero_p3 hp ha1 had hd1 hδP_d hpd hP_deg hPlc hP0_ne hevP_0_r
      (by simpa using hevP_p_r) hsep
  · by_cases hp5 : 5 ≤ p
    · exact contra_vP_eq_zero_p5 hp hp5 ha1 had hd1 hpd hδP_d hP_deg hPlc hP0_ne hevP_0_r
        hevP_p_r hsep
    · have hp2_eq : p = 2 := by
        have := hp.two_le
        have hne4 : p ≠ 4 := fun h ↦ by
          have : ¬ Nat.Prime 4 := by decide
          exact this (h ▸ hp)
        omega
      subst hp2_eq
      have hd1_eq : d = 1 := by omega
      subst hd1_eq
      have hδP_1 : δP = 1 := Nat.eq_one_of_dvd_one hδP_d
      subst hδP_1
      exact contra_vP_eq_zero_p2 hp hℓ hj hm hk (by decide) hε ha1 haℓ had hP_deg hhP_deg
        hPlc hP0_ne hP0 (by simpa using hPp) hcomp hhPQ hhP0 hgt hfa hsep hsepF

private lemma contra_vQ_eq_zero_ge {p aQ δQ s r : ℕ} {c_out : ℝ} (hp : p.Prime)
    (hδQ_le : δQ ≤ p - 1) (hs_pos : 1 ≤ s)
    (hpsq_c : (p : ℝ) ^ 2 ≤ c_out)
    (hf2 : ((p : ℝ) - 1 / (p : ℝ)) ^ r * (c_out - (p : ℝ)) ^ s < (p : ℝ) ^ aQ * (δQ : ℝ))
    (hs_lt : s < aQ → False) : False := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hf2_p2 : ((p : ℝ) - 1 / (p : ℝ)) ^ r * ((p : ℝ) ^ 2 - (p : ℝ)) ^ s <
      (p : ℝ) ^ aQ * (δQ : ℝ) := by
    have hpos_in : 0 ≤ (p : ℝ) - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ (p : ℝ) := by rw [div_le_iff₀ hp_pos]; nlinarith
      linarith
    have hpow_le : ((p : ℝ) ^ 2 - (p : ℝ)) ^ s ≤ (c_out - (p : ℝ)) ^ s :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) s
    exact (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hpos_in r)).trans_lt hf2
  have hr_ge1 : (1 : ℝ) ≤ ((p : ℝ) - 1 / (p : ℝ)) ^ r := by
    have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
    exact one_le_pow₀ (by linarith)
  have hpow_s : ((p : ℝ) - 1) ^ s = ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ]
  have hpm1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hpm1_pow : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ (s - 1) := one_le_pow₀ hpm1_ge1
  have hp2_nat : 2 ≤ p := hp.two_le
  have hδ_r : (δQ : ℝ) ≤ (p : ℝ) - 1 := by
    have h : δQ + 1 ≤ p := by omega
    have h' : (δQ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h
    linarith
  have hsq_eq : ((p : ℝ) ^ 2 - (p : ℝ)) ^ s =
      (p : ℝ) ^ s * (((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1)) := by
    rw [← hpow_s, ← mul_pow]; congr 1; ring
  have hps_lt : (p : ℝ) ^ s * ((p : ℝ) - 1) < (p : ℝ) ^ aQ * ((p : ℝ) - 1) := by
    have hlhs_le : (p : ℝ) ^ s * ((p : ℝ) - 1) ≤
        ((p : ℝ) - 1 / (p : ℝ)) ^ r * ((p : ℝ) ^ 2 - (p : ℝ)) ^ s := by
      rw [hsq_eq]
      calc
        (p : ℝ) ^ s * ((p : ℝ) - 1) = 1 * ((p : ℝ) ^ s * (1 * ((p : ℝ) - 1))) := by ring
        _ ≤ ((p : ℝ) - 1 / (p : ℝ)) ^ r *
              ((p : ℝ) ^ s * (((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1))) := by gcongr
    have hrhs_le : (p : ℝ) ^ aQ * (δQ : ℝ) ≤ (p : ℝ) ^ aQ * ((p : ℝ) - 1) := by gcongr
    exact (hlhs_le.trans_lt hf2_p2).trans_le hrhs_le
  have hs_lt_aQ : s < aQ :=
    (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp
      (lt_of_mul_lt_mul_right hps_lt (by linarith))
  exact hs_lt hs_lt_aQ

private lemma contra_vQ_eq_zero_lt {p ℓ j m k d aQ δQ s r : ℕ} {c_out : ℝ} (hp : p.Prime)
    (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d) (hδ_lt : δQ < p) (haQ_le : aQ + 1 ≤ ℓ)
    (hms_mj : m - j ≤ s) (hm_lt : m < 2 * ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m)
    (_hpsq_c : (p : ℝ) ^ 2 ≤ c_out)
    (hpow_cout : c_out ^ (m - j) = (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ))
    (hhalf_c : c_out / 2 ≤ c_out - (p : ℝ))
    (hf2 : ((p : ℝ) - 1 / (p : ℝ)) ^ r * (c_out - (p : ℝ)) ^ s < (p : ℝ) ^ aQ * (δQ : ℝ)) :
    False := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hr_ge1 : (1 : ℝ) ≤ ((p : ℝ) - 1 / (p : ℝ)) ^ r := by
    have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
    exact one_le_pow₀ (by linarith)
  have hhalf_ge1 : (1 : ℝ) ≤ c_out / 2 := by
    have : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    linarith
  have hmj_le_c : (c_out / 2) ^ (m - j) ≤ (c_out - (p : ℝ)) ^ s := by
    calc
      (c_out / 2) ^ (m - j) ≤ (c_out / 2) ^ s := pow_le_pow_right₀ hhalf_ge1 hms_mj
      _ ≤ (c_out - (p : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hhalf_c s
  have hlhs_lt : (c_out / 2) ^ (m - j) < (p : ℝ) ^ ℓ := by
    have hδ_lt_r : (δQ : ℝ) < (p : ℝ) := by exact_mod_cast hδ_lt
    have hcp_nn : 0 ≤ (c_out - (p : ℝ)) ^ s := pow_nonneg (by linarith) s
    calc
      (c_out / 2) ^ (m - j) ≤ 1 * (c_out - (p : ℝ)) ^ s := by linarith
      _ ≤ ((p : ℝ) - 1 / (p : ℝ)) ^ r * (c_out - (p : ℝ)) ^ s := by gcongr
      _ < (p : ℝ) ^ aQ * (δQ : ℝ) := hf2
      _ < (p : ℝ) ^ aQ * (p : ℝ) := by gcongr
      _ = (p : ℝ) ^ (aQ + 1) := (pow_succ (p : ℝ) aQ).symm
      _ ≤ (p : ℝ) ^ ℓ := pow_le_pow_right₀ (by linarith) haQ_le
  have hpow_ge : (p : ℝ) ^ (2 * m + ℓ + 1) ≤ (c_out / 2) ^ (m - j) := by
    have hnat : 2 ^ (m - j + 1) ≤ p ^ (ℓ - 1) := by
      calc
        2 ^ (m - j + 1) ≤ p ^ (m - j + 1) := Nat.pow_le_pow_left hp2 _
        _ ≤ p ^ (ℓ - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hnum_nat : p ^ (2 * m + 2 * ℓ) ≤ p ^ (k - j) * d := by
      calc
        p ^ (2 * m + 2 * ℓ) ≤ p ^ (k - j) := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ p ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
    have h2r : (2 : ℝ) ^ (m - j + 1) ≤ (p : ℝ) ^ (ℓ - 1) := by exact_mod_cast hnat
    have hnumr : (p : ℝ) ^ (2 * m + 2 * ℓ) ≤ (p : ℝ) ^ (k - j) * (d : ℝ) := by
      exact_mod_cast hnum_nat
    rw [div_pow, hpow_cout, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (by norm_num : (0 : ℝ) < 2)
    calc
      (p : ℝ) ^ (2 * m + ℓ + 1) * (2 : ℝ) ^ (m - j) * 2
          = (p : ℝ) ^ (2 * m + ℓ + 1) * (2 : ℝ) ^ (m - j + 1) := by rw [pow_succ]; ring
      _ ≤ (p : ℝ) ^ (2 * m + ℓ + 1) * (p : ℝ) ^ (ℓ - 1) := by gcongr
      _ = (p : ℝ) ^ (2 * m + 2 * ℓ) := by rw [← pow_add]; congr 1; omega
      _ ≤ (p : ℝ) ^ (k - j) * (d : ℝ) := hnumr
      _ = (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) * 2 := by ring
  have hlt_pow : (p : ℝ) ^ (2 * m + ℓ + 1) < (p : ℝ) ^ ℓ := hpow_ge.trans_lt hlhs_lt
  have : 2 * m + ℓ + 1 < ℓ := (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hlt_pow
  omega

lemma contra_vQ_eq_zero {p ℓ j m k d aP aQ δQ : ℕ} {ε : ℤ} {Q : ℤ[X]} (hp : p.Prime)
    (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1) (haP1 : 1 ≤ aP) (haQ1 : 1 ≤ aQ) (ha_sum : aP + aQ = ℓ)
    (_haQ_deg : aQ ≤ Q.natDegree) (hδQ_d : δQ ∣ d) (_hδQ1 : 1 ≤ δQ)
    (hQ_deg : 0 < Q.natDegree) (hQlc : Q.leadingCoeff.natAbs = 1)
    (hQ0_ne : Q.eval 0 ≠ 0) (hQ0 : (Q.eval 0).natAbs = p ^ (m - aP))
    (hQp : (Q.eval (p : ℤ)).natAbs = p ^ aQ * δQ)
    (hsep : ∀ θ : ℂ, aeval θ Q = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖)
    (hsepF : ∀ θ : ℂ, aeval θ Q = 0 → aeval θ (example2Poly p ℓ j m k d ε) = 0) :
    False := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hδQ_le : δQ ≤ p - 1 := (Nat.le_of_dvd hd1 hδQ_d).trans (by omega)
  have hevQ_p_r : |((Q.eval (p : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ aQ * (δQ : ℝ) := by
    rw [abs_intCast_eq_natAbs, hQp]; push_cast; rfl
  have hevQ_0_r : |((Q.eval 0 : ℤ) : ℝ)| = (p : ℝ) ^ (m - aP) := by
    rw [abs_intCast_eq_natAbs, hQ0]; push_cast; rfl
  set c_out : ℝ := ((1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ)) ^ (((m - j : ℕ) : ℝ)⁻¹)
  obtain ⟨hpsq_c, hpow_cout, hhalf_c⟩ := c_out_real_properties hp hℓ hj hm hk hd1
  have hc_out_sep : ∀ θ : ℂ, aeval θ Q = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ c_out < ‖θ‖ := by
    intro θ hθ
    rcases hsep θ hθ with hin | hout
    · exact Or.inl hin
    · right
      have hgt := norm_pow_outer_gt_example2Poly hp (by omega) hj (by omega) hk hd1 hε
        (hsepF θ hθ) hout
      rw [← hpow_cout] at hgt
      by_contra hle
      push Not at hle
      have hc0 : 0 ≤ c_out := (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2).trans hpsq_c
      have hpow_le : ‖θ‖ ^ (m - j) ≤ c_out ^ (m - j) := pow_le_pow_left₀ (norm_nonneg _) hle _
      linarith
  obtain ⟨r, s, hrs, hf2, hf1, _, hs1, _⟩ :=
    factor_root_product_bounds hQ_deg hQlc hQ0_ne hp hsep
      (by positivity) le_rfl hpsq_c hc_out_sep
  have hQ0_gt1 : 1 < (Q.eval 0).natAbs := by rw [hQ0]; exact one_lt_pow₀ (by omega) (by omega)
  have hs_pos : 1 ≤ s := hs1 hQ0_gt1
  rw [hevQ_p_r] at hf2
  rw [hevQ_p_r, hevQ_0_r] at hf1
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hc_pos : 0 < c_out := (by positivity : (0 : ℝ) < (p : ℝ) ^ 2).trans_le hpsq_c
  have hmono : ((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2 ≤ (c_out - (p : ℝ)) / c_out := by
    have h1 : ((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2 = 1 - (p : ℝ) / (p : ℝ) ^ 2 := by field_simp
    have h2 : (c_out - (p : ℝ)) / c_out = 1 - (p : ℝ) / c_out := by field_simp
    rw [h1, h2]
    have hdiv : (p : ℝ) / c_out ≤ (p : ℝ) / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hp_pos.le (by positivity) hpsq_c
    linarith
  have hf1_base :
      (((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ))) ^ r *
          (((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2) ^ s * (p : ℝ) ^ (m - aP) <
        (p : ℝ) ^ aQ * (δQ : ℝ) := by
    have hpos_in : 0 ≤ ((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ)) := by
      have : 1 / (p : ℝ) ≤ (p : ℝ) := by rw [div_le_iff₀ hp_pos]; nlinarith
      exact div_nonneg (by linarith) (by positivity)
    have hpos_out : 0 ≤ ((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
      have : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      exact div_nonneg (by linarith) (by positivity)
    have hpow_le : (((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2) ^ s ≤
        ((c_out - (p : ℝ)) / c_out) ^ s := pow_le_pow_left₀ hpos_out hmono s
    have hle : (((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ))) ^ r *
          (((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2) ^ s * (p : ℝ) ^ (m - aP) ≤
        (((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ))) ^ r *
          ((c_out - (p : ℝ)) / c_out) ^ s * (p : ℝ) ^ (m - aP) := by gcongr
    exact hle.trans_lt hf1
  have hsub_in : ((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ)) = (p : ℝ) ^ 2 - 1 := by field_simp
  have hsub_out : ((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2 = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
  have hm_aP_eq : m - aP = aQ + (m - ℓ) := by omega
  have hf1_simp : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ s * (p : ℝ) ^ (m - ℓ) <
      (p : ℝ) ^ s * (δQ : ℝ) := by
    rw [hsub_in, hsub_out, hm_aP_eq, pow_add] at hf1_base
    have h1 : ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s * (p : ℝ) ^ (m - ℓ) *
          (p : ℝ) ^ aQ < (δQ : ℝ) * (p : ℝ) ^ aQ := by linarith
    have h2 : ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s * (p : ℝ) ^ (m - ℓ) <
        (δQ : ℝ) := lt_of_mul_lt_mul_right h1 (by positivity)
    rw [div_pow] at h2
    have h3 : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ s * (p : ℝ) ^ (m - ℓ) / (p : ℝ) ^ s <
        (δQ : ℝ) := by convert h2 using 1; ring
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  have hm_s : m - ℓ < s := by
    have hr_ge1 : (1 : ℝ) ≤ ((p : ℝ) ^ 2 - 1) ^ r := one_le_pow₀ (by nlinarith)
    have hpow_s : ((p : ℝ) - 1) ^ s = ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ]
    have hpm1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hpm1_pow : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ (s - 1) := one_le_pow₀ hpm1_ge1
    have hδ_r : (δQ : ℝ) ≤ (p : ℝ) - 1 := by
      have h : δQ + 1 ≤ p := by omega
      have h' : (δQ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h
      linarith
    have h1 : (p : ℝ) ^ (m - ℓ) * ((p : ℝ) - 1) < (p : ℝ) ^ s * ((p : ℝ) - 1) := by
      calc
        (p : ℝ) ^ (m - ℓ) * ((p : ℝ) - 1) = 1 * (1 * ((p : ℝ) - 1)) * (p : ℝ) ^ (m - ℓ) := by ring
        _ ≤ ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1)) *
              (p : ℝ) ^ (m - ℓ) := by gcongr
        _ = ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) - 1) ^ s * (p : ℝ) ^ (m - ℓ) := by rw [hpow_s]
        _ < (p : ℝ) ^ s * (δQ : ℝ) := hf1_simp
        _ ≤ (p : ℝ) ^ s * ((p : ℝ) - 1) := by gcongr
    have h2 : (p : ℝ) ^ (m - ℓ) < (p : ℝ) ^ s := lt_of_mul_lt_mul_right h1 (by linarith)
    exact (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp h2
  by_cases hm2ℓ : 2 * ℓ ≤ m
  · exact contra_vQ_eq_zero_ge hp hδQ_le hs_pos hpsq_c hf2 (fun hs ↦ by omega)
  · exact contra_vQ_eq_zero_lt hp hk hd1 (by omega) (by omega) (by omega) (by omega) hj hm hpsq_c
      hpow_cout hhalf_c hf2

/-! ### Case 3b: Ostrowski weight lower bound (`E + 1 ≤ m - ℓ`) -/

lemma ostrowski_bound_of_E_add_one_le {p ℓ j m k d aP aQ vP vQ δP δQ E aX vX : ℕ}
    {ε : ℤ} (hp : p.Prime) (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m)
    (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1)
    (hE_def : E = padicValNat p (ℓ * (ℓ - 1) / 2)) (hmE : E + 1 ≤ m - ℓ)
    (hE1 : 1 ≤ E) (hval_ell : padicValNat p ℓ = if p = 2 then E + 1 else E)
    (hpE_le : p ^ E ≤ ℓ) (hv_sum : vP + vQ = k - ℓ) (hvX_le : vX ≤ E)
    {hP hQ : ℤ[X]} (hmul : hP * hQ = example2ScaledPoly p ℓ j m k d ε)
    (ha_sum : aP + aQ = ℓ)
    (hP_gt : ∀ i, aP < i → (p : ℤ) ∣ hP.coeff i) (hQ_gt : ∀ i, aQ < i → (p : ℤ) ∣ hQ.coeff i)
    (hP_fa : ¬ (p : ℤ) ∣ hP.coeff aP) (hQ_fa : ¬ (p : ℤ) ∣ hQ.coeff aQ)
    (hhP1 : (hP.eval 1).natAbs = p ^ vP * δP) (hhQ1 : (hQ.eval 1).natAbs = p ^ vQ * δQ)
    (hδP1 : 1 ≤ δP) (hδQ1 : 1 ≤ δQ) (hndP : ¬ p ∣ δP) (hndQ : ¬ p ∣ δQ)
    (hX_choice : (aX = aP ∧ vX = vP) ∨ (aX = aQ ∧ vX = vQ))
    (hH2_deriv_ndvd : ¬ (p : ℤ) ^ (E + 1) ∣ (example2ScaledPoly p ℓ j m k d ε).derivative.eval 1) :
    (p = 2 → 2 * vX ≤ aX) ∧ (p = 3 → 6 * vX ≤ aX + 5) ∧ (5 ≤ p → (p - 2) * vX ≤ aX) := by
  have : Fact p.Prime := ⟨hp⟩
  set H := example2ScaledPoly p ℓ j m k d ε
  set G := H.comp (X + 1)
  have h2E_lt : 2 * E < k - ℓ := by
    have hp2 : 2 ≤ p := hp.two_le
    have hE_lt : E < ℓ := by
      have : E < 2 ^ E := by
        have := two_mul_le_two_pow' E
        omega
      calc
        E < 2 ^ E := this
        _ ≤ p ^ E := Nat.pow_le_pow_left hp2 E
        _ ≤ ℓ := hpE_le
    omega
  have hA_eq : padicValNat p ℓ = if p = 2 then E + 1 else E := hval_ell
  have hH_decomp : H = C ((p : ℤ) ^ (m - ℓ)) * (1 - X ^ m) +
      ((∑ i ∈ Finset.Ico 1 ℓ, X ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ) +
      C ((p : ℤ) ^ (k - ℓ)) * (C (ε * (d : ℤ)) * X ^ j) := by
    dsimp [H]
    rw [example2ScaledPoly_eq]
    rw [show C (ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ)) = C ((p : ℤ) ^ (k - ℓ)) * C (ε * (d : ℤ)) by
      rw [← map_mul]; congr 1; ring]
    ring
  have hG_coeff_zero : G.coeff 0 = ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) := by
    dsimp [G, H]
    rw [example2ScaledPoly_eq]
    rw [coeff_zero_eq_eval_zero, eval_comp]
    have hx1 : (X + 1 : ℤ[X]).eval 0 = 1 := by simp
    rw [hx1]
    simp only [eval_sub, eval_add, eval_C, eval_pow, eval_X, eval_mul, one_pow, mul_one]
    have hsum1 : (∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i).eval 1 = (ℓ : ℤ) - 1 := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [Finset.sum_const, Nat.cast_sub (by omega : 1 ≤ ℓ)]
    rw [hsum1]
    ring
  have hG_coeff_gt : ∀ t, ℓ < t → (p : ℤ) ^ (m - ℓ) ∣ G.coeff t := by
    intro t ht
    have hPℓ_deg : ((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) -
        C ((ℓ : ℤ) - 1) * X ^ ℓ).natDegree ≤ ℓ := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        exact (natDegree_X_pow_le i).trans hi.2.le
      · exact (natDegree_C_mul_X_pow_le _ _).trans le_rfl
    have hPℓ_comp0 : (((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) -
        C ((ℓ : ℤ) - 1) * X ^ ℓ).comp (X + 1)).coeff t = 0 :=
      coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_comp_le.trans_lt (by
        have h1 : ((X : ℤ[X]) + 1).natDegree ≤ 1 := by compute_degree!
        nlinarith))
    have hG_eq : G = C ((p : ℤ) ^ (m - ℓ)) * ((1 - (X : ℤ[X]) ^ m).comp (X + 1)) +
        (((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ).comp (X + 1)) +
        C ((p : ℤ) ^ (k - ℓ)) * (C (ε * (d : ℤ)) * ((X : ℤ[X]) ^ j).comp (X + 1)) := by
      dsimp [G]
      rw [hH_decomp, add_comp, add_comp, mul_comp, C_comp, mul_comp, C_comp, mul_comp, C_comp]
    rw [hG_eq, coeff_add, coeff_add, hPℓ_comp0, add_zero, coeff_C_mul, coeff_C_mul]
    have hmk : m - ℓ ≤ k - ℓ := by omega
    exact dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hmk) _)
  have hG_coeff_mid : ∀ t, 1 ≤ t → t ≤ ℓ →
      (p : ℤ) ^ (padicValNat p ℓ - padicValNat p (t * (t + 1))) ∣ G.coeff t := by
    intro t ht1 htℓ
    have hpow_ex2 := pow_sub_dvd_ex2_coeff hp (by omega) ht1 (ℓ := ℓ)
    have hG_eq : G = C ((p : ℤ) ^ (m - ℓ)) * ((1 - (X : ℤ[X]) ^ m).comp (X + 1)) +
        (((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ).comp (X + 1)) +
        C ((p : ℤ) ^ (k - ℓ)) * (C (ε * (d : ℤ)) * ((X : ℤ[X]) ^ j).comp (X + 1)) := by
      dsimp [G]
      rw [hH_decomp, add_comp, add_comp, mul_comp, C_comp, mul_comp, C_comp, mul_comp, C_comp]
    have hexp_le_m : padicValNat p ℓ - padicValNat p (t * (t + 1)) ≤ m - ℓ := by
      have : padicValNat p ℓ ≤ E + 1 := by rw [hA_eq]; split_ifs <;> omega
      omega
    have hexp_le_k : padicValNat p ℓ - padicValNat p (t * (t + 1)) ≤ k - ℓ := by omega
    rw [hG_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
    refine dvd_add (dvd_add ?_ hpow_ex2) ?_
    · exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp_le_m) _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp_le_k) _
  have hG_c0_val : padicValInt p (G.coeff 0) = k - ℓ := by
    rw [hG_coeff_zero]
    have hnot_pd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
    have hnat : (ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ)).natAbs = p ^ (k - ℓ) * d :=
      natAbs_eps_mul_pow_mul hε p (k - ℓ) d
    exact padicValInt_eq_of_natAbs_eq_pow_mul hp hnot_pd hd1 hnat
  have hG_c1_val : padicValInt p (G.coeff 1) = E := by
    have hc1 : G.coeff 1 = H.derivative.eval 1 := by
      have hG_der : G.derivative.coeff 0 = G.coeff 1 := by
        rw [Polynomial.coeff_derivative]; simp
      rw [← hG_der, Polynomial.coeff_zero_eq_eval_zero]
      dsimp [G]
      rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
      simp
    rw [hc1]
    have hG1_ne : H.derivative.eval 1 ≠ 0 := by
      intro h0
      exact hH2_deriv_ndvd (h0 ▸ dvd_zero _)
    have hpE_dvd : (p : ℤ) ^ E ∣ H.derivative.eval 1 := by
      dsimp [H]
      rw [eval_one_derivative_H2 (by omega) ε]
      have h1 : (p : ℤ) ^ E ∣ ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
        rw [← Nat.cast_pow, Int.ofNat_dvd, hE_def, Nat.padicValNat_def]
        exact pow_multiplicity_dvd _ _
      have h2 : (p : ℤ) ^ E ∣ ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) := by
        have hkE : E ≤ k - ℓ := by omega
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hkE) ε) _) _
      have h3 : (p : ℤ) ^ E ∣ (p : ℤ) ^ (m - ℓ) * (m : ℤ) :=
        dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : E ≤ m - ℓ)) _
      exact dvd_sub (dvd_add (dvd_neg.mpr h1) h2) h3
    have hge : E ≤ padicValInt p (H.derivative.eval 1) :=
      ((padicValInt_dvd_iff E _).mp hpE_dvd).resolve_left hG1_ne
    have hlt : padicValInt p (H.derivative.eval 1) < E + 1 := by
      by_contra hge1
      push Not at hge1
      exact hH2_deriv_ndvd ((padicValInt_dvd_iff (E + 1) _).mpr (Or.inr hge1))
    omega
  have hG_wt_lb : ∀ {a b target : ℕ}, target ≤ a * (k - ℓ) → target ≤ a * (m - ℓ) →
      (∀ t, 1 ≤ t → t ≤ ℓ →
        target ≤ a * (padicValNat p ℓ - padicValNat p (t * (t + 1))) + b * t) →
      (∀ t, G.coeff t ≠ 0 → target ≤ a * padicValInt p (G.coeff t) + b * t) := by
    intro a b target h0 hm_le hmid t ht_ne
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [hG_c0_val]; omega
    rcases le_or_gt t ℓ with htℓ | htℓ
    · have hdvd := hG_coeff_mid t (Nat.pos_of_ne_zero ht0) htℓ
      have hv : padicValNat p ℓ - padicValNat p (t * (t + 1)) ≤ padicValInt p (G.coeff t) :=
        ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left ht_ne
      have hm1 := hmid t (Nat.pos_of_ne_zero ht0) htℓ
      have hmul1 : a * (padicValNat p ℓ - padicValNat p (t * (t + 1))) ≤
          a * padicValInt p (G.coeff t) := Nat.mul_le_mul_left a hv
      omega
    · have hdvd := hG_coeff_gt t htℓ
      have hv : m - ℓ ≤ padicValInt p (G.coeff t) :=
        ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left ht_ne
      have hmul2 : a * (m - ℓ) ≤ a * padicValInt p (G.coeff t) := Nat.mul_le_mul_left a hv
      omega
  have host_for : ∀ {g₁ g₂ : ℤ[X]} {r₂ v₁ v₂ δ₁ δ₂ : ℕ},
      g₁ * g₂ = G → (g₁.coeff 0).natAbs = p ^ v₁ * δ₁ → (g₂.coeff 0).natAbs = p ^ v₂ * δ₂ →
      ¬ p ∣ δ₁ → 1 ≤ δ₁ → ¬ p ∣ δ₂ → 1 ≤ δ₂ → v₁ + v₂ = k - ℓ → v₂ ≤ E →
      ¬ (p : ℤ) ∣ g₂.coeff r₂ →
      ∀ {a b target : ℕ}, 1 ≤ a → 1 ≤ b →
        (∀ t, G.coeff t ≠ 0 → target ≤ a * padicValInt p (G.coeff t) + b * t) →
        target + a * v₂ ≤ a * E + b + b * r₂ := by
    intro g₁ g₂ r₂ v₁ v₂ δ₁ δ₂ hmul_g hc0_1 hc0_2 hnd1 hδ1 hnd2 hδ2 hvsum hv2 hg2_ndvd
      a b target ha hb hlb
    have hv1 : E + 1 ≤ v₁ := by omega
    have hg1_ne : g₁ ≠ 0 := fun h0 ↦ by
      have := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h0
      rw [coeff_zero] at this
      have ha : (g₁.coeff 0).natAbs = 0 := by rw [this, Int.natAbs_zero]
      rw [hc0_1] at ha
      exact (mul_pos (pow_pos hp.pos v₁) hδ1).ne' ha
    have hg2_ne : g₂ ≠ 0 := fun h0 ↦ by
      have := congrArg (fun q : ℤ[X] ↦ q.coeff r₂) h0
      rw [coeff_zero] at this
      exact hg2_ndvd (this ▸ dvd_zero _)
    have hg1_dvd : (p : ℤ) ^ (E + 1) ∣ g₁.coeff 0 := by
      rw [← Nat.cast_pow, Int.ofNat_dvd_left, hc0_1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hv1) _
    have hg2_c0_val : padicValInt p (g₂.coeff 0) = v₂ :=
      padicValInt_eq_of_natAbs_eq_pow_mul hp hnd2 hδ2 hc0_2
    have hG1_eq : G.coeff 1 = g₁.coeff 0 * g₂.coeff 1 + g₁.coeff 1 * g₂.coeff 0 := by
      rw [← hmul_g, coeff_mul]
      have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [ha1, Finset.sum_pair (by decide)]
    have hndvd_G1 : ¬ (p : ℤ) ^ (E + 1) ∣ G.coeff 1 := by
      have hG1_ne : G.coeff 1 ≠ 0 := fun h0 ↦ by rw [h0, padicValInt.zero] at hG_c1_val; omega
      rw [padicValInt_dvd_iff, hG_c1_val]; push Not; exact ⟨hG1_ne, by omega⟩
    have hndvd_term : ¬ (p : ℤ) ^ (E + 1) ∣ g₁.coeff 1 * g₂.coeff 0 := fun hd ↦
      hndvd_G1 (hG1_eq ▸ dvd_add (dvd_mul_of_dvd_left hg1_dvd _) hd)
    have hg1_c1_ne : g₁.coeff 1 ≠ 0 := fun h0 ↦ hndvd_term (by simp [h0])
    have hg1_c1_le : padicValInt p (g₁.coeff 1) + v₂ ≤ E := by
      by_contra hgt_c1
      push Not at hgt_c1
      have hg2_c0_ne : g₂.coeff 0 ≠ 0 := fun h0 ↦ hndvd_term (by simp [h0])
      have hval_add : E + 1 ≤ padicValInt p (g₁.coeff 1 * g₂.coeff 0) := by
        rw [padicValInt.mul hg1_c1_ne hg2_c0_ne, hg2_c0_val]; omega
      exact hndvd_term ((padicValInt_dvd_iff (E + 1) _).mpr (Or.inr hval_add))
    have host2 := ostrowski_comp_X_add_one_bound hp ha hb hg1_ne hg2_ne hmul_g hlb
      hg1_c1_ne (u₂ := r₂ + v₂) (r₂ := r₂) (by simpa [Nat.add_sub_cancel_left] using hg1_c1_le)
      hg2_ndvd
    simpa [Nat.add_sub_cancel_left] using host2
  have hmain_bound : ∀ {a b target : ℕ}, 1 ≤ a → 1 ≤ b →
      (∀ t, G.coeff t ≠ 0 → target ≤ a * padicValInt p (G.coeff t) + b * t) →
      target + a * vX ≤ a * E + b + b * aX := by
    intro a b target ha hb hlb
    set gP := hP.comp (X + 1)
    set gQ := hQ.comp (X + 1)
    have hgP_c0 : gP.coeff 0 = hP.eval 1 := by
      dsimp [gP]; rw [coeff_zero_eq_eval_zero, eval_comp]; simp
    have hgQ_c0 : gQ.coeff 0 = hQ.eval 1 := by
      dsimp [gQ]; rw [coeff_zero_eq_eval_zero, eval_comp]; simp
    rcases hX_choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hmul_g : gQ * gP = G := by
        dsimp [gQ, gP, G]; rw [← mul_comp, mul_comm hQ hP, hmul]
      have hgP_ndvd : ¬ (p : ℤ) ∣ gP.coeff aX := not_dvd_comp_X_add_one_coeff hP_gt hP_fa
      exact host_for hmul_g (by rw [hgQ_c0, hhQ1]) (by rw [hgP_c0, hhP1]) hndQ hδQ1 hndP hδP1
        (by omega) hvX_le hgP_ndvd ha hb hlb
    · have hmul_g : gP * gQ = G := by
        dsimp [gP, gQ, G]; rw [← mul_comp, hmul]
      have hgQ_ndvd : ¬ (p : ℤ) ∣ gQ.coeff aX := not_dvd_comp_X_add_one_coeff hQ_gt hQ_fa
      exact host_for hmul_g (by rw [hgP_c0, hhP1]) (by rw [hgQ_c0, hhQ1]) hndP hδP1 hndQ hδQ1
        hv_sum hvX_le hgQ_ndvd ha hb hlb
  refine ⟨?_, ?_, ?_⟩
  · intro hp2
    subst hp2
    have hA2 : padicValNat 2 ℓ = E + 1 := by rw [hA_eq]; simp
    have hG_lb := hG_wt_lb (a := 2) (b := 1) (target := 2 * E + 1) (by omega) (by omega)
      (fun t ht1 _ ↦ by
        rw [hA2]
        set v2 := padicValNat 2 (t * (t + 1))
        have hdvd2 : 2 ^ v2 ∣ t * (t + 1) := by
          dsimp [v2]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
        have hle_tp1 : 2 ^ v2 ≤ t + 1 := by
          rcases Nat.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · have hcop : Nat.Coprime 2 (q + q + 1) := by simp
            have h2_t : 2 ^ v2 ∣ q + q :=
              (hcop.pow_left v2).dvd_of_dvd_mul_right hdvd2
            have hle_t : 2 ^ v2 ≤ q + q := Nat.le_of_dvd (by omega) h2_t
            omega
          · have hcop : Nat.Coprime 2 (2 * q + 1) := by simp
            have h2_tp1 : 2 ^ v2 ∣ 2 * q + 1 + 1 :=
              (hcop.pow_left v2).dvd_of_dvd_mul_left hdvd2
            exact Nat.le_of_dvd (by omega) h2_tp1
        have h2v := two_mul_le_two_pow' v2
        omega)
    have hres := hmain_bound (a := 2) (b := 1) (target := 2 * E + 1) (by decide) le_rfl hG_lb
    omega
  · intro hp3
    subst hp3
    have hA3 : padicValNat 3 ℓ = E := by rw [hA_eq]; simp
    have hG_lb := hG_wt_lb (a := 6) (b := 1) (target := 6 * E - 4) (by omega) (by omega)
      (fun t ht1 _ ↦ by
        rw [hA3]
        set v3 := padicValNat 3 (t * (t + 1))
        have hdvd3 : 3 ^ v3 ∣ t * (t + 1) := by
          dsimp [v3]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
        have hle_tp1 : 3 ^ v3 ≤ t + 1 := by
          have hp3_prime : Nat.Prime 3 := by decide
          by_cases h3t : 3 ∣ t
          · have h3_tp1 : ¬ 3 ∣ t + 1 := fun h ↦ by
              have : 3 ∣ (t + 1) - t := Nat.dvd_sub h h3t
              omega
            have hcop : Nat.Coprime (3 ^ v3) (t + 1) :=
              (hp3_prime.coprime_iff_not_dvd.mpr h3_tp1).pow_left _
            have hd1' : 3 ^ v3 ∣ t := hcop.dvd_of_dvd_mul_right hdvd3
            exact (Nat.le_of_dvd ht1 hd1').trans (by omega)
          · have hcop : Nat.Coprime (3 ^ v3) t :=
              (hp3_prime.coprime_iff_not_dvd.mpr h3t).pow_left _
            have hd2' : 3 ^ v3 ∣ t + 1 := hcop.dvd_of_dvd_mul_left hdvd3
            exact Nat.le_of_dvd (by omega) hd2'
        rcases eq_or_ne v3 0 with hv0 | hv0
        · simp [hv0]; omega
        · rcases eq_or_ne t 1 with rfl | ht2
          · have h3_2 : padicValNat 3 (1 * (1 + 1)) = 0 := by
              rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd (by decide)
            change 6 * E - 4 ≤ 6 * (E - padicValNat 3 (1 * (1 + 1))) + 1
            rw [h3_2]; omega
          · have hpow3 := six_mul_le_three_pow_add_three' v3
            omega)
    have hres := hmain_bound (a := 6) (b := 1) (target := 6 * E - 4) (by decide) le_rfl hG_lb
    omega
  · intro hp5
    have hAp : padicValNat p ℓ = E := by
      rw [hA_eq]; split_ifs <;> omega
    have hG_lb := hG_wt_lb (a := p - 2) (b := 1) (target := (p - 2) * E + 1)
      (by
        calc
          (p - 2) * E + 1 ≤ (p - 2) * E + (p - 2) := by omega
          _ = (p - 2) * (E + 1) := by ring
          _ ≤ (p - 2) * (k - ℓ) := Nat.mul_le_mul_left _ (by omega))
      (by
        calc
          (p - 2) * E + 1 ≤ (p - 2) * E + (p - 2) := by omega
          _ = (p - 2) * (E + 1) := by ring
          _ ≤ (p - 2) * (m - ℓ) := Nat.mul_le_mul_left _ hmE)
      (fun t ht1 _ ↦ by
        rw [hAp]
        set vp := padicValNat p (t * (t + 1))
        have hdvdp : p ^ vp ∣ t * (t + 1) := by
          dsimp [vp]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
        have hle_tp1 : p ^ vp ≤ t + 1 := by
          by_cases hpt : p ∣ t
          · have hp_tp1 : ¬ p ∣ t + 1 := fun h ↦ by
              have : p ∣ (t + 1) - t := Nat.dvd_sub h hpt
              have := Nat.le_of_dvd (by omega) this
              omega
            have hcop : Nat.Coprime (p ^ vp) (t + 1) :=
              (hp.coprime_iff_not_dvd.mpr hp_tp1).pow_left _
            have hd1' : p ^ vp ∣ t := hcop.dvd_of_dvd_mul_right hdvdp
            exact (Nat.le_of_dvd ht1 hd1').trans (by omega)
          · have hcop : Nat.Coprime (p ^ vp) t :=
              (hp.coprime_iff_not_dvd.mpr hpt).pow_left _
            have hd2' : p ^ vp ∣ t + 1 := hcop.dvd_of_dvd_mul_left hdvdp
            exact Nat.le_of_dvd (by omega) hd2'
        rcases eq_or_ne vp 0 with hv0 | hv0
        · simp [hv0]; omega
        · have hpv := p_sub_two_mul_le_pow' hp5 vp (Nat.pos_of_ne_zero hv0)
          have hmul_sub : (p - 2) * E ≤ (p - 2) * (E - vp) + (p - 2) * vp := by
            rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
          omega)
    have hres := hmain_bound (a := p - 2) (b := 1) (target := (p - 2) * E + 1)
      (by omega) le_rfl hG_lb
    omega

end Papers.arxiv_2309_08502
