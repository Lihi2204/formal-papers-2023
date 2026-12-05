module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Racah
import Mathlib.Probability.Distributions.Beta
import Papers.arxiv_2312_12931.HypergeometricBeta
import Papers.arxiv_2312_12931.InnerTSum
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Combinatorial Identity for Poisson Fourier Modes

Formalization of `\label{th:CombinatorialIDIntro}` (`(CID)`, Section 8.2) and
`\label{cor:coefficientsleq1}` of Annika Moucha, *Spectral synthesis of the invariant Laplacian and
complexified spherical harmonics* (`arXiv:2312.12931`), proving the alternating double binomial sum
identity and the coefficient bound `|a_{s,m,n}| ≤ 1`.

## Main declarations

* `Papers.arxiv_2312_12931.combinatorialIdentity_real`,
  `Papers.arxiv_2312_12931.combinatorialIdentity`,
  `Papers.arxiv_2312_12931.combinatorialIdentity_cast`,
  `Papers.arxiv_2312_12931.combinatorialIdentity_complex`.
* `Papers.arxiv_2312_12931.aCoeff`, `aCoeff_def`, `aCoeff_eq_zero_of_lt`,
  `abs_aCoeff_of_le`, `aCoeff_eq_neg_one_pow_mul_abs`, `sum_choose_mul_abs_aCoeff`,
  `abs_aCoeff_le_one`, `sum_choose_mul_abs_aCoeff_real`, `abs_aCoeff_real_le_one`,
  `norm_aCoeff_complex_le_one`.

## Source correspondence

* `SchauderBasesSphericalHarmonics17Dec.tex`:
  `\label{th:CombinatorialIDIntro}` / `\label{eq:coefficientID}` (`l.1544–1550`),
  Section `\label{sec:proof}` (`l.1600–1679`), `\label{eq:OldSchauderasPFMcoefficients}`
  (`l.774`), and `\label{cor:coefficientsleq1}` (`l.802–813`).
-/

public section

namespace Papers.arxiv_2312_12931

open Finset MeasureTheory Polynomial
open scoped Nat

private lemma factorial_cast_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {c : K} (n : ℕ)
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma choose_mul_descFactorial_eq_factorial {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k)! = n ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k !)]
  exact Nat.choose_mul_factorial_mul_factorial hk

private lemma ascPochhammer_eval_natCast_add_one {K : Type*} [Field K] [CharZero K]
    (a k : ℕ) : (ascPochhammer K k).eval ((a : K) + 1) = ((a + k)! : K) / (a ! : K) := by
  rw [eq_div_iff (factorial_cast_ne_zero a), mul_comm]
  exact_mod_cast factorial_mul_ascPochhammer K a k

private lemma ascPochhammer_eval_neg_natCast_of_le {K : Type*} [Field K] [CharZero K]
    {a k : ℕ} (hka : k ≤ a) :
    (ascPochhammer K k).eval (-(a : K)) = (-1 : K) ^ k * ((a ! : K) / ((a - k)! : K)) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer K (a : K) k, descPochhammer_eval_eq_descFactorial]
  have hd : (a.descFactorial k : K) = (a ! : K) / ((a - k)! : K) := by
    rw [eq_div_iff (factorial_cast_ne_zero (a - k))]
    exact_mod_cast choose_mul_descFactorial_eq_factorial hka
  rw [hd]

private lemma choose_eq_factorial_div {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  rw [eq_div_iff (mul_ne_zero (factorial_cast_ne_zero k) (factorial_cast_ne_zero (n - k))),
    ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn

private lemma inner_s_sum_poly (m N : ℕ) (hNm : 1 ≤ N) (y : ℝ) :
    ∑ s ∈ range (N + 1), (N.choose s : ℝ) * (2 * (m : ℝ) - 2 * s + 1) *
        (y ^ (2 * (m - N)) * y ^ (N - s) * (1 - y) ^ N) =
      (2 * (m : ℝ) + 1) * (y ^ (2 * (m - N)) * (1 - y ^ 2) ^ N) -
      2 * (N : ℝ) * (y ^ (2 * (m - N)) * (1 - y ^ 2) ^ (N - 1)) +
      2 * (N : ℝ) * (y ^ (2 * (m - N) + 1) * (1 - y ^ 2) ^ (N - 1)) := by
  have hbin : ∑ s ∈ range (N + 1), (N.choose s : ℝ) * y ^ (N - s) = (1 + y) ^ N := by
    rw [add_pow 1 y N]; refine sum_congr rfl fun s _ ↦ by simp [mul_comm]
  have hdbin : ∑ s ∈ range (N + 1), (N.choose s : ℝ) * (s : ℝ) * y ^ (N - s) =
      (N : ℝ) * (1 + y) ^ (N - 1) := by
    rw [sum_range_succ' (fun s ↦ (N.choose s : ℝ) * (s : ℝ) * y ^ (N - s)) N]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hterm : ∑ r ∈ range N, (N.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) * y ^ (N - (r + 1)) =
        (N : ℝ) * ∑ r ∈ range N, ((N - 1).choose r : ℝ) * y ^ ((N - 1) - r) := by
      rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
      have hnat := Nat.add_one_mul_choose_eq (N - 1) r
      rw [Nat.sub_add_cancel hNm] at hnat
      have hmul : (N.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          (N : ℝ) * ((N - 1).choose r : ℝ) := by exact_mod_cast hnat.symm
      rw [show N - (r + 1) = (N - 1) - r by omega, hmul]; ring
    rw [hterm]
    have hbin2 : ∑ r ∈ range N, ((N - 1).choose r : ℝ) * y ^ ((N - 1) - r) = (1 + y) ^ (N - 1) := by
      have h := add_pow 1 y (N - 1)
      rw [show (N - 1) + 1 = N by omega] at h
      rw [h]; refine sum_congr rfl fun r _ ↦ by simp [mul_comm]
    rw [hbin2]
  have h1y2 : (1 - y) ^ N * (1 + y) ^ N = (1 - y ^ 2) ^ N := by rw [← mul_pow]; ring_nf
  have h1y2' : (1 - y) ^ N * (1 + y) ^ (N - 1) = (1 - y) * (1 - y ^ 2) ^ (N - 1) := by
    conv_lhs => lhs; rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
    rw [mul_assoc, ← mul_pow]; ring_nf
  have hsep :
      y ^ (2 * (m - N)) * (1 - y) ^ N *
          ((2 * (m : ℝ) + 1) * ∑ s ∈ range (N + 1), (N.choose s : ℝ) * y ^ (N - s) -
            2 * ∑ s ∈ range (N + 1), (N.choose s : ℝ) * (s : ℝ) * y ^ (N - s)) =
        ∑ s ∈ range (N + 1), (N.choose s : ℝ) * (2 * (m : ℝ) - 2 * s + 1) *
          (y ^ (2 * (m - N)) * y ^ (N - s) * (1 - y) ^ N) := by
    rw [mul_sub, mul_sum, mul_sum]; simp_rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ ↦ by ring
  rw [← hsep, hbin, hdbin]
  calc y ^ (2 * (m - N)) * (1 - y) ^ N *
        ((2 * (m : ℝ) + 1) * (1 + y) ^ N - 2 * ((N : ℝ) * (1 + y) ^ (N - 1)))
      = (2 * (m : ℝ) + 1) * (y ^ (2 * (m - N)) * ((1 - y) ^ N * (1 + y) ^ N)) -
          2 * (N : ℝ) * (y ^ (2 * (m - N)) * ((1 - y) ^ N * (1 + y) ^ (N - 1))) := by ring
    _ = (2 * (m : ℝ) + 1) * (y ^ (2 * (m - N)) * (1 - y ^ 2) ^ N) -
          2 * (N : ℝ) * (y ^ (2 * (m - N)) * ((1 - y) * (1 - y ^ 2) ^ (N - 1))) := by
        rw [h1y2, h1y2']
    _ = _ := by rw [pow_succ (y : ℝ) (2 * (m - N))]; ring

private lemma beta_nat_sq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℕ)
    (hp : 2 * a - 1 = (p : ℝ)) (hq : b - 1 = (q : ℝ)) :
    2 * ∫ y in (0 : ℝ)..1, y ^ p * (1 - y ^ 2) ^ q = ProbabilityTheory.beta a b := by
  rw [real_betaIntegral_eq_two_mul_integral_sq ha hb]
  congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [hp, hq, Real.rpow_natCast, Real.rpow_natCast]

private lemma inner_s_sum_eq_choose_inv (m N : ℕ) (hNm : N ≤ m) :
    ∑ s ∈ range (N + 1), (N.choose s : ℝ) * ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
        ((2 * m - s).choose N : ℝ)⁻¹ =
      (m.choose N : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity]
  have hmpos : 0 < m := Nat.lt_of_lt_of_le hNpos hNm
  have hterm : ∀ s ∈ range (N + 1),
      (N.choose s : ℝ) * ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
          ((2 * m - s).choose N : ℝ)⁻¹ =
        ∫ y in (0 : ℝ)..1,
          (N.choose s : ℝ) * (2 * (m : ℝ) - 2 * s + 1) *
            (y ^ (2 * (m - N)) * y ^ (N - s) * (1 - y) ^ N) := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hbeta := integral_nat_choose_inv (n := 2 * m - s) (k := N) (by omega)
    rw [show ((2 * m - s : ℕ) : ℝ) = 2 * (m : ℝ) - s by
        push_cast [Nat.cast_sub (by omega : s ≤ 2 * m)]; rfl,
      show 2 * m - s - N = 2 * (m - N) + (N - s) by omega] at hbeta
    rw [show (N.choose s : ℝ) * ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
        ((2 * m - s).choose N : ℝ)⁻¹ =
      ((N.choose s : ℝ) * (2 * (m : ℝ) - 2 * s + 1)) *
        ((2 * (m : ℝ) - s + 1)⁻¹ * ((2 * m - s).choose N : ℝ)⁻¹) by ring,
      hbeta, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [pow_add]
  rw [sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum
    (fun s _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hpoly :
      (∫ y in (0 : ℝ)..1, ∑ s ∈ range (N + 1),
        (N.choose s : ℝ) * (2 * (m : ℝ) - 2 * s + 1) *
          (y ^ (2 * (m - N)) * y ^ (N - s) * (1 - y) ^ N)) =
      (2 * (m : ℝ) + 1) * (∫ y in (0 : ℝ)..1, y ^ (2 * (m - N)) * (1 - y ^ 2) ^ N) -
      2 * (N : ℝ) * (∫ y in (0 : ℝ)..1, y ^ (2 * (m - N)) * (1 - y ^ 2) ^ (N - 1)) +
      2 * (N : ℝ) * (∫ y in (0 : ℝ)..1, y ^ (2 * (m - N) + 1) * (1 - y ^ 2) ^ (N - 1)) := by
    simp_rw [inner_s_sum_poly m N hNpos]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hb1 := beta_nat_sq_integral (a := (m - N : ℕ) + 1 / 2) (b := N + 1) (by positivity)
    (by positivity) (2 * (m - N)) N (by push_cast; ring) (by ring)
  have hb2 := beta_nat_sq_integral (a := (m - N : ℕ) + 1 / 2) (b := N) (by positivity)
    (by positivity) (2 * (m - N)) (N - 1) (by push_cast; ring)
    (by rw [Nat.cast_sub hNpos, Nat.cast_one])
  have hb3 := beta_nat_sq_integral (a := (m - N : ℕ) + 1) (b := N) (by positivity)
    (by positivity) (2 * (m - N) + 1) (N - 1) (by push_cast; ring)
    (by rw [Nat.cast_sub hNpos, Nat.cast_one])
  have hcancel1 :
      (2 * (m : ℝ) + 1) * (∫ y in (0 : ℝ)..1, y ^ (2 * (m - N)) * (1 - y ^ 2) ^ N) -
      2 * (N : ℝ) * (∫ y in (0 : ℝ)..1, y ^ (2 * (m - N)) * (1 - y ^ 2) ^ (N - 1)) = 0 := by
    have hstep : ProbabilityTheory.beta ((m - N : ℕ) + 1 / 2) (N + 1) =
        (N : ℝ) / ((m : ℝ) + 1 / 2) * ProbabilityTheory.beta ((m - N : ℕ) + 1 / 2) N := by
      rw [ProbabilityTheory.beta_comm,
        ProbabilityTheory.beta_add_one_left (by positivity) (by positivity),
        ProbabilityTheory.beta_comm (N : ℝ) _]
      congr 2; rw [Nat.cast_sub hNm]; ring
    rw [show (2 * (m : ℝ) + 1) * (∫ y in (0 : ℝ)..1, y ^ (2 * (m - N)) * (1 - y ^ 2) ^ N) =
        ((2 * (m : ℝ) + 1) / 2) * ProbabilityTheory.beta ((m - N : ℕ) + 1 / 2) (N + 1) by
        linear_combination ((2 * (m : ℝ) + 1) / 2) * hb1,
      show 2 * (N : ℝ) * (∫ y in (0 : ℝ)..1, y ^ (2 * (m - N)) * (1 - y ^ 2) ^ (N - 1)) =
        (N : ℝ) * ProbabilityTheory.beta ((m - N : ℕ) + 1 / 2) N by
        linear_combination (N : ℝ) * hb2, hstep]
    have hm12 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    field_simp [hm12]; ring
  have hbeta3_val : (N : ℝ) * ProbabilityTheory.beta ((m - N : ℕ) + 1) N = (m.choose N : ℝ)⁻¹ := by
    have hb_eq := betaIntegral_nat_choose_inv (n := m - 1) (k := N - 1) (by omega)
    rw [show m - 1 - (N - 1) = m - N by omega,
      show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub hmpos]; ring,
      show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by rw [Nat.cast_sub hNpos]; ring] at hb_eq
    rw [← hb_eq]
    have hnat : N * m.choose N = m * (m - 1).choose (N - 1) := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (N - 1)
      rw [Nat.sub_add_cancel hmpos, Nat.sub_add_cancel hNpos] at h; linarith
    have hcast : (N : ℝ) * (m.choose N : ℝ) = (m : ℝ) * ((m - 1).choose (N - 1) : ℝ) := by
      exact_mod_cast hnat
    have hch1 : ((m - 1).choose (N - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch2 : (m.choose N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hNm).ne'
    field_simp [show (m : ℝ) ≠ 0 by positivity, show (N : ℝ) ≠ 0 by positivity, hch1, hch2]
    linarith
  rw [hpoly, hcancel1, zero_add]
  linear_combination (N : ℝ) * hb3 + hbeta3_val

private lemma cid_step1_tSum {m n d s : ℕ} (hd : d ≤ n) (hsn : s ≤ n) (hn : n ≤ m) :
    (∑ t ∈ range (d + 1),
        (-1 : ℝ) ^ (s + t) * (m.choose s : ℝ) * (s.choose t : ℝ) *
          ((2 * m - s).choose n : ℝ)⁻¹ * ((m - s).choose (d - t + m - n) : ℝ) *
          ((m - s).choose (d - t) : ℝ) *
          ((2 * m - 2 * s + 1 : ℝ) / (2 * m - s + 1 : ℝ))) =
      (-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) *
        ((2 * (m : ℝ) - 2 * s + 1) * (m ! : ℝ) * ((2 * m - s - n)! : ℝ) /
          (((n - s)! : ℝ) * ((2 * m - n + 1)! : ℝ) * ((m - n)! : ℝ))) *
        Hypergeometric.generalized
          ![((s : ℝ) - n), (2 * (m : ℝ) - n - s + 1), ((m : ℝ) - n + 1 + ((n - d : ℕ) : ℝ))]
          ![(2 * (m : ℝ) - n + 2), ((m : ℝ) - n + 1)] 1 := by
  have hf := @factorial_cast_ne_zero ℝ _ _
  have hfactor :
      ∑ t ∈ range (d + 1),
        (-1 : ℝ) ^ (s + t) * (m.choose s : ℝ) * (s.choose t : ℝ) *
          ((2 * m - s).choose n : ℝ)⁻¹ * ((m - s).choose (d - t + m - n) : ℝ) *
          ((m - s).choose (d - t) : ℝ) *
          ((2 * m - 2 * s + 1 : ℝ) / (2 * m - s + 1 : ℝ)) =
      ((-1 : ℝ) ^ s * (m.choose s : ℝ) * ((2 * m - s).choose n : ℝ)⁻¹ *
          ((2 * m - 2 * s + 1 : ℝ) / (2 * m - s + 1 : ℝ))) *
        ∑ t ∈ range (d + 1), (-1 : ℝ) ^ t * (s.choose t : ℝ) *
          ((m - s).choose (d - t + m - n) : ℝ) * ((m - s).choose (d - t) : ℝ) := by
    rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_; rw [pow_add]; ring
  rw [hfactor, tSum_eq (K := ℝ) hd hsn hn]
  have hmd : (m : ℝ) - d + 1 = (m : ℝ) - n + 1 + ((n - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]; ring
  have hsign : (-1 : ℝ) ^ s * (-1 : ℝ) ^ ((d : ℤ) - n + s) = (-1 : ℝ) ^ ((d : ℤ) - n) := by
    have hexp : (s : ℤ) + ((d : ℤ) - n + s) = ((d : ℤ) - n) + 2 * s := by ring
    rw [← zpow_natCast (-1 : ℝ) s, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hexp,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num
  have h2m_fac : ((2 * m - s + 1)! : ℝ) = (2 * (m : ℝ) - s + 1) * ((2 * m - s)! : ℝ) := by
    rw [show 2 * m - s + 1 = (2 * m - s) + 1 by rfl, Nat.factorial_succ]
    push_cast [Nat.cast_sub (by omega : s ≤ 2 * m)]; ring
  have h2ms_pos : (2 * (m : ℝ) - s + 1) ≠ 0 := by
    have : (s : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * m)
    linarith
  simp only [Nat.cast_mul]
  rw [hmd, choose_eq_factorial_div (hsn.trans hn),
    choose_eq_factorial_div (show n ≤ 2 * m - s by omega),
    choose_eq_factorial_div (show n - s ≤ m - s by omega),
    show m - s - (n - s) = m - n by omega, h2m_fac, ← hsign]
  field_simp [hf s, hf (m - s), hf (2 * m - s), hf n, hf (2 * m - s - n), hf (n - s),
    hf (m - n), hf (2 * m - n + 1), h2ms_pos]

private lemma cid_step2_shift {m n d s : ℕ} (hsn : s ≤ n) (hn : n ≤ m) :
    (-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) *
      ((2 * (m : ℝ) - 2 * s + 1) * (m ! : ℝ) * ((2 * m - s - n)! : ℝ) /
        (((n - s)! : ℝ) * ((2 * m - n + 1)! : ℝ) * ((m - n)! : ℝ))) *
      Hypergeometric.generalized
        ![((s : ℝ) - n), (2 * (m : ℝ) - n - s + 1), ((m : ℝ) - n + 1 + ((n - d : ℕ) : ℝ))]
        ![(2 * (m : ℝ) - n + 2), ((m : ℝ) - n + 1)] 1 =
    ∑ k ∈ range (n - d + 1),
      if s + k ≤ n then
        (-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) *
          ((-1 : ℝ) ^ k * ((n - d).choose k : ℝ) *
            ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
            ((2 * m - s).choose (n - k) : ℝ)⁻¹ * ((n - k).choose s : ℝ) *
            (m.choose (n - k) : ℝ))
      else 0 := by
  have hf := @factorial_cast_ne_zero ℝ _ _
  have hsnoc1 :
      Fin.snoc ![(s : ℝ) - n, 2 * (m : ℝ) - n - s + 1] (((m : ℝ) - n + 1) + ((n - d : ℕ) : ℝ)) =
      ![(s : ℝ) - n, 2 * (m : ℝ) - n - s + 1, (m : ℝ) - n + 1 + ((n - d : ℕ) : ℝ)] := by
    funext i; fin_cases i <;> rfl
  have hsnoc2 : Fin.snoc ![2 * (m : ℝ) - n + 2] ((m : ℝ) - n + 1) =
      ![2 * (m : ℝ) - n + 2, (m : ℝ) - n + 1] := by funext i; fin_cases i <;> rfl
  have ha0 : (![(s : ℝ) - n, 2 * (m : ℝ) - n - s + 1] : Fin 2 → ℝ) 0 = -((n - s : ℕ) : ℝ) := by
    simp [Nat.cast_sub hsn]
  have hc : ∀ k < max (n - d) (n - s), ((m : ℝ) - n + 1) + k ≠ 0 := fun k _ ↦ by
    have : (n : ℝ) ≤ m := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hshift := generalized_snoc_add_nat_shift (K := ℝ) (n - d)
    (a := ![(s : ℝ) - n, 2 * (m : ℝ) - n - s + 1]) ![2 * (m : ℝ) - n + 2]
    ((m : ℝ) - n + 1) 1 (i₀ := 0) ha0 hc
  rw [hsnoc1, hsnoc2] at hshift
  rw [hshift, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hknd : k ≤ n - d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one]
  by_cases hsk : s + k ≤ n
  · have hkns : k ≤ n - s := by omega
    have h2F1_eq :
        Hypergeometric.generalized
          (fun i : Fin 2 ↦ ![(s : ℝ) - n, 2 * (m : ℝ) - n - s + 1] i + k)
          (fun r : Fin 1 ↦ ![2 * (m : ℝ) - n + 2] r + k) 1 =
        ordinaryHypergeometric (-((n - s - k : ℕ) : ℝ))
          (2 * (m : ℝ) - n - s + 1 + k) (2 * (m : ℝ) - n + 2 + k) 1 := by
      rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
      congr 1
      · funext i; fin_cases i
        · simp [Nat.cast_sub hsn, Nat.cast_sub hkns]; ring
        · rfl
      · funext r; fin_cases r; rfl
    have hc2 : ∀ j < n - s - k, (2 * (m : ℝ) - n + 2 + k) + j ≠ 0 := fun j _ ↦ by
      have : (n : ℝ) ≤ m := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k,
        Nat.cast_nonneg (α := ℝ) j]
    have hp1 : (ascPochhammer ℝ k).eval ((s : ℝ) - n) =
        (-1 : ℝ) ^ k * (((n - s)! : ℝ) / ((n - s - k)! : ℝ)) := by
      rw [show (s : ℝ) - n = -((n - s : ℕ) : ℝ) by rw [Nat.cast_sub hsn]; ring,
        ascPochhammer_eval_neg_natCast_of_le hkns]
    have hp2 : (ascPochhammer ℝ k).eval (2 * (m : ℝ) - n - s + 1) =
        (((2 * m - n - s + k)! : ℝ) / ((2 * m - n - s)! : ℝ)) := by
      rw [show 2 * (m : ℝ) - n - s + 1 = ((2 * m - n - s : ℕ) : ℝ) + 1 by
          push_cast [Nat.cast_sub (by omega : s ≤ 2 * m - n),
            Nat.cast_sub (by omega : n ≤ 2 * m)]; ring,
        ascPochhammer_eval_natCast_add_one]
    have hp3 : (ascPochhammer ℝ k).eval (2 * (m : ℝ) - n + 2) =
        (((2 * m - n + 1 + k)! : ℝ) / ((2 * m - n + 1)! : ℝ)) := by
      rw [show 2 * (m : ℝ) - n + 2 = ((2 * m - n + 1 : ℕ) : ℝ) + 1 by
          push_cast [Nat.cast_sub (by omega : n ≤ 2 * m)]; ring,
        ascPochhammer_eval_natCast_add_one]
    have hp4 : (ascPochhammer ℝ k).eval ((m : ℝ) - n + 1) =
        (((m - n + k)! : ℝ) / ((m - n)! : ℝ)) := by
      rw [show (m : ℝ) - n + 1 = ((m - n : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn],
        ascPochhammer_eval_natCast_add_one]
    have hp5 : (ascPochhammer ℝ (n - s - k)).eval
        ((2 * (m : ℝ) - n + 2 + k) - (2 * (m : ℝ) - n - s + 1 + k)) =
        (((n - k)! : ℝ) / (s ! : ℝ)) := by
      rw [show (2 * (m : ℝ) - n + 2 + k) - (2 * (m : ℝ) - n - s + 1 + k) = (s : ℝ) + 1 by ring,
        ascPochhammer_eval_natCast_add_one, show s + (n - s - k) = n - k by omega]
    have hp6 : (ascPochhammer ℝ (n - s - k)).eval (2 * (m : ℝ) - n + 2 + k) =
        (((2 * m - s + 1)! : ℝ) / ((2 * m - n + 1 + k)! : ℝ)) := by
      rw [show 2 * (m : ℝ) - n + 2 + k = ((2 * m - n + 1 + k : ℕ) : ℝ) + 1 by
          push_cast [Nat.cast_sub (by omega : n ≤ 2 * m)]; ring,
        ascPochhammer_eval_natCast_add_one,
        show 2 * m - n + 1 + k + (n - s - k) = 2 * m - s + 1 by omega]
    have h2mf : ((2 * m - s + 1)! : ℝ) = (2 * (m : ℝ) - s + 1) * ((2 * m - s)! : ℝ) := by
      rw [show 2 * m - s + 1 = (2 * m - s) + 1 by rfl, Nat.factorial_succ]
      push_cast [Nat.cast_sub (by omega : s ≤ 2 * m)]; ring
    have h2ms_pos : (2 * (m : ℝ) - s + 1) ≠ 0 := by
      have : (s : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * m)
      linarith
    simp only [hsk, ↓reduceIte]
    rw [h2F1_eq,
      _root_.ordinaryHypergeometric_neg_natCast_one (n - s - k) (2 * (m : ℝ) - n - s + 1 + k) hc2,
      hp1, hp2, hp3, hp4, hp5, hp6,
      choose_eq_factorial_div (show n - k ≤ 2 * m - s by omega),
      choose_eq_factorial_div (show s ≤ n - k by omega),
      choose_eq_factorial_div (show n - k ≤ m by omega),
      show 2 * m - s - (n - k) = 2 * m - n - s + k by omega,
      show n - k - s = n - s - k by omega, show m - (n - k) = m - n + k by omega,
      show 2 * m - n - s = 2 * m - s - n by omega, h2mf]
    field_simp [hf (n - s), hf (2 * m - n + 1), hf (m - n), hf (n - s - k), hf (2 * m - s - n),
      hf (2 * m - n + 1 + k), hf (m - n + k), hf s, hf (2 * m - s), hf (n - k),
      hf (2 * m - s - n + k), h2ms_pos]
  · simp [hsk, show (s : ℝ) - n = -((n - s : ℕ) : ℝ) by rw [Nat.cast_sub hsn]; ring,
      ascPochhammer_eval_neg_natCast_of_lt (by omega : n - s < k)]

/-- Real-valued version of `\label{th:CombinatorialIDIntro}` (`(CID)`, `l.1546`). -/
theorem combinatorialIdentity_real {m n d : ℕ} (hd : d ≤ n) (hn : n ≤ m) :
    ∑ s ∈ range (n + 1), ∑ t ∈ range (d + 1),
        (-1 : ℝ) ^ (s + t) * (m.choose s : ℝ) * (s.choose t : ℝ) *
          ((2 * m - s).choose n : ℝ)⁻¹ * ((m - s).choose (d - t + m - n) : ℝ) *
          ((m - s).choose (d - t) : ℝ) *
          ((2 * m - 2 * s + 1 : ℝ) / (2 * m - s + 1 : ℝ)) =
      if n = d then 1 else 0 := by
  have h1 : ∀ s ∈ range (n + 1),
      (∑ t ∈ range (d + 1),
        (-1 : ℝ) ^ (s + t) * (m.choose s : ℝ) * (s.choose t : ℝ) *
          ((2 * m - s).choose n : ℝ)⁻¹ * ((m - s).choose (d - t + m - n) : ℝ) *
          ((m - s).choose (d - t) : ℝ) *
          ((2 * m - 2 * s + 1 : ℝ) / (2 * m - s + 1 : ℝ))) =
      ∑ k ∈ range (n - d + 1),
        if s + k ≤ n then
          (-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) *
            ((-1 : ℝ) ^ k * ((n - d).choose k : ℝ) *
              ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
              ((2 * m - s).choose (n - k) : ℝ)⁻¹ * ((n - k).choose s : ℝ) *
              (m.choose (n - k) : ℝ))
        else 0 := fun s hs ↦ by
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [cid_step1_tSum hd hsn hn, cid_step2_shift hsn hn]
  rw [sum_congr rfl h1, sum_comm]
  have hinner_k : ∀ k ∈ range (n - d + 1),
      (∑ s ∈ range (n + 1), if s + k ≤ n then
          (-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) *
            ((-1 : ℝ) ^ k * ((n - d).choose k : ℝ) *
              ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
              ((2 * m - s).choose (n - k) : ℝ)⁻¹ * ((n - k).choose s : ℝ) *
              (m.choose (n - k) : ℝ))
        else 0) =
      (-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) * ((-1 : ℝ) ^ k * ((n - d).choose k : ℝ)) := by
    intro k hk
    have hknd : k ≤ n - d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_filter, show (range (n + 1)).filter (fun s ↦ s + k ≤ n) = range (n - k + 1) by
        ext s; simp only [mem_filter, mem_range]; omega]
    calc ∑ s ∈ range (n - k + 1), (-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) *
          ((-1 : ℝ) ^ k * ((n - d).choose k : ℝ) *
            ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
            ((2 * m - s).choose (n - k) : ℝ)⁻¹ * ((n - k).choose s : ℝ) *
            (m.choose (n - k) : ℝ))
        = ((-1 : ℝ) ^ ((d : ℤ) - n) * (n.choose d : ℝ) *
            ((-1 : ℝ) ^ k * ((n - d).choose k : ℝ)) * (m.choose (n - k) : ℝ)) *
          ∑ s ∈ range (n - k + 1), ((n - k).choose s : ℝ) *
            ((2 * (m : ℝ) - 2 * s + 1) / (2 * (m : ℝ) - s + 1)) *
            ((2 * m - s).choose (n - k) : ℝ)⁻¹ := by
          rw [mul_sum]; refine sum_congr rfl fun s _ ↦ by ring
      _ = _ := by
          rw [inner_s_sum_eq_choose_inv m (n - k) (by omega),
            mul_assoc _ (m.choose (n - k) : ℝ) _,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'), mul_one]
  rw [sum_congr rfl hinner_k, ← mul_sum]
  split_ifs with heq
  · subst heq; simp
  · have hpos : 0 < n - d := by omega
    have halt : ∑ k ∈ range (n - d + 1), (-1 : ℝ) ^ k * ((n - d).choose k : ℝ) = 0 := by
      have h := add_pow (-1 : ℝ) 1 (n - d)
      simp only [one_pow, mul_one, neg_add_cancel, zero_pow hpos.ne'] at h; rw [← h]
    rw [halt, mul_zero]

/-- **Main Combinatorial Identity** (`\label{th:CombinatorialIDIntro}`, `(CID)`, `l.1546`):
for all `m n d : ℕ` with `d ≤ n` and `n ≤ m`, the double alternating binomial sum equals
`if n = d then 1 else 0` in `ℚ`. -/
theorem combinatorialIdentity {m n d : ℕ} (hd : d ≤ n) (hn : n ≤ m) :
    ∑ s ∈ range (n + 1), ∑ t ∈ range (d + 1),
        (-1 : ℚ) ^ (s + t) * (m.choose s : ℚ) * (s.choose t : ℚ) *
          ((2 * m - s).choose n : ℚ)⁻¹ * ((m - s).choose (d - t + m - n) : ℚ) *
          ((m - s).choose (d - t) : ℚ) *
          ((2 * m - 2 * s + 1 : ℚ) / (2 * m - s + 1 : ℚ)) =
      if n = d then 1 else 0 := by
  apply Rat.cast_injective (α := ℝ)
  rw [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, ← combinatorialIdentity_real hd hn,
    Rat.cast_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Rat.cast_sum]; refine sum_congr rfl fun t _ ↦ ?_; push_cast; rfl

/-- Cast of `combinatorialIdentity` to any characteristic-zero field `K`. -/
theorem combinatorialIdentity_cast {K : Type*} [Field K] [CharZero K]
    {m n d : ℕ} (hd : d ≤ n) (hn : n ≤ m) :
    ∑ s ∈ range (n + 1), ∑ t ∈ range (d + 1),
        (-1 : K) ^ (s + t) * (m.choose s : K) * (s.choose t : K) *
          ((2 * m - s).choose n : K)⁻¹ * ((m - s).choose (d - t + m - n) : K) *
          ((m - s).choose (d - t) : K) *
          ((2 * m - 2 * s + 1 : K) / (2 * m - s + 1 : K)) =
      if n = d then 1 else 0 := by
  have h := congrArg (Rat.castHom K) (combinatorialIdentity hd hn)
  simp only [map_sum, map_mul, map_div₀, map_inv₀, map_pow, map_neg, map_one, map_natCast,
    map_add, map_sub, map_ofNat, apply_ite, map_zero] at h
  split_ifs at h ⊢ <;> simp_all

/-- Complex-valued version of `combinatorialIdentity`. -/
theorem combinatorialIdentity_complex {m n d : ℕ} (hd : d ≤ n) (hn : n ≤ m) :
    ∑ s ∈ range (n + 1), ∑ t ∈ range (d + 1),
        (-1 : ℂ) ^ (s + t) * (m.choose s : ℂ) * (s.choose t : ℂ) *
          ((2 * m - s).choose n : ℂ)⁻¹ * ((m - s).choose (d - t + m - n) : ℂ) *
          ((m - s).choose (d - t) : ℂ) *
          ((2 * m - 2 * s + 1 : ℂ) / (2 * m - s + 1 : ℂ)) =
      if n = d then 1 else 0 :=
  combinatorialIdentity_cast (K := ℂ) hd hn

/-- Transition coefficients `a_{s, m, n}` (`\label{eq:OldSchauderasPFMcoefficients}`, `l.774`)
expressing the monomial/Szegő basis `f_{n,m}` in terms of Poisson Fourier modes. -/
@[expose] def aCoeff (s m n : ℕ) : ℚ :=
  (-1 : ℚ) ^ s * (m.choose s : ℚ) * ((2 * m - s).choose n : ℚ)⁻¹ *
    ((2 * (m : ℚ) - 2 * s + 1) / (2 * (m : ℚ) - s + 1))

/-- Definitional expansion of `aCoeff`. -/
theorem aCoeff_def (s m n : ℕ) :
    aCoeff s m n = (-1 : ℚ) ^ s * (m.choose s : ℚ) * ((2 * m - s).choose n : ℚ)⁻¹ *
      ((2 * (m : ℚ) - 2 * s + 1) / (2 * (m : ℚ) - s + 1)) := rfl

/-- Vanishing of `aCoeff s m n` when `m < s`. -/
@[simp, grind =]
theorem aCoeff_eq_zero_of_lt {s m n : ℕ} (h : m < s) : aCoeff s m n = 0 := by
  simp [aCoeff_def, Nat.choose_eq_zero_of_lt h]

/-- Explicit magnitude formula for `|aCoeff s m n|` when `s ≤ m`. -/
theorem abs_aCoeff_of_le {s m n : ℕ} (hs : s ≤ m) :
    |aCoeff s m n| = (m.choose s : ℚ) * ((2 * m - s).choose n : ℚ)⁻¹ *
      ((2 * (m : ℚ) - 2 * s + 1) / (2 * (m : ℚ) - s + 1)) := by
  have hsm : (s : ℚ) ≤ m := by exact_mod_cast hs
  have h3 : (0 : ℚ) ≤ 2 * (m : ℚ) - 2 * s + 1 := by linarith
  have h4 : (0 : ℚ) ≤ 2 * (m : ℚ) - s + 1 := by linarith
  rw [aCoeff_def, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    abs_of_nonneg (div_nonneg h3 h4)]

/-- Sign factorization `aCoeff s m n = (-1)^s * |aCoeff s m n|` for `s ≤ m`. -/
theorem aCoeff_eq_neg_one_pow_mul_abs {s m n : ℕ} (hs : s ≤ m) :
    aCoeff s m n = (-1 : ℚ) ^ s * |aCoeff s m n| := by
  rw [abs_aCoeff_of_le hs, aCoeff_def]; ring

/-- Weighted `ℓ¹` normalization (`l.809`): for `n ≤ m`,
`∑ s ∈ range (n + 1), ((m - s).choose (n - s) : ℚ) * |aCoeff s m n| = 1`. -/
theorem sum_choose_mul_abs_aCoeff {m n : ℕ} (hn : n ≤ m) :
    ∑ s ∈ range (n + 1), ((m - s).choose (n - s) : ℚ) * |aCoeff s m n| = 1 := by
  have hcid := combinatorialIdentity (m := m) (n := n) (d := n) le_rfl hn
  simp only [↓reduceIte] at hcid
  rw [← hcid]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hs)
  have htsum :
      ∑ t ∈ range (n + 1),
        (-1 : ℚ) ^ (s + t) * (m.choose s : ℚ) * (s.choose t : ℚ) *
          ((2 * m - s).choose n : ℚ)⁻¹ * ((m - s).choose (n - t + m - n) : ℚ) *
          ((m - s).choose (n - t) : ℚ) *
          ((2 * m - 2 * s + 1 : ℚ) / (2 * m - s + 1 : ℚ)) =
      ((m - s).choose (n - s) : ℚ) * |aCoeff s m n| := by
    rw [sum_eq_single s]
    · have hsign : (-1 : ℚ) ^ (s + s) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [Nat.choose_self, show n - s + m - n = m - s by omega, Nat.choose_self,
        abs_aCoeff_of_le (hsn.trans hn)]
      push_cast; rw [hsign]; ring
    · intro t ht hne
      have htn : t ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rcases lt_or_gt_of_ne hne with hts | hst
      · have hlt : m - s < m - t := by omega
        rw [show n - t + m - n = m - t by omega, Nat.choose_eq_zero_of_lt hlt]; simp
      · rw [Nat.choose_eq_zero_of_lt hst]; simp
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hsn)) hnot
  exact htsum.symm

/-- **Coefficient bound (`\label{cor:coefficientsleq1}`, `l.802–813`)**:
for all `s ≤ n ≤ m`, `|aCoeff s m n| ≤ 1`. -/
theorem abs_aCoeff_le_one {s m n : ℕ} (hs : s ≤ n) (hn : n ≤ m) :
    |aCoeff s m n| ≤ 1 := by
  have hsum := sum_choose_mul_abs_aCoeff (m := m) (n := n) hn
  have hsingle : ((m - s).choose (n - s) : ℚ) * |aCoeff s m n| ≤ 1 := by
    rw [← hsum]
    exact single_le_sum (f := fun i ↦ ((m - i).choose (n - i) : ℚ) * |aCoeff i m n|)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (mem_range.mpr (Nat.lt_succ_of_le hs))
  have hch_ge : (1 : ℚ) ≤ ((m - s).choose (n - s) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - s ≤ m - s)
  nlinarith [abs_nonneg (aCoeff s m n)]

/-- Real cast of `sum_choose_mul_abs_aCoeff`. -/
theorem sum_choose_mul_abs_aCoeff_real {m n : ℕ} (hn : n ≤ m) :
    ∑ s ∈ range (n + 1), ((m - s).choose (n - s) : ℝ) * |(aCoeff s m n : ℝ)| = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (sum_choose_mul_abs_aCoeff hn)
  simpa [Rat.cast_abs] using h

/-- Real cast of `abs_aCoeff_le_one`: `|(aCoeff s m n : ℝ)| ≤ 1` for `s ≤ n ≤ m`. -/
theorem abs_aCoeff_real_le_one {s m n : ℕ} (hs : s ≤ n) (hn : n ≤ m) :
    |(aCoeff s m n : ℝ)| ≤ 1 := by
  have h : ((|aCoeff s m n| : ℚ) : ℝ) ≤ (1 : ℚ) := Rat.cast_le.mpr (abs_aCoeff_le_one hs hn)
  simpa [Rat.cast_abs] using h

/-- Complex norm bound for `aCoeff`: `‖(aCoeff s m n : ℂ)‖ ≤ 1` for `s ≤ n ≤ m`. -/
theorem norm_aCoeff_complex_le_one {s m n : ℕ} (hs : s ≤ n) (hn : n ≤ m) :
    ‖((aCoeff s m n : ℚ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_ratCast]
  exact abs_aCoeff_real_le_one hs hn

end Papers.arxiv_2312_12931

end
