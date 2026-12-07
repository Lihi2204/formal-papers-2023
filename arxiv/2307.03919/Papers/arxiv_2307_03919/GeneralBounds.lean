module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPellBinet
public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_03919.Narayana

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic
import Papers.arxiv_2307_03919.KPellTheory
import Papers.arxiv_2307_03919.ReductionLemmas
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.Basic

/-!
# General Diophantine Bounds for Common Terms of Generalized Pell and Narayana Sequences

This module formalizes the general index comparisons, linear form non-vanishing, and Matveev +
Sánchez–Luca polynomial upper bounds in Sections 3.1 and 3.2 of Bibhu Prasad Tripathy and Bijan
Kumar Patel, *"Common terms of generalized Pell and Narayana's cows sequences"*
(`arXiv:2307.03919`).

## Main declarations

* `Papers.arxiv_2307_03919.five_le_of_kPellStdSeq_eq_narayana`: index lower bounds $5 \le n$ and
  $7 \le m$ for any solution $P_n^{(k)} = N_m$ with $k \ge 2$ and $n \ge k + 2$.
* `Papers.arxiv_2307_03919.log_kPellRoot_div_log_supergoldenRatio_bounds`: rational enclosure
  $1.25 < \frac{\log \gamma(k)}{\log \psi} < 2.52$ for all $k \ge 2$.
* `Papers.arxiv_2307_03919.eq_3_14`,
  `Papers.arxiv_2307_03919.mul_lt_of_kPellStdSeq_eq_narayana`: two-sided linear relation
  $1.25 n - 1.5 < m < 2.52 n - 0.52$ and crude bound $0.39 m < n$.
* `Papers.arxiv_2307_03919.lambda1`, `Papers.arxiv_2307_03919.lambda1_def`,
  `Papers.arxiv_2307_03919.abs_lambda1_lt`, `Papers.arxiv_2307_03919.lambda1_ne_zero`:
  the three-term multiplicative form
  $\Lambda_1 = c_\psi^{-1} g_k(\gamma) \gamma^n \psi^{-(m+3)} - 1$, its exponential upper bound
  $|\Lambda_1| < 2.4 \psi^{-m}$, and its unconditional non-vanishing $\Lambda_1 \ne 0$ for all
  $k \ge 2$ and $n \ge k + 2$.
* `Papers.arxiv_2307_03919.lemma_3_1`: polynomial upper bound
  $0.39 m < n < 5.28 \times 10^{16} k^5 (\log k)^3$ via Matveev's lower bound for linear forms in
  three logarithms and the Sánchez–Luca inequality.

## Source correspondence

* `main.tex`:
  - Section 3.1, equation `(3.14)`: `eq_3_14`,
    `mul_lt_of_kPellStdSeq_eq_narayana`.
  - Section 3.2, equations `(3.15)`–`(3.21)` and Lemma 3.1: `lambda1`,
    `abs_lambda1_lt`, `lambda1_ne_zero`, `lemma_3_1`.

## Formalization Notes

* Section 2.2 / Section 3.2: the Narayana Binet exponent shift `m + 2 → m + 3` propagates into
  `lambda1` (`narayana_binet_complex_unshifted_ne_zero` in `Narayana.lean`).
* Section 3.2 (lines 275–279): the source proof of `Λ₁ ≠ 0` assumes `c_α` and `g_k(γ)` yield an
  algebraic-integer contradiction (`not_isIntegral_cAlphaReal`,
  `not_isIntegral_kPellBinetCoeff_two`); `lambda1_ne_zero` repairs the proof via Galois embeddings
  and conjugate-norm estimates.
-/

public section

namespace Papers.arxiv_2307_03919

open Finset NumberField Polynomial Real
open scoped IntermediateField

/-! ### 1. Certified Rational Bounds for Specific Logarithms -/

private lemma log_rat_bounds_of_series {r x : ℚ} (hr : 0 < r) (hx : x = 1 - r⁻¹)
    (hx_nonneg : 0 ≤ x) (hx_lt : x < 1) (n : ℕ) :
    ((∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℚ) + 1)) - x ^ (n + 1) / (1 - x) : ℝ) ≤
        Real.log r ∧
      Real.log r ≤
        ((∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℚ) + 1)) + x ^ (n + 1) / (1 - x) : ℝ) := by
  have hxR_nn : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx_nonneg
  have habs_lt : |(x : ℝ)| < 1 := by rw [abs_of_nonneg hxR_nn]; exact_mod_cast hx_lt
  have hser := Real.abs_log_sub_add_sum_range_le habs_lt n
  rw [abs_of_nonneg hxR_nn] at hser
  have hr_eq : (r : ℝ) = (1 - (x : ℝ))⁻¹ := by
    have hxR : (x : ℝ) = 1 - (r : ℝ)⁻¹ := by exact_mod_cast hx
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hxR, sub_sub_cancel, inv_inv]
  have habs' :
      |(∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) - Real.log (r : ℝ)| ≤
        (x : ℝ) ^ (n + 1) / (1 - (x : ℝ)) := by
    rw [hr_eq, Real.log_inv, sub_neg_eq_add]; exact hser
  rcases abs_sub_le_iff.mp habs' with ⟨h1, h2⟩
  push_cast; exact ⟨by linarith, by linarith⟩

private lemma log_goldenRatio_lt : Real.log Real.goldenRatio < (481218 / 10 ^ 6 : ℝ) := by
  have hsqrt5 : Real.sqrt 5 < (2236068 / 10 ^ 6 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236068 / 10 ^ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ_lt : Real.goldenRatio < ((1618034 / 10 ^ 6 : ℚ) : ℝ) := by
    rw [Real.goldenRatio]; push_cast; linarith
  have hlog_lt := Real.log_lt_log Real.goldenRatio_pos hφ_lt
  have hser := (log_rat_bounds_of_series (r := 1618034 / 10 ^ 6) (x := 309017 / 809017)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 12).2
  have hnum : (((∑ i ∈ Finset.range 12, (309017 / 809017 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)) +
      (309017 / 809017 : ℚ) ^ 13 / (1 - (309017 / 809017 : ℚ)) : ℚ) : ℝ) <
      (481218 / 10 ^ 6 : ℝ) := by norm_num [Finset.sum_range_succ]
  linarith

private lemma lt_log_supergoldenRatio :
    (382244 / 10 ^ 6 : ℝ) < Real.log Real.supergoldenRatio := by
  have hlt : ((1465571 / 10 ^ 6 : ℚ) : ℝ) < Real.supergoldenRatio :=
    Real.lt_supergoldenRatio_iff.mpr (by norm_num)
  have hlog_lt := Real.log_lt_log (by norm_num) hlt
  have hser := (log_rat_bounds_of_series (r := 1465571 / 10 ^ 6) (x := 465571 / 1465571)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 12).1
  have hnum : (382244 / 10 ^ 6 : ℝ) <
      (((∑ i ∈ Finset.range 12, (465571 / 1465571 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)) -
        (465571 / 1465571 : ℚ) ^ 13 / (1 - (465571 / 1465571 : ℚ)) : ℚ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma log_supergoldenRatio_lt :
    Real.log Real.supergoldenRatio < (382251 / 10 ^ 6 : ℝ) := by
  have hlt : Real.supergoldenRatio < ((1465572 / 10 ^ 6 : ℚ) : ℝ) :=
    Real.supergoldenRatio_lt_iff.mpr (by norm_num)
  have hlog_lt := Real.log_lt_log Real.supergoldenRatio_pos hlt
  have hser := (log_rat_bounds_of_series (r := 1465572 / 10 ^ 6) (x := 465572 / 1465572)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 10).2
  have hnum : (((∑ i ∈ Finset.range 10, (465572 / 1465572 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)) +
      (465572 / 1465572 : ℚ) ^ 11 / (1 - (465572 / 1465572 : ℚ)) : ℚ) : ℝ) <
      (382251 / 10 ^ 6 : ℝ) := by norm_num [Finset.sum_range_succ]
  linarith

private lemma log_31_lt : Real.log 31 < (343399 / 10 ^ 5 : ℝ) := by
  have hser := (log_rat_bounds_of_series (r := 32 / 31) (x := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4).1
  have hnum : 5 * Real.log 2 - (343399 / 10 ^ 5 : ℝ) <
      (((∑ i ∈ Finset.range 4, (1 / 32 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)) -
        (1 / 32 : ℚ) ^ 5 / (1 - (1 / 32 : ℚ)) : ℚ) : ℝ) := by
    have := Real.log_two_lt_d9; norm_num [Finset.sum_range_succ] at *; linarith
  have h31 : (31 : ℝ) = 2 ^ 5 * ((32 / 31 : ℚ) : ℝ)⁻¹ := by norm_num
  rw [h31, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_inv]
  push_cast at *; linarith

/-! ### 2. Initial Relation Between `n` and `m` -/

private lemma kPellStdSeq_two_four : Int.kPellStdSeq 2 4 = 12 := by
  have hP := Int.isKPellSequence_kPellStdSeq 2
  have h3 : Int.kPellStdSeq 2 3 = 5 := by
    have h := hP.apply_of_two_le (by norm_num : (2 : ℤ) ≤ 3)
    simp [Finset.Icc_self] at h; omega
  have h4 : Int.kPellStdSeq 2 4 = 12 := by
    have h := hP.apply_of_two_le (by norm_num : (2 : ℤ) ≤ 4)
    simp [Finset.Icc_self, h3] at h; omega
  exact h4

private lemma narayana_six_eq : narayana 6 = 6 := rfl
private lemma narayana_seven_eq : narayana 7 = 9 := rfl
private lemma narayana_eight_eq : narayana 8 = 13 := rfl

/-- Any solution of $P_n^{(k)} = N_m$ with $k \ge 2$ and $n \ge k + 2$ satisfies $5 \le n$ and
$7 \le m$. -/
theorem five_le_of_kPellStdSeq_eq_narayana {k n m : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) : 5 ≤ n ∧ 7 ≤ m := by
  have hn5 : 5 ≤ n := by
    by_contra! hn4
    have hn_eq : n = 4 := by omega
    have hk_eq : k = 2 := by omega
    subst hn_eq hk_eq
    rw [Nat.cast_ofNat, kPellStdSeq_two_four] at hsol
    rcases le_or_gt m 7 with hm7 | hm8
    · have hle : narayana m ≤ 9 := narayana_seven_eq ▸ narayana_mono hm7; omega
    · have hge : 13 ≤ narayana m := narayana_eight_eq ▸ narayana_mono hm8; omega
  refine ⟨hn5, ?_⟩
  have hpow := (kPellRoot_zpow_sub_two_le hk (by omega : (1 : ℤ) ≤ n)).1
  have hpow2 : (8 : ℝ) < Int.kPellRoot k ^ ((n : ℤ) - 2) := by
    have h1 : (8 : ℝ) < Int.kPellRoot k ^ (3 : ℤ) := by
      have h := pow_lt_pow_left₀ (Int.two_lt_kPellRoot hk) (by norm_num) (by omega : 3 ≠ 0)
      norm_num at h; simpa using h
    have h2 := zpow_le_zpow_right₀ (Int.one_lt_kPellRoot hk).le (by omega : (3 : ℤ) ≤ (n : ℤ) - 2)
    linarith
  have hN_nat : 8 < narayana m := by
    have hsolR : (Int.kPellStdSeq k n : ℝ) = narayana m := by exact_mod_cast hsol
    exact_mod_cast (by linarith : (8 : ℝ) < narayana m)
  by_contra! hm6
  have hle : narayana m ≤ 6 := narayana_six_eq ▸ narayana_mono (by omega : m ≤ 6)
  omega

/-- Rational enclosure $1.25 < \frac{\log \gamma(k)}{\log \psi} < 2.52$ on the ratio of
dominant root logarithms for all $k \ge 2$. -/
theorem log_kPellRoot_div_log_supergoldenRatio_bounds {k : ℕ} (hk : 2 ≤ k) :
    (1.25 : ℝ) < Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio ∧
      Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio < 2.52 := by
  have hγ_pos : 0 < Int.kPellRoot k := Int.kPellRoot_pos hk
  have hlogα_pos : 0 < Real.log Real.supergoldenRatio :=
    Real.log_pos Real.one_lt_supergoldenRatio
  refine ⟨(lt_div_iff₀ hlogα_pos).mpr ?_, (div_lt_iff₀ hlogα_pos).mpr ?_⟩
  · have hlog2_lt := Real.log_lt_log (by norm_num) (Int.two_lt_kPellRoot hk)
    linarith [Real.log_two_gt_d9, log_supergoldenRatio_lt]
  · have hlogγ_lt : Real.log (Int.kPellRoot k) < 2 * Real.log Real.goldenRatio := by
      have hlt := Real.log_lt_log hγ_pos (Int.kPellRoot_lt_goldenRatio_sq hk)
      rwa [Real.log_pow, Nat.cast_ofNat] at hlt
    linarith [log_goldenRatio_lt, lt_log_supergoldenRatio]

/-- Two-sided linear relation $1.25 n - 1.5 < m < 2.52 n - 0.52$ between the indices $(n, m)$ of
any solution $P_n^{(k)} = N_m$ with $k \ge 2$ and $n \ge k + 2$. -/
theorem eq_3_14 {k n m : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    1.25 * (n : ℝ) - 1.5 < (m : ℝ) ∧ (m : ℝ) < 2.52 * (n : ℝ) - 0.52 := by
  obtain ⟨hn5, hm7⟩ := five_le_of_kPellStdSeq_eq_narayana hk hn hsol
  obtain ⟨hr_lo, hr_hi⟩ := log_kPellRoot_div_log_supergoldenRatio_bounds hk
  set γ : ℝ := Int.kPellRoot k
  set α : ℝ := Real.supergoldenRatio
  have hγ_pos : 0 < γ := Int.kPellRoot_pos hk
  have hα_pos : 0 < α := Real.supergoldenRatio_pos
  have hlogα_pos : 0 < Real.log α := Real.log_pos Real.one_lt_supergoldenRatio
  have hP := kPellRoot_zpow_sub_two_le hk (by omega : (1 : ℤ) ≤ n)
  have hN := narayana_growth_bounds (by omega : 1 ≤ m)
  have hsolR : (Int.kPellStdSeq k n : ℝ) = (narayana m : ℝ) := by exact_mod_cast hsol
  have hn5R : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  refine ⟨?_, ?_⟩
  · have hpow_le : γ ^ ((n : ℝ) - 2) ≤ α ^ ((m : ℝ) - 1) := by
      have h1 : γ ^ ((n : ℝ) - 2) = γ ^ ((n : ℤ) - 2) := by
        rw [← Real.rpow_intCast γ ((n : ℤ) - 2)]; congr 1; push_cast; ring
      linarith [hP.1, hN.2]
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hγ_pos _) hpow_le
    rw [Real.log_rpow hγ_pos, Real.log_rpow hα_pos] at hlog_le
    have hdiv_le : ((n : ℝ) - 2) * (Real.log γ / Real.log α) ≤ (m : ℝ) - 1 := by
      rw [mul_div_assoc', div_le_iff₀ hlogα_pos]; linarith
    linarith [mul_lt_mul_of_pos_left hr_lo (by linarith : (0 : ℝ) < n - 2)]
  · have hpow_le : α ^ ((m : ℝ) - 2) ≤ γ ^ ((n : ℝ) - 1) := by
      have h1 : γ ^ ((n : ℝ) - 1) = γ ^ ((n : ℤ) - 1) := by
        rw [← Real.rpow_intCast γ ((n : ℤ) - 1)]; congr 1; push_cast; ring
      linarith [hN.1, hP.2]
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hα_pos _) hpow_le
    rw [Real.log_rpow hα_pos, Real.log_rpow hγ_pos] at hlog_le
    have hdiv_le : (m : ℝ) - 2 ≤ ((n : ℝ) - 1) * (Real.log γ / Real.log α) := by
      rw [mul_div_assoc', le_div_iff₀ hlogα_pos]; linarith
    linarith [mul_lt_mul_of_pos_left hr_hi (by linarith : (0 : ℝ) < n - 1)]

/-- Crude linear lower bound $0.39 m < n$ for any solution $P_n^{(k)} = N_m$ with $k \ge 2$ and
$n \ge k + 2$. -/
theorem mul_lt_of_kPellStdSeq_eq_narayana {k n m : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) : 0.39 * (m : ℝ) < (n : ℝ) := by
  linarith [(eq_3_14 hk hn hsol).2]

/-! ### 3. The Linear Form `Λ₁`, Upper Bound, and Non-Vanishing -/

/-- Three-term multiplicative linear form
$\Lambda_1 = c_\psi^{-1} g_k(\gamma(k)) \gamma(k)^n \psi^{-(m+3)} - 1$. -/
@[expose] noncomputable def lambda1 (k n m : ℕ) : ℝ :=
  cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k) *
    Int.kPellRoot k ^ (n : ℤ) * Real.supergoldenRatio ^ (-(m + 3 : ℤ)) - 1

/-- Definitional formula for `lambda1`. -/
theorem lambda1_def (k n m : ℕ) :
    lambda1 k n m =
      cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k) *
        Int.kPellRoot k ^ (n : ℤ) * Real.supergoldenRatio ^ (-(m + 3 : ℤ)) - 1 :=
  rfl

/-- Exponential upper bound $|\Lambda_1| < 2.4 \psi^{-m}$ for any solution $P_n^{(k)} = N_m$ with
$k \ge 2$. -/
theorem abs_lambda1_lt {k n m : ℕ} (hk : 2 ≤ k)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    |lambda1 k n m| < 2.4 * Real.supergoldenRatio ^ (-(m : ℤ)) := by
  set γ : ℝ := Int.kPellRoot k
  set α : ℝ := Real.supergoldenRatio
  have hα_pos : 0 < α := Real.supergoldenRatio_pos
  have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
  have h1 := abs_kPellStdSeq_sub_binet_lt_half hk (n : ℤ)
  have h2 := abs_sub_cAlphaReal_mul_pow_lt_half m
  have hsolR : (Int.kPellStdSeq k n : ℝ) = (narayana m : ℝ) := by exact_mod_cast hsol
  have hdiff_lt : |Int.kPellBinetCoeff k γ * γ ^ (n : ℤ) - cAlphaReal * α ^ (m + 3)| < 1 := by
    rcases abs_sub_lt_iff.mp h1 with ⟨h1a, h1b⟩
    rcases abs_sub_lt_iff.mp h2 with ⟨h2a, h2b⟩
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hden_pos : 0 < cAlphaReal * α ^ (m + 3) := mul_pos hc_pos (pow_pos hα_pos (m + 3))
  have hdiv_eq :
      lambda1 k n m =
        (Int.kPellBinetCoeff k γ * γ ^ (n : ℤ) - cAlphaReal * α ^ (m + 3)) /
          (cAlphaReal * α ^ (m + 3)) := by
    rw [lambda1_def]
    have hpow : α ^ (-(m + 3 : ℤ)) = (α ^ (m + 3))⁻¹ := by
      rw [zpow_neg, ← zpow_natCast]; norm_cast
    rw [hpow]
    field_simp [hc_pos.ne', (pow_pos hα_pos (m + 3)).ne']; rfl
  have habs_div : |lambda1 k n m| < 1 / (cAlphaReal * α ^ (m + 3)) := by
    rw [hdiv_eq, abs_div, abs_of_pos hden_pos]
    exact div_lt_div_of_pos_right hdiff_lt hden_pos
  have hid_rhs :
      1 / (cAlphaReal * α ^ (m + 3)) = (1 + 2 * α ^ (-3 : ℤ)) * α ^ (-(m : ℤ)) := by
    rw [cAlphaReal_def, pow_add α m 3, zpow_neg, zpow_neg, zpow_ofNat, zpow_natCast]
    change 1 / (1 / (α ^ 3 + 2) * (α ^ m * α ^ 3)) = (1 + 2 * (α ^ 3)⁻¹) * (α ^ m)⁻¹
    field_simp [hα_pos.ne']
  have hcoeff_lt : 1 + 2 * α ^ (-3 : ℤ) < 2.4 := by
    have h75 : (7 : ℝ) / 5 < α := Real.seven_fifths_lt_supergoldenRatio
    have hpow3 : ((7 : ℝ) / 5) ^ 3 < α ^ 3 := pow_lt_pow_left₀ h75 (by norm_num) (by omega)
    rw [zpow_neg, zpow_ofNat]
    have hinv : (α ^ 3)⁻¹ < (((7 : ℝ) / 5) ^ 3)⁻¹ := inv_strictAnti₀ (by norm_num) hpow3
    linarith
  have hm_pos : 0 < α ^ (-(m : ℤ)) := zpow_pos hα_pos _
  rw [hid_rhs] at habs_div
  exact habs_div.trans (mul_lt_mul_of_pos_right hcoeff_lt hm_pos)

private lemma nat_pow_three_mul_sub_ge {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (3 * m - 1) ≤ 2 ^ (3 * m) - 3 * m := by
  suffices h : 3 * m ≤ 2 ^ (3 * m - 1) by
    have hsplit : 2 ^ (3 * m) = 2 ^ (3 * m - 1) + 2 ^ (3 * m - 1) := by
      have h1 : 3 * m = (3 * m - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      ring
    omega
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : 3 * (m + 1) - 1 = (3 * m - 1) + 3 := by omega
    rw [h1, pow_add]; omega

private lemma nat_three_mul_pow_thirtyone_lt {m : ℕ} (hm : 2 ≤ m) :
    3 * m * 31 ^ m < 2 ^ (3 * m - 1) * 4 ^ (3 * m - 1) := by
  rw [← mul_pow]
  suffices h : 8 * (3 * m * 31 ^ m) < 512 ^ m by
    have hpow : 8 * (2 * 4) ^ (3 * m - 1) = 512 ^ m := by
      have h1 : (3 * m - 1) + 1 = 3 * m := by omega
      rw [show (2 * 4 : ℕ) = 8 by norm_num, ← pow_succ', h1, pow_mul]; norm_num
    omega
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hm_le : 3 * (m + 1) ≤ 2 * (3 * m) := by omega
    calc
      8 * (3 * (m + 1) * 31 ^ (m + 1))
          = 8 * (3 * (m + 1) * (31 ^ m * 31)) := by rw [pow_succ]
      _ ≤ 8 * (2 * (3 * m) * (31 ^ m * 31)) := by gcongr
      _ = 62 * (8 * (3 * m * 31 ^ m)) := by ring
      _ < 62 * 512 ^ m := by gcongr
      _ ≤ 512 * 512 ^ m := by omega
      _ = 512 ^ (m + 1) := (pow_succ' 512 m).symm

private lemma norm_three_conjugate_lower_bound {z : ℂ}
    (hz : aeval z (Int.kPellCharPoly 3) = 0) (hne : z ≠ (Int.kPellRoot 3 : ℂ)) :
    (9 : ℝ) / 4 < ‖z ^ 4 - z ^ 2 - 3‖ := by
  have hk : (2 : ℕ) ≤ 3 := by norm_num
  set γ : ℝ := Int.kPellRoot 3
  have hγ_pos : 0 < γ := Int.kPellRoot_pos hk
  have hγ_gt2 : 2 < γ := Int.two_lt_kPellRoot hk
  have hγ_lt3 : γ < 3 := Int.kPellRoot_lt_three hk
  have hγ_eq : γ ^ 3 - 2 * γ ^ 2 - γ - 1 = 0 := by
    have h := Int.aeval_kPellRoot hk
    rw [Int.aeval_kPellCharPoly_eq (by norm_num)] at h
    simp [Finset.sum_range_succ] at h; linear_combination h
  have hγ_inv : γ ^ 2 - 2 * γ - 1 = γ⁻¹ := by field_simp [hγ_pos.ne']; linarith
  have hz_eq : z ^ 3 - 2 * z ^ 2 - z - 1 = 0 := by
    have h := hz
    rw [Int.aeval_kPellCharPoly_eq (by norm_num)] at h
    simp [Finset.sum_range_succ] at h; linear_combination h
  have hfac : (z - (γ : ℂ)) * (z ^ 2 + ((γ : ℂ) - 2) * z + ((γ⁻¹ : ℝ) : ℂ)) = 0 := by
    have hinvC : ((γ⁻¹ : ℝ) : ℂ) = (γ : ℂ) ^ 2 - 2 * (γ : ℂ) - 1 := by
      rw [← hγ_inv]; push_cast; ring
    rw [hinvC]
    have hcalc : (z - (γ : ℂ)) * (z ^ 2 + ((γ : ℂ) - 2) * z + ((γ : ℂ) ^ 2 - 2 * (γ : ℂ) - 1)) =
        (z ^ 3 - 2 * z ^ 2 - z - 1) - ((γ ^ 3 - 2 * γ ^ 2 - γ - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcalc, hz_eq, hγ_eq]; simp
  have hquad : z ^ 2 + ((γ : ℂ) - 2) * z + ((γ⁻¹ : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hre := congr_arg Complex.re hquad
  have him := congr_arg Complex.im hquad
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, sub_zero,
    Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im] at hre him
  have him_fac : z.im * (2 * z.re + (γ - 2)) = 0 := by linarith
  have hdisc : (γ - 2) ^ 2 - 4 * γ⁻¹ < 0 := by
    have h1 : (γ - 2) ^ 2 < 1 := by nlinarith
    have h2 : (1 : ℝ) < 4 * γ⁻¹ := by rw [mul_comm, inv_mul_eq_div, lt_div_iff₀ hγ_pos]; linarith
    linarith
  have hzim_ne : z.im ≠ 0 := by
    intro h0; rw [h0] at hre
    have hsq : (2 * z.re + (γ - 2)) ^ 2 = (γ - 2) ^ 2 - 4 * γ⁻¹ := by linarith
    nlinarith [sq_nonneg (2 * z.re + (γ - 2))]
  have hlin : 2 * z.re + (γ - 2) = 0 := (mul_eq_zero.mp him_fac).resolve_left hzim_ne
  have hnorm_sq : ‖z‖ ^ 2 = γ⁻¹ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination -hre + z.re * hlin
  have h2 : ‖z‖ ^ 2 < 1 / 2 := by rw [hnorm_sq, inv_lt_comm₀ hγ_pos (by norm_num)]; linarith
  have h4 : ‖z‖ ^ 4 < 1 / 4 := by nlinarith
  have h3 : (3 : ℝ) = ‖(z ^ 4 - z ^ 2 - 3) - (z ^ 4 - z ^ 2)‖ := by
    rw [show (z ^ 4 - z ^ 2 - 3) - (z ^ 4 - z ^ 2) = (-3 : ℂ) by ring, norm_neg,
      Complex.norm_ofNat]
  have htri1 := h3 ▸ norm_sub_le (z ^ 4 - z ^ 2 - 3) (z ^ 4 - z ^ 2)
  have htri2 : ‖z ^ 4 - z ^ 2‖ ≤ ‖z ^ 4‖ + ‖z ^ 2‖ := norm_sub_le _ _
  rw [norm_pow, norm_pow] at htri2
  linarith

private lemma seven_thirds_lt_kPellRoot_three : (7 : ℝ) / 3 < Int.kPellRoot 3 := by
  have hk : (2 : ℕ) ≤ 3 := by norm_num
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hroot := Int.aeval_kPellRoot hk
    rw [heq, Int.aeval_kPellCharPoly_eq (by norm_num)] at hroot
    simp [Finset.sum_range_succ] at hroot; norm_num at hroot
  · have h1 : aeval ((7 : ℝ) / 3) (Int.kPellCharPoly 3) < 0 := by
      rw [Int.aeval_kPellCharPoly_eq (by norm_num)]
      simp [Finset.sum_range_succ]; norm_num
    have h2 : aeval (Int.kPellRoot 3) (Int.kPellCharPoly 3) = 0 := Int.aeval_kPellRoot hk
    set f : ℝ → ℝ := fun x ↦ 1 - 2 * x⁻¹ - (x⁻¹ ^ 3 + x⁻¹ ^ 2)
    have hf_eq : ∀ x : ℝ, x ≠ 0 → aeval x (Int.kPellCharPoly 3) = x ^ 3 * f x := by
      intro x hx
      rw [Int.aeval_kPellCharPoly_eq (by norm_num)]
      simp [Finset.sum_range_succ, f]; field_simp [hx]
    have hγ_pos : 0 < Int.kPellRoot 3 := Int.kPellRoot_pos hk
    rw [hf_eq _ hγ_pos.ne'] at h2
    have hfγ : f (Int.kPellRoot 3) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 3 hγ_pos.ne')
    have hinv : ((7 : ℝ) / 3)⁻¹ < (Int.kPellRoot 3)⁻¹ := inv_strictAnti₀ hγ_pos hlt
    have hinv_pos : (0 : ℝ) < ((7 : ℝ) / 3)⁻¹ := by norm_num
    have hpow2 : ((7 : ℝ) / 3)⁻¹ ^ 2 < (Int.kPellRoot 3)⁻¹ ^ 2 :=
      pow_lt_pow_left₀ hinv hinv_pos.le (by omega)
    have hpow3 : ((7 : ℝ) / 3)⁻¹ ^ 3 < (Int.kPellRoot 3)⁻¹ ^ 3 :=
      pow_lt_pow_left₀ hinv hinv_pos.le (by omega)
    have hf73 : 0 < f ((7 : ℝ) / 3) := by dsimp [f] at hfγ ⊢; linarith
    have hpos73 : 0 < aeval ((7 : ℝ) / 3) (Int.kPellCharPoly 3) := by
      rw [hf_eq _ (by norm_num)]; exact mul_pos (by norm_num) hf73
    linarith

private lemma aeval_embedding_kPellCharPoly {k : ℕ} (hk : 2 ≤ k)
    (σ : ℚ⟮Int.kPellRoot k⟯ →ₐ[ℚ] ℂ) :
    aeval (σ (IntermediateField.AdjoinSimple.gen ℚ (Int.kPellRoot k)))
      (Int.kPellCharPoly k) = 0 := by
  let γ : ℝ := Int.kPellRoot k
  let γK : ℚ⟮γ⟯ := IntermediateField.AdjoinSimple.gen ℚ γ
  have h1 : aeval γK (Int.kPellCharPoly k) = 0 := by
    apply (algebraMap ℚ⟮γ⟯ ℝ).injective
    rw [map_zero, Int.aeval_kPellCharPoly_eq (by omega)]
    simp only [map_sub, map_mul, map_pow, map_sum, map_ofNat]
    have h := Int.aeval_kPellRoot hk
    rwa [Int.aeval_kPellCharPoly_eq (by omega)] at h
  have h2 := congr_arg σ h1
  rw [map_zero] at h2
  rw [Int.aeval_kPellCharPoly_eq (by omega)] at h2 ⊢
  simpa only [map_sub, map_mul, map_pow, map_sum, map_ofNat] using h2

private lemma lambda1_ne_zero_of_notMem {k n m : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hbinet : Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n =
      cAlphaReal * Real.supergoldenRatio ^ (m + 3))
    (hnotMem : Real.supergoldenRatio ∉ (ℚ⟮Int.kPellRoot k⟯ : IntermediateField ℚ ℝ)) :
    False := by
  set γ : ℝ := Int.kPellRoot k
  set α : ℝ := Real.supergoldenRatio
  set K : IntermediateField ℚ ℝ := ℚ⟮γ⟯
  let P : K[X] := Polynomial.supergoldenPoly.map (algebraMap ℤ K)
  have hP_mon : P.Monic := Polynomial.monic_supergoldenPoly.map (algebraMap ℤ K)
  have hP_deg : P.natDegree = 3 := by
    rw [Polynomial.monic_supergoldenPoly.natDegree_map, Polynomial.natDegree_supergoldenPoly]
  have hP_no_root : ∀ r : K, ¬ P.IsRoot r := by
    intro r hr
    have hrR : (r : ℝ) ^ 3 = (r : ℝ) ^ 2 + 1 := by
      have h1 : aeval (r : ℝ) Polynomial.supergoldenPoly = 0 := by
        have h2 : aeval r Polynomial.supergoldenPoly = 0 := by
          rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
        change aeval (algebraMap K ℝ r) Polynomial.supergoldenPoly = 0
        rw [Polynomial.aeval_algebraMap_apply, h2, map_zero]
      rw [Polynomial.supergoldenPoly_def] at h1
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at h1; linarith
    have hreq : (r : ℝ) = α := Real.pow_three_eq_sq_add_one_iff.mp hrR
    exact hnotMem (hreq ▸ r.prop)
  have hP_irred : Irreducible P :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hP_deg]; decide) hP_no_root
  have hP_aeval : aeval α P = 0 := by
    have h1 := Polynomial.aeval_supergoldenRatio_supergoldenPoly
    rw [Polynomial.supergoldenPoly_def] at h1
    simpa only [P, Polynomial.supergoldenPoly_def, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_sub, map_pow, Polynomial.aeval_X, map_one]
      using h1
  have hminpoly_α : minpoly K α = P :=
    (minpoly.eq_of_irreducible_of_monic hP_irred hP_aeval hP_mon).symm
  have hint_αK : IsIntegral K α := ⟨P, hP_mon, hP_aeval⟩
  let pb : PowerBasis K K⟮α⟯ := IntermediateField.adjoin.powerBasis hint_αK
  let _ : Algebra K ℂ := RingHom.toAlgebra (Complex.ofRealHom.comp K.val.toRingHom)
  have hroot_conj : aeval Complex.supergoldenConj (minpoly K pb.gen) = 0 := by
    have hmin_gen : minpoly K pb.gen = P := by
      rw [IntermediateField.adjoin.powerBasis_gen hint_αK, ← hminpoly_α,
        ← IntermediateField.AdjoinSimple.algebraMap_gen K α]
      exact (minpoly.algHom_eq (IsScalarTower.toAlgHom K K⟮α⟯ ℝ) K⟮α⟯.val.injective _).symm
    rw [hmin_gen]
    have hconj : Complex.supergoldenConj ^ 3 - Complex.supergoldenConj ^ 2 - 1 = 0 := by
      have h := Complex.supergoldenConj_sq_add
      have h1 : Complex.supergoldenConj ^ 3 - Complex.supergoldenConj ^ 2 - 1 =
          (Complex.supergoldenConj - (Real.supergoldenRatio : ℂ)) *
            (Complex.supergoldenConj ^ 2 + ((Real.supergoldenRatio - 1 : ℝ) : ℂ) *
              Complex.supergoldenConj + ((Real.supergoldenRatio⁻¹ : ℝ) : ℂ)) := by
        have hne : (Real.supergoldenRatio : ℂ) ≠ 0 := by
          exact_mod_cast Real.supergoldenRatio_ne_zero
        have hcube : (Real.supergoldenRatio : ℂ) ^ 3 = (Real.supergoldenRatio : ℂ) ^ 2 + 1 := by
          exact_mod_cast Real.supergoldenRatio_cube
        push_cast; field_simp [hne]; linear_combination Complex.supergoldenConj * hcube
      rw [h1, h, mul_zero]
    simpa [P, Polynomial.supergoldenPoly_def] using hconj
  let σ : K⟮α⟯ →ₐ[K] ℂ := pb.lift Complex.supergoldenConj hroot_conj
  have hσ_α : σ pb.gen = Complex.supergoldenConj := pb.lift_gen Complex.supergoldenConj hroot_conj
  let γK : K := IntermediateField.AdjoinSimple.gen ℚ γ
  let γL : K⟮α⟯ := algebraMap K K⟮α⟯ γK
  let αL : K⟮α⟯ := pb.gen
  have hγL_coe : (γL : ℝ) = γ := IntermediateField.AdjoinSimple.algebraMap_gen ℚ γ
  have hαL_coe : (αL : ℝ) = α := IntermediateField.AdjoinSimple.algebraMap_gen K α
  have hσ_γL : σ γL = (γ : ℂ) := by
    rw [AlgHom.commutes]
    change Complex.ofRealHom ((algebraMap ℚ⟮γ⟯ ℝ) (IntermediateField.AdjoinSimple.gen ℚ γ)) =
      (γ : ℂ)
    rw [IntermediateField.AdjoinSimple.algebraMap_gen ℚ γ]; rfl
  have hσ_binet : σ (Int.kPellBinetCoeff k γL) = ((Int.kPellBinetCoeff k γ : ℝ) : ℂ) := by
    rw [Int.kPellBinetCoeff_def, Int.kPellBinetCoeff_def]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one,
      hσ_γL]
    push_cast; rfl
  have hσ_cα : σ (1 / (αL ^ 3 + 2)) = cBeta := by
    rw [cBeta_def, cNarayana_def]
    simp only [map_div₀, map_one, map_add, map_pow, map_ofNat]
    rw [hσ_α]
  have heq_L : Int.kPellBinetCoeff k γL * γL ^ n = (1 / (αL ^ 3 + 2)) * αL ^ (m + 3) := by
    apply (algebraMap K⟮α⟯ ℝ).injective
    simp only [map_mul, map_pow, map_div₀, map_one, map_add, map_ofNat]
    have hbinet_L : (algebraMap K⟮α⟯ ℝ) (Int.kPellBinetCoeff k γL) =
        Int.kPellBinetCoeff k γ := by
      rw [Int.kPellBinetCoeff_def, Int.kPellBinetCoeff_def]
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one]
      have hγL_alg : (algebraMap K⟮α⟯ ℝ) γL = γ := hγL_coe
      rw [hγL_alg]
    change (algebraMap K⟮α⟯ ℝ) (Int.kPellBinetCoeff k γL) * (γL : ℝ) ^ n =
      (1 / ((αL : ℝ) ^ 3 + 2)) * (αL : ℝ) ^ (m + 3)
    rw [hbinet_L, hγL_coe, hαL_coe, ← cAlphaReal_def]
    exact hbinet
  have heq_C := congrArg σ heq_L
  rw [map_mul, map_pow, map_mul, map_pow, hσ_binet, hσ_γL, hσ_cα, hσ_α] at heq_C
  have hnorm_eq := congrArg norm heq_C
  rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real] at hnorm_eq
  have hlhs_gt : 4 < ‖Int.kPellBinetCoeff k γ‖ * ‖γ‖ ^ n := by
    have hg_gt : (0.276 : ℝ) < ‖Int.kPellBinetCoeff k γ‖ := by
      rw [Real.norm_of_nonneg (Int.kPellBinetCoeff_kPellRoot_pos hk).le]
      exact kPellBinetCoeff_kPellRoot_gt hk
    have hγ_gt : (2 : ℝ) < ‖γ‖ := by
      rw [Real.norm_of_nonneg (Int.kPellRoot_pos hk).le]; exact Int.two_lt_kPellRoot hk
    have hn4 : 4 ≤ n := by omega
    have hpow_gt : (16 : ℝ) < ‖γ‖ ^ n := by
      have h1 : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn4
      have h2 : (2 : ℝ) ^ n < ‖γ‖ ^ n := pow_lt_pow_left₀ hγ_gt (by norm_num) (by omega)
      linarith
    nlinarith
  have hrhs_lt : ‖cBeta‖ * ‖Complex.supergoldenConj‖ ^ (m + 3) < 1 / 2 := by
    have hc_lt : ‖cBeta‖ < 1 / 2 := norm_cBeta_lt_half
    have hpow_le : ‖Complex.supergoldenConj‖ ^ (m + 3) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) Complex.norm_supergoldenConj_lt_one.le
    nlinarith [norm_nonneg cBeta, pow_nonneg (norm_nonneg Complex.supergoldenConj) (m + 3)]
  linarith

private lemma prod_erase_gt_of_forall_gt {ι : Type*} (s : Finset ι)
    (hne : s.Nonempty) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x ∈ s, c < f x) :
    c ^ s.card < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    have hfa : c < f a := hf a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hfa
    · exact mul_lt_mul'' hfa (ih hs fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        hc (pow_nonneg hc _)

private lemma norm_kPellBinetDenom_gt {k q : ℕ} (hk : 2 ≤ k) (hq_pos : 1 ≤ q) (hk_eq : k = 3 * q)
    (hnorm_γ : |Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ (Int.kPellRoot k))| = 1) :
    (k : ℝ) * 31 ^ q <
      ‖(Algebra.norm ℚ
        (((k : ℚ⟮Int.kPellRoot k⟯) + 1) *
            (IntermediateField.AdjoinSimple.gen ℚ (Int.kPellRoot k)) ^ 2 -
          3 * (k : ℚ⟮Int.kPellRoot k⟯) *
            (IntermediateField.AdjoinSimple.gen ℚ (Int.kPellRoot k)) +
          ((k : ℚ⟮Int.kPellRoot k⟯) - 1)) : ℂ)‖ := by
  classical
  set γ : ℝ := Int.kPellRoot k
  set K : IntermediateField ℚ ℝ := ℚ⟮γ⟯
  have hint_γ : IsIntegral ℚ γ := (isIntegral_kPellRoot hk).tower_top
  have hfd_K : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint_γ
  let pbγ : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hint_γ
  let γK : K := pbγ.gen
  have hgen : IntermediateField.AdjoinSimple.gen ℚ γ = γK :=
    (IntermediateField.adjoin.powerBasis_gen hint_γ).symm
  have hγK_coe : (γK : ℝ) = γ := IntermediateField.AdjoinSimple.algebraMap_gen ℚ γ
  let D : K := ((k : K) + 1) * γK ^ 2 - 3 * (k : K) * γK + ((k : K) - 1)
  change (k : ℝ) * 31 ^ q < ‖(Algebra.norm ℚ D : ℂ)‖
  have hnorm_D_eq : ‖(Algebra.norm ℚ D : ℂ)‖ =
      ∏ σ : K →ₐ[ℚ] ℂ, ‖(σ γK) ^ (k + 1) - (σ γK) ^ (k - 1) - (k : ℂ)‖ := by
    have hγ_prod : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ γK‖) = 1 := by
      rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ γK, eq_ratCast, Complex.norm_ratCast,
        ← hgen]
      exact_mod_cast hnorm_γ
    rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings ℚ ℂ D, norm_prod]
    have h1 : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ D‖) =
        (∏ σ : K →ₐ[ℚ] ℂ, ‖σ γK‖ ^ (k - 1)) * (∏ σ : K →ₐ[ℚ] ℂ, ‖σ D‖) := by
      rw [Finset.prod_pow, hγ_prod, one_pow, one_mul]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    rw [← norm_pow, ← norm_mul]
    congr 1
    have hquad := Int.pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk
      (aeval_embedding_kPellCharPoly hk σ)
    rw [show IntermediateField.AdjoinSimple.gen ℚ (Int.kPellRoot k) = γK from hgen] at hquad
    have hσD : σ D = ((k : ℂ) + 1) * (σ γK) ^ 2 - 3 * (k : ℂ) * (σ γK) + ((k : ℂ) - 1) := by
      simp only [D, map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one]
    have hk1 : (σ γK) ^ (k + 1) = (σ γK) ^ (k - 1) * (σ γK) ^ 2 := by
      rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
    rw [hσD, hk1]; linear_combination (k : ℂ) * hquad
  let σ₀ : K →ₐ[ℚ] ℂ :=
    { toRingHom := Complex.ofRealHom.comp K.val.toRingHom
      commutes' := fun r ↦ by simp }
  have hσ₀_γ : σ₀ γK = (γ : ℂ) := by
    change Complex.ofRealHom (γK : ℝ) = (γ : ℂ); rw [hγK_coe]; rfl
  have hσ_ne : ∀ σ ∈ Finset.univ.erase σ₀, σ γK ≠ (γ : ℂ) := fun σ hσ heq ↦
    (Finset.mem_erase.mp hσ).1 (pbγ.algHom_ext (heq.trans hσ₀_γ.symm))
  have hcard : (Finset.univ.erase σ₀ : Finset (K →ₐ[ℚ] ℂ)).card = k - 1 := by
    have huniv : Fintype.card (K →ₐ[ℚ] ℂ) = k := by
      rw [AlgHom.card ℚ K ℂ, IntermediateField.adjoin.finrank hint_γ, minpoly_rat_kPellRoot hk,
        (Int.monic_kPellCharPoly k).natDegree_map, Int.natDegree_kPellCharPoly k]
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, huniv]
  have hsplit_prod := Finset.mul_prod_erase (Finset.univ : Finset (K →ₐ[ℚ] ℂ))
    (fun σ ↦ ‖(σ γK) ^ (k + 1) - (σ γK) ^ (k - 1) - (k : ℂ)‖) (Finset.mem_univ σ₀)
  rw [hnorm_D_eq, ← hsplit_prod]
  rcases eq_or_lt_of_le hq_pos with hq1 | hq2
  · have hk3 : k = 3 := by omega
    subst hk3
    have hq1' : q = 1 := by omega
    subst hq1'
    have hσ₀_gt : (21 : ℝ) < ‖(σ₀ γK) ^ (3 + 1) - (σ₀ γK) ^ (3 - 1) - ((3 : ℕ) : ℂ)‖ := by
      rw [hσ₀_γ]
      have h73 : (7 : ℝ) / 3 < γ := seven_thirds_lt_kPellRoot_three
      have h2 : (49 : ℝ) / 9 < γ ^ 2 := by nlinarith
      have hval : (21 : ℝ) < γ ^ 4 - γ ^ 2 - 3 := by
        nlinarith [sq_nonneg (γ ^ 2 - 49 / 9)]
      have hcast : ((γ : ℂ) ^ (3 + 1) - (γ : ℂ) ^ (3 - 1) - ((3 : ℕ) : ℂ)) =
          ((γ ^ 4 - γ ^ 2 - 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hval
    have hconj_gt : ∀ σ ∈ Finset.univ.erase σ₀,
        (9 : ℝ) / 4 < ‖(σ γK) ^ (3 + 1) - (σ γK) ^ (3 - 1) - ((3 : ℕ) : ℂ)‖ := fun σ hσ ↦ by
      have haev : aeval (σ γK) (Int.kPellCharPoly 3) = 0 := by
        have h := aeval_embedding_kPellCharPoly hk σ
        rwa [show IntermediateField.AdjoinSimple.gen ℚ (Int.kPellRoot 3) = γK from hgen] at h
      simpa using norm_three_conjugate_lower_bound haev (hσ_ne σ hσ)
    have hprod_conj := prod_erase_gt_of_forall_gt (Finset.univ.erase σ₀)
      (Finset.card_pos.mp (by omega)) _ (by norm_num) hconj_gt
    rw [hcard] at hprod_conj
    norm_num at hσ₀_gt hprod_conj ⊢
    nlinarith
  · have hk6 : 6 ≤ k := by omega
    have hσ₀_gt : ((2 ^ (k - 1) : ℕ) : ℝ) <
        ‖(σ₀ γK) ^ (k + 1) - (σ₀ γK) ^ (k - 1) - (k : ℂ)‖ := by
      rw [hσ₀_γ]
      have hval_gt : ((2 ^ (k - 1) : ℕ) : ℝ) < γ ^ (k + 1) - γ ^ (k - 1) - (k : ℝ) := by
        have hpow_gt : ((2 ^ k : ℕ) : ℝ) < γ ^ k := by
          exact_mod_cast pow_lt_pow_left₀ (Int.two_lt_kPellRoot hk) (by norm_num) (by omega)
        have hk1 : γ ^ (k + 1) - γ ^ (k - 1) = γ ^ (k - 1) * (γ ^ 2 - 1) := by
          rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
        have h2 : γ ^ k < γ ^ (k + 1) - γ ^ (k - 1) := by
          have hγ2 : (2 : ℝ) < γ := Int.two_lt_kPellRoot hk
          have hk_mul : γ ^ k = γ ^ (k - 1) * γ := by
            rw [← pow_succ, show (k - 1) + 1 = k by omega]
          have hpos : 0 < γ ^ (k - 1) := pow_pos (Int.kPellRoot_pos hk) (k - 1)
          nlinarith
        have hle_nat : 2 ^ (k - 1) ≤ 2 ^ k - k := by
          simpa [← hk_eq] using nat_pow_three_mul_sub_ge hq2
        have hnat : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) - (k : ℝ) := by
          have hle_k : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
          have hsum : ((2 ^ (k - 1) : ℕ) : ℝ) + (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ^ (k - 1) + k ≤ 2 ^ k)
          linarith
        linarith
      have hcast : ((γ : ℂ) ^ (k + 1) - (γ : ℂ) ^ (k - 1) - (k : ℂ)) =
          ((γ ^ (k + 1) - γ ^ (k - 1) - (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ (k - 1))])]
      exact hval_gt
    have hconj_gt : ∀ σ ∈ Finset.univ.erase σ₀,
        (4 : ℝ) < ‖(σ γK) ^ (k + 1) - (σ γK) ^ (k - 1) - (k : ℂ)‖ := by
      intro σ hσ
      have hlt1 := norm_kPellCharPoly_root_lt_one hk (aeval_embedding_kPellCharPoly hk σ)
        (hσ_ne σ hσ)
      have htri1 : (k : ℝ) ≤
          ‖(σ γK) ^ (k + 1) - (σ γK) ^ (k - 1) - (k : ℂ)‖ +
            ‖(σ γK) ^ (k + 1) - (σ γK) ^ (k - 1)‖ := by
        simpa using norm_sub_le ((σ γK) ^ (k + 1) - (σ γK) ^ (k - 1) - (k : ℂ))
          ((σ γK) ^ (k + 1) - (σ γK) ^ (k - 1))
      have htri2 : ‖(σ γK) ^ (k + 1) - (σ γK) ^ (k - 1)‖ ≤
          ‖σ γK‖ ^ (k + 1) + ‖σ γK‖ ^ (k - 1) := by
        rw [← norm_pow, ← norm_pow]; exact norm_sub_le _ _
      have hp1 : ‖σ γK‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hlt1 (by omega)
      have hp2 : ‖σ γK‖ ^ (k - 1) < 1 := pow_lt_one₀ (norm_nonneg _) hlt1 (by omega)
      have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      linarith
    have hprod_conj := prod_erase_gt_of_forall_gt (Finset.univ.erase σ₀)
      (Finset.card_pos.mp (by omega)) _ (by norm_num) hconj_gt
    rw [hcard] at hprod_conj
    have hnat_bound : (k : ℝ) * 31 ^ q <
        ((2 ^ (k - 1) : ℕ) : ℝ) * ((4 : ℝ) ^ (k - 1)) := by
      exact_mod_cast (by rw [hk_eq]; exact nat_three_mul_pow_thirtyone_lt hq2)
    have hprod_mul := mul_lt_mul'' hσ₀_gt hprod_conj (by positivity) (by positivity)
    linarith

private lemma lambda1_ne_zero_of_mem {k n m : ℕ} (hk : 2 ≤ k)
    (hbinet : Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n =
      cAlphaReal * Real.supergoldenRatio ^ (m + 3))
    (hMem : Real.supergoldenRatio ∈ (ℚ⟮Int.kPellRoot k⟯ : IntermediateField ℚ ℝ)) :
    False := by
  set γ : ℝ := Int.kPellRoot k
  set α : ℝ := Real.supergoldenRatio
  set K : IntermediateField ℚ ℝ := ℚ⟮γ⟯
  have hint_γ : IsIntegral ℚ γ := (isIntegral_kPellRoot hk).tower_top
  have hfd_K : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint_γ
  have hnf_K : NumberField K := {}
  let pbγ : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hint_γ
  let γK : K := pbγ.gen
  have hγK_coe : (γK : ℝ) = γ := IntermediateField.AdjoinSimple.algebraMap_gen ℚ γ
  let αK : K := ⟨α, hMem⟩
  let F : IntermediateField ℚ ℝ := ℚ⟮α⟯
  have hFK : F ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hMem
  let E : IntermediateField ℚ K := F.restrict hFK
  have hfd_E : FiniteDimensional ℚ E := FiniteDimensional.left ℚ E K
  have hfd_EK : FiniteDimensional E K := FiniteDimensional.right ℚ E K
  let eEF : E ≃ₐ[ℚ] F := (IntermediateField.restrictAlgEquiv hFK).symm
  have hfin_E : Module.finrank ℚ E = 3 := by
    rw [eEF.toLinearEquiv.finrank_eq,
      IntermediateField.adjoin.finrank Real.isIntegral_supergoldenRatio.tower_top,
      Real.minpoly_rat_supergoldenRatio, Polynomial.monic_supergoldenPoly.natDegree_map,
      Polynomial.natDegree_supergoldenPoly]
  have hfin_K : Module.finrank ℚ K = k := by
    rw [IntermediateField.adjoin.finrank hint_γ, minpoly_rat_kPellRoot hk,
      (Int.monic_kPellCharPoly k).natDegree_map, Int.natDegree_kPellCharPoly k]
  set q : ℕ := Module.finrank E K
  have hq_pos : 1 ≤ q := Module.finrank_pos
  have hk_eq : k = 3 * q := by
    have hmul := Module.finrank_mul_finrank ℚ E K
    rw [hfin_E, hfin_K] at hmul; exact hmul.symm
  let D : K := ((k : K) + 1) * γK ^ 2 - 3 * (k : K) * γK + ((k : K) - 1)
  have heq_K : (γK - 1) * (αK ^ 3 + 2) * γK ^ n = D * αK ^ (m + 3) := by
    apply K.val.injective
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one, D]
    change (γ - 1) * (α ^ 3 + 2) * γ ^ n =
      (((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * α ^ (m + 3)
    have hden_pos : 0 < ((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1) := by
      have hpos := Int.kPellBinetCoeff_kPellRoot_pos hk
      rw [Int.kPellBinetCoeff_def] at hpos
      exact (div_pos_iff_of_pos_left (sub_pos.mpr (Int.one_lt_kPellRoot hk))).mp hpos
    have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
    rw [Int.kPellBinetCoeff_def] at hbinet
    have hmul := congrArg
      (· * ((((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * (α ^ 3 + 2)))
      hbinet
    have hdiv1 :
        (γ - 1) / (((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * γ ^ n *
          ((((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * (α ^ 3 + 2)) =
        (γ - 1) * (α ^ 3 + 2) * γ ^ n := by
      calc
        (γ - 1) / (((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * γ ^ n *
            ((((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * (α ^ 3 + 2))
            = (γ - 1) * (α ^ 3 + 2) * γ ^ n *
                ((((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) /
                  (((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1))) := by ring
        _ = (γ - 1) * (α ^ 3 + 2) * γ ^ n := by rw [div_self hden_pos.ne', mul_one]
    have hdiv2 :
        cAlphaReal * α ^ (m + 3) *
          ((((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * (α ^ 3 + 2)) =
        (((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1)) * α ^ (m + 3) := by
      have hc_inv : cAlphaReal⁻¹ = α ^ 3 + 2 := by rw [cAlphaReal_def, one_div, inv_inv]
      rw [← hc_inv]; field_simp [hc_pos.ne']
    linarith [hdiv1, hdiv2]
  have hmin_γK : minpoly ℚ γK = (Int.kPellCharPoly k).map (Int.castRingHom ℚ) := by
    rw [← minpoly_rat_kPellRoot hk]
    exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ K ℝ) K.val.injective γK).symm
  have hnorm_γ : |Algebra.norm ℚ γK| = 1 := by
    have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pbγ
    have hcoeff0 : (minpoly ℚ γK).coeff 0 = -1 := by
      rw [hmin_γK, Polynomial.coeff_map, eq_intCast]
      have h0 : (Int.kPellCharPoly k).coeff 0 = -1 := by
        have hfact0 := Int.sub_one_mul_aeval_kPellCharPoly_factored hk (0 : ℤ)
        rw [zero_pow (by omega), zero_mul, zero_add] at hfact0
        have haev0 : aeval (0 : ℤ) (Int.kPellCharPoly k) =
            (Int.kPellCharPoly k).coeff 0 := by simp [aeval_def, eval₂_at_zero]
        omega
      exact_mod_cast h0
    have hdim : pbγ.dim = k := by
      rw [← pbγ.natDegree_minpoly, hmin_γK, (Int.monic_kPellCharPoly k).natDegree_map,
        Int.natDegree_kPellCharPoly k]
    change |Algebra.norm ℚ pbγ.gen| = 1
    rw [hn, hcoeff0, hdim, mul_neg_one, abs_neg, abs_pow, abs_neg, abs_one, one_pow]
  have hnorm_α : |Algebra.norm ℚ αK| = 1 := by
    have hα_int : IsIntegral ℤ αK := by
      rw [← isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℝ)]
      exact Real.isIntegral_supergoldenRatio
    obtain ⟨z1, hz1⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα_int)
    obtain ⟨z2, hz2⟩ :=
      IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ ((hα_int.pow 2).sub hα_int))
    have hprod1 : αK * (αK ^ 2 - αK) = 1 := by
      apply K.val.injective
      simp only [map_mul, map_sub, map_pow, map_one]
      change α * (α ^ 2 - α) = 1
      linear_combination Real.supergoldenRatio_cube
    have hnorm_prod : (algebraMap ℤ ℚ) z1 * (algebraMap ℤ ℚ) z2 = 1 := by
      rw [hz1, hz2, ← map_mul, hprod1, map_one]
    have hz_mul : z1 * z2 = 1 :=
      Int.cast_injective (by simpa using hnorm_prod : ((z1 * z2 : ℤ) : ℚ) = 1)
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hz_mul with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [← hz1]
  have hnorm_cα : |Algebra.norm ℚ (αK ^ 3 + 2)| = 31 ^ q := by
    let αF : F := IntermediateField.AdjoinSimple.gen ℚ α
    let αE : E := eEF.symm αF
    have hαE_coe : algebraMap E K αE = αK := by
      apply K.val.injective
      change (algebraMap E K (IntermediateField.restrictAlgEquiv hFK αF) : ℝ) = α
      exact IntermediateField.AdjoinSimple.algebraMap_gen ℚ α
    have hpow_coe : algebraMap E K (αE ^ 3 + 2) = αK ^ 3 + 2 := by
      simp only [map_add, map_pow, map_ofNat, hαE_coe]
    rw [← hpow_coe, ← Algebra.norm_norm (R := ℚ) (S := E), Algebra.norm_algebraMap, map_pow,
      ← Algebra.norm_eq_of_algEquiv eEF (αE ^ 3 + 2)]
    have he_map : eEF (αE ^ 3 + 2) = αF ^ 3 + 2 := by
      simp only [map_add, map_pow, map_ofNat, αE, AlgEquiv.apply_symm_apply]
    rw [he_map]
    let C : F := αF ^ 3 + 2
    have hαF_coe : (αF : ℝ) = α := IntermediateField.AdjoinSimple.algebraMap_gen ℚ α
    have hC_coe : (C : ℝ) = cAlphaReal⁻¹ := by
      change (αF : ℝ) ^ 3 + 2 = cAlphaReal⁻¹
      rw [hαF_coe, cAlphaReal_def, one_div, inv_inv]
    have hmin_C : minpoly ℚ C = cAlphaInvPoly.map (Int.castRingHom ℚ) := by
      rw [← minpoly_rat_cAlphaReal_inv, ← hC_coe]
      exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ F ℝ) F.val.injective C).symm
    have hmon_C : cAlphaInvPoly.Monic := by rw [cAlphaInvPoly_def]; monicity!
    have hdeg_C : cAlphaInvPoly.natDegree = 3 := by rw [cAlphaInvPoly_def]; compute_degree!
    have hint_C : IsIntegral ℚ C := by
      rw [← isIntegral_algebraMap_iff (R := ℚ) (A := F) (B := ℝ)]
      change IsIntegral ℚ (C : ℝ)
      rw [hC_coe]
      exact ⟨cAlphaInvPoly.map (Int.castRingHom ℚ), hmon_C.map (Int.castRingHom ℚ), by
        rw [← Polynomial.aeval_def, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
        exact aeval_cAlphaReal_inv_cAlphaInvPoly⟩
    have htop_C : ℚ⟮C⟯ = ⊤ := by
      have hfd_F : FiniteDimensional ℚ F :=
        IntermediateField.adjoin.finiteDimensional Real.isIntegral_supergoldenRatio.tower_top
      have hsub : ℚ⟮C⟯.toSubalgebra.toSubmodule = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        change Module.finrank ℚ ℚ⟮C⟯ = Module.finrank ℚ F
        rw [IntermediateField.adjoin.finrank hint_C, hmin_C, hmon_C.natDegree_map, hdeg_C,
          IntermediateField.adjoin.finrank Real.isIntegral_supergoldenRatio.tower_top,
          Real.minpoly_rat_supergoldenRatio, Polynomial.monic_supergoldenPoly.natDegree_map,
          Polynomial.natDegree_supergoldenPoly]
      exact IntermediateField.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        change x ∈ ℚ⟮C⟯.toSubalgebra.toSubmodule; rw [hsub]; trivial⟩
    let pbC : PowerBasis ℚ ℚ⟮C⟯ := IntermediateField.adjoin.powerBasis hint_C
    have hnorm_C_aux : Algebra.norm ℚ pbC.gen = 31 := by
      have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pbC
      have hmin' : minpoly ℚ pbC.gen = cAlphaInvPoly.map (Int.castRingHom ℚ) := by
        rw [IntermediateField.adjoin.powerBasis_gen hint_C, ← hmin_C]
        exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ ℚ⟮C⟯ F)
          (IntermediateField.val _).injective _).symm
      have hcoeff0 : (minpoly ℚ pbC.gen).coeff 0 = -31 := by
        rw [hmin', Polynomial.coeff_map, eq_intCast, cAlphaInvPoly_def]; simp
      have hdim : pbC.dim = 3 := by
        rw [← pbC.natDegree_minpoly, hmin', hmon_C.natDegree_map, hdeg_C]
      rw [hn, hcoeff0, hdim]; norm_num
    let eTop : ℚ⟮C⟯ ≃ₐ[ℚ] F :=
      (IntermediateField.equivOfEq htop_C).trans IntermediateField.topEquiv
    have hnorm_C : Algebra.norm ℚ C = 31 := by
      have heTop : eTop pbC.gen = C := by
        change (pbC.gen : F) = C
        exact IntermediateField.AdjoinSimple.algebraMap_gen ℚ C
      rw [← heTop, Algebra.norm_eq_of_algEquiv eTop, hnorm_C_aux]
    change |(Algebra.norm ℚ C) ^ q| = 31 ^ q
    rw [hnorm_C]; norm_num
  have hnorm_sub1 : ‖(Algebra.norm ℚ (γK - 1) : ℂ)‖ = (k : ℝ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings ℚ ℂ (γK - 1)]
    simp only [map_sub, map_one]
    let s : Multiset ℂ := ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).roots
    have hs_nodup : s.Nodup := Int.nodup_roots_map_complex_kPellCharPoly hk
    have haroots : (minpoly ℚ pbγ.gen).aroots ℂ = s := by
      change (minpoly ℚ γK).aroots ℂ = s
      rw [hmin_γK, Polynomial.aroots_def, Polynomial.map_map]; rfl
    have hprod_emb :
        (∏ σ : K →ₐ[ℚ] ℂ, (σ γK - 1)) = (s.map fun z : ℂ ↦ z - 1).prod := by
      change (∏ σ : K →ₐ[ℚ] ℂ, (σ pbγ.gen - 1)) = _
      rw [Fintype.prod_equiv pbγ.liftEquiv' _ (fun y ↦ y.1 - 1) (fun σ ↦ by simp)]
      have heq_s :
          (∏ y : { y : ℂ // y ∈ (minpoly ℚ pbγ.gen).aroots ℂ }, (y.1 - 1)) =
            ∏ y : s.toFinset, (y.1 - 1) :=
        Fintype.prod_equiv
          (Equiv.subtypeEquivRight fun z ↦ by rw [haroots, Multiset.mem_toFinset])
          _ _ (fun _ ↦ rfl)
      rw [heq_s, Finset.univ_eq_attach, Finset.prod_attach s.toFinset (fun z : ℂ ↦ z - 1),
        Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hs_nodup]
    rw [hprod_emb]
    have hpC_mon : ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).Monic :=
      (Int.monic_kPellCharPoly k).map (algebraMap ℤ ℂ)
    have heval1 : ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).eval 1 =
        (s.map fun z : ℂ ↦ 1 - z).prod := by
      have h := congrArg (Polynomial.eval 1)
        ((IsAlgClosed.splits _).eq_prod_roots_of_monic hpC_mon)
      simpa [s, Polynomial.eval_multiset_prod] using h
    have heval1_eq : ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).eval 1 = -(k : ℂ) := by
      have h1 := Int.aeval_one_kPellCharPoly hk
      rw [Polynomial.eval_map_algebraMap, ← map_one (algebraMap ℝ ℂ),
        Polynomial.aeval_algebraMap_apply, h1, map_neg, map_natCast]
    have h1z :
        (s.map fun z : ℂ ↦ 1 - z).prod =
          (-1 : ℂ) ^ s.card * (s.map fun z : ℂ ↦ z - 1).prod := by
      have hmap : (s.map fun z : ℂ ↦ 1 - z) = (s.map fun z : ℂ ↦ (-1 : ℂ) * (z - 1)) :=
        Multiset.map_congr rfl fun z _ ↦ by ring
      rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    have hnorm_1z : ‖(s.map fun z : ℂ ↦ 1 - z).prod‖ = ‖(s.map fun z : ℂ ↦ z - 1).prod‖ := by
      rw [h1z, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [← hnorm_1z, ← heval1, heval1_eq, norm_neg, Complex.norm_natCast]
  have hnorm_lhs : ‖(Algebra.norm ℚ ((γK - 1) * (αK ^ 3 + 2) * γK ^ n) : ℂ)‖ =
      (k : ℝ) * 31 ^ q := by
    rw [map_mul, map_mul, map_pow, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow,
      norm_mul, norm_mul, norm_pow, hnorm_sub1]
    have hcα_C : ‖(Algebra.norm ℚ (αK ^ 3 + 2) : ℂ)‖ = 31 ^ q := by
      rw [Complex.norm_ratCast]; exact_mod_cast hnorm_cα
    have hγ_C : ‖(Algebra.norm ℚ γK : ℂ)‖ = 1 := by
      rw [Complex.norm_ratCast]; exact_mod_cast hnorm_γ
    rw [hcα_C, hγ_C, one_pow, mul_one]
  have hnorm_rhs : ‖(Algebra.norm ℚ (D * αK ^ (m + 3)) : ℂ)‖ = ‖(Algebra.norm ℚ D : ℂ)‖ := by
    rw [map_mul, map_pow, Rat.cast_mul, Rat.cast_pow, norm_mul, norm_pow]
    have hα_C : ‖(Algebra.norm ℚ αK : ℂ)‖ = 1 := by
      rw [Complex.norm_ratCast]; exact_mod_cast hnorm_α
    rw [hα_C, one_pow, mul_one]
  have hnorm_γ' :
      |Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ (Int.kPellRoot k))| = 1 := by
    simpa [γK, pbγ] using hnorm_γ
  have hD_lt : (k : ℝ) * 31 ^ q < ‖(Algebra.norm ℚ D : ℂ)‖ := by
    have h := norm_kPellBinetDenom_gt hk hq_pos hk_eq hnorm_γ'
    simpa [D, γK, pbγ] using h
  have hnorm_congr := congrArg (fun x : K ↦ ‖(Algebra.norm ℚ x : ℂ)‖) heq_K
  rw [hnorm_lhs, hnorm_rhs] at hnorm_congr
  linarith

/-- Non-vanishing $\Lambda_1 \ne 0$ for all integers $k \ge 2$, $n \ge k + 2$, and $m \ge 0$. -/
theorem lambda1_ne_zero {k n m : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n) :
    lambda1 k n m ≠ 0 := by
  intro hzero
  set γ : ℝ := Int.kPellRoot k
  set α : ℝ := Real.supergoldenRatio
  have hα_pos : 0 < α := Real.supergoldenRatio_pos
  have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
  have hbinet : Int.kPellBinetCoeff k γ * γ ^ n = cAlphaReal * α ^ (m + 3) := by
    rw [lambda1_def, sub_eq_zero] at hzero
    have hpow : α ^ (-(m + 3 : ℤ)) = (α ^ (m + 3))⁻¹ := by
      rw [zpow_neg, ← zpow_natCast]; norm_cast
    have hpow_n : γ ^ (n : ℤ) = γ ^ n := zpow_natCast γ n
    rw [hpow, hpow_n] at hzero
    field_simp [hc_pos.ne', (pow_pos hα_pos (m + 3)).ne'] at hzero
    linarith
  by_cases hmem : α ∈ (ℚ⟮γ⟯ : IntermediateField ℚ ℝ)
  · exact lambda1_ne_zero_of_mem hk hbinet hmem
  · exact lambda1_ne_zero_of_notMem hk hn hbinet hmem

/-! ### 4. Polynomial Upper Bound via Matveev and Sánchez–Luca -/

private lemma absLogHeight₁_mul_le_of_mem {E : IntermediateField ℚ ℝ} [FiniteDimensional ℚ E]
    (x y : E) :
    NumberField.absLogHeight₁ ((x : ℝ) * (y : ℝ)) ≤
      NumberField.absLogHeight₁ (x : ℝ) + NumberField.absLogHeight₁ (y : ℝ) := by
  have : NumberField E := {}
  have h1 : NumberField.absLogHeight₁ ((x : ℝ) * (y : ℝ)) = NumberField.absLogHeight₁ (x * y) := by
    rw [← E.coe_mul]; exact NumberField.absLogHeight₁_map E.val.toRingHom (x * y)
  have hx : NumberField.absLogHeight₁ (x : ℝ) = NumberField.absLogHeight₁ x :=
    NumberField.absLogHeight₁_map E.val.toRingHom x
  have hy : NumberField.absLogHeight₁ (y : ℝ) = NumberField.absLogHeight₁ y :=
    NumberField.absLogHeight₁_map E.val.toRingHom y
  rw [h1, hx, hy, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma absLogHeight₁_supergoldenRatio :
    NumberField.absLogHeight₁ Real.supergoldenRatio = Real.log Real.supergoldenRatio / 3 := by
  set α : ℝ := Real.supergoldenRatio
  have hint : IsIntegral ℤ α := Real.isIntegral_supergoldenRatio
  have hmahler : TauCeti.mahlerMeasure α = α := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
      TauCeti.primitiveMinpoly_eq_minpoly_int hint, Real.minpoly_int_supergoldenRatio,
      Polynomial.monic_supergoldenPoly.leadingCoeff, Int.cast_one, one_mul]
    have haroots : (minpoly ℚ α).aroots ℂ =
        (Polynomial.supergoldenPoly.map (Int.castRingHom ℂ)).roots := by
      rw [Real.minpoly_rat_supergoldenRatio, Polynomial.aroots_def, Polynomial.map_map]; rfl
    rw [haroots, Polynomial.supergoldenPoly_map_complex_eq_mul_linear]
    have hne1 : (Polynomial.X - Polynomial.C (α : ℂ)) *
        (Polynomial.X - Polynomial.C Complex.supergoldenConj) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hne2 : Polynomial.X - Polynomial.C (starRingEnd ℂ Complex.supergoldenConj) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_mul hne1,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Complex.norm_real,
      Complex.norm_conj]
    rw [Real.norm_of_nonneg Real.supergoldenRatio_pos.le,
      max_eq_right Real.one_lt_supergoldenRatio.le,
      max_eq_left Complex.norm_supergoldenConj_lt_one.le, mul_one, mul_one]
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α
  rw [hmahler, Real.minpoly_rat_supergoldenRatio, Polynomial.monic_supergoldenPoly.natDegree_map,
    Polynomial.natDegree_supergoldenPoly, Nat.cast_ofNat] at hlog
  linarith

private lemma log_31_div_three_add_lt {k : ℕ} (hk : 2 ≤ k) :
    Real.log 31 / 3 + 4 * (k : ℝ) * Real.log Real.goldenRatio + (k : ℝ) * Real.log ((k : ℝ) + 1) <
      5.2 * (k : ℝ) * Real.log k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkR
  have hlog_k1 : Real.log ((k : ℝ) + 1) ≤ Real.log k + Real.log 3 - Real.log 2 := by
    have h1 := Real.log_le_log (by positivity) (by linarith : (k : ℝ) + 1 ≤ 3 / 2 * k)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num)] at h1
    linarith
  have hlog31_nn : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  have hlogφ_nn : 0 ≤ Real.log Real.goldenRatio := Real.log_nonneg Real.one_lt_goldenRatio.le
  have h1 : Real.log 31 / 3 * Real.log 2 ≤ (Real.log 31 / 6) * (k : ℝ) * Real.log k := by
    calc Real.log 31 / 3 * Real.log 2 = (Real.log 31 / 6) * 2 * Real.log 2 := by ring
      _ ≤ (Real.log 31 / 6) * (k : ℝ) * Real.log 2 := by gcongr
      _ ≤ (Real.log 31 / 6) * (k : ℝ) * Real.log k := by gcongr
  have h2 : 4 * (k : ℝ) * Real.log Real.goldenRatio * Real.log 2 ≤
      4 * Real.log Real.goldenRatio * (k : ℝ) * Real.log k := by
    calc 4 * (k : ℝ) * Real.log Real.goldenRatio * Real.log 2
          = 4 * Real.log Real.goldenRatio * (k : ℝ) * Real.log 2 := by ring
      _ ≤ 4 * Real.log Real.goldenRatio * (k : ℝ) * Real.log k := by gcongr
  have h3 : (k : ℝ) * Real.log ((k : ℝ) + 1) * Real.log 2 ≤ Real.log 3 * (k : ℝ) * Real.log k := by
    have hsub : 0 ≤ Real.log 3 - Real.log 2 :=
      sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))
    calc (k : ℝ) * Real.log ((k : ℝ) + 1) * Real.log 2
          ≤ (k : ℝ) * (Real.log k + Real.log 3 - Real.log 2) * Real.log 2 := by gcongr
      _ = (k : ℝ) * Real.log k * Real.log 2 + (k : ℝ) * (Real.log 3 - Real.log 2) * Real.log 2 := by
          ring
      _ ≤ (k : ℝ) * Real.log k * Real.log 2 + (k : ℝ) * (Real.log 3 - Real.log 2) * Real.log k := by
          gcongr
      _ = Real.log 3 * (k : ℝ) * Real.log k := by ring
  have hcoeff :
      Real.log 31 / 6 + 4 * Real.log Real.goldenRatio + Real.log 3 < 5.2 * Real.log 2 := by
    linarith [log_31_lt, log_goldenRatio_lt, Real.log_three_lt_d9, Real.log_two_gt_d9]
  have hmul_lt :=
    mul_lt_mul_of_pos_right hcoeff (mul_pos (by linarith : (0 : ℝ) < (k : ℝ)) hlogk_pos)
  exact lt_of_mul_lt_mul_right (by linarith) hlog2_pos.le

private lemma one_add_log_three_mul_lt {k : ℕ} (hk : 2 ≤ k) :
    1 + Real.log (3 * (k : ℝ)) < 4.1 * Real.log k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkR
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hpos : 0 ≤ 1 + Real.log 3 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  have h1 := mul_le_mul_of_nonneg_left hlog2_le hpos
  have hcoeff : 1 + Real.log 3 < 3.1 * Real.log 2 := by
    linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  have h2 := mul_lt_mul_of_pos_right hcoeff (Real.log_pos (by linarith : (1 : ℝ) < (k : ℝ)))
  linarith [lt_of_mul_lt_mul_right (by linarith : (1 + Real.log 3) * Real.log 2 <
    3.1 * Real.log k * Real.log 2) hlog2_pos.le]

private lemma one_add_log_bound_n_lt {n : ℕ} (hn : 5 ≤ n) :
    1 + Real.log (2.52 * (n : ℝ) + 3) < 2.6 * Real.log n := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog5_le : Real.log 5 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlog_le : Real.log (2.52 * (n : ℝ) + 3) ≤ 4 * Real.log 2 - Real.log 5 + Real.log n := by
    have h1 := Real.log_le_log (by positivity) (by linarith : 2.52 * (n : ℝ) + 3 ≤ 16 / 5 * n)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hpos : 0 ≤ 1 + 4 * Real.log 2 - Real.log 5 := by
    linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
  have hmul_le := mul_le_mul_of_nonneg_left hlog5_le hpos
  have hcoeff : 1 + 4 * Real.log 2 - Real.log 5 < 1.6 * Real.log 5 := by
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  have hmul_lt := mul_lt_mul_of_pos_right hcoeff (Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ)))
  have hdiv := lt_of_mul_lt_mul_right (by linarith :
    (1 + 4 * Real.log 2 - Real.log 5) * Real.log 5 < 1.6 * Real.log n * Real.log 5) hlog5_pos.le
  linarith

private lemma poly_log_ge_ten {k n : ℕ} (hk : 2 ≤ k) (hn : 5 ≤ n) :
    (10 : ℝ) ≤ (k : ℝ) ^ 5 * Real.log k ^ 2 * Real.log n := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk5 : (32 : ℝ) ≤ (k : ℝ) ^ 5 := by
    have h : (2 : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hkR 5
    norm_num at h; exact h
  have hlk : (0.69 : ℝ) ≤ Real.log k := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hkR]
  have hln : (1.6 : ℝ) ≤ Real.log n := by
    linarith [Real.log_five_gt_d9, Real.log_le_log (by norm_num) hnR]
  have h1 : (32 : ℝ) * (0.69 : ℝ) ^ 2 * 1.6 ≤ (k : ℝ) ^ 5 * Real.log k ^ 2 * Real.log n := by
    gcongr
  linarith

private lemma log_5e14_lt : Real.log (5e14 : ℝ) < 33.85 := by
  have hid : (5e14 : ℝ) = (2 : ℝ) ^ 14 * (5 : ℝ) ^ 15 := by norm_num
  rw [hid, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma log_sanchez_luca_rhs_lt {k : ℕ} (hk : 2 ≤ k) :
    33.85 + 5 * Real.log k + 2 * Real.log (Real.log k) < 52.8 * Real.log k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkR
  have hlog_u :
      Real.log (Real.log k) ≤ Real.log 3 - 2 * Real.log 2 + (4 : ℝ) / 3 * Real.log k - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log k / ((3 : ℝ) / 4))
    have h2 : Real.log (Real.log k) =
        Real.log ((3 : ℝ) / 4) + Real.log (Real.log k / ((3 : ℝ) / 4)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h34 : Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
        Nat.cast_ofNat]
    linarith
  have hconst_pos : 0 ≤ 31.85 + 2 * Real.log 3 - 4 * Real.log 2 := by
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hmul_le := mul_le_mul_of_nonneg_left hlog2_le hconst_pos
  have hcoeff : 31.85 + 2 * Real.log 3 - 4 * Real.log 2 < (52.8 - 23 / 3) * Real.log 2 := by
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hmul_lt := mul_lt_mul_of_pos_right hcoeff hlogk_pos
  have hdiv := lt_of_mul_lt_mul_right (by linarith :
    (31.85 + 2 * Real.log 3 - 4 * Real.log 2) * Real.log 2 <
      (52.8 - 23 / 3) * Real.log k * Real.log 2) hlog2_pos.le
  linarith

private lemma matveev_rhs_ub_aux {k n : ℕ} (hk : 2 ≤ k) (hn : 5 ≤ n) {D : ℕ} {B : ℝ}
    (hD1 : (1 : ℝ) ≤ (D : ℝ)) (hDk : (D : ℝ) ≤ 3 * (k : ℝ))
    (hB1 : 1 ≤ B) (hBn : B ≤ 2.52 * (n : ℝ) + 3) :
    PaperLib.Real.matveevLowerBoundRHS 3 D B
        ![15.6 * (k : ℝ) ^ 2 * Real.log k, 6 * Real.log Real.goldenRatio,
          (k : ℝ) * Real.log Real.supergoldenRatio] ≤
      6.18755e14 * (k : ℝ) ^ 5 * Real.log k ^ 2 * Real.log n *
        Real.log Real.supergoldenRatio := by
  set α : ℝ := Real.supergoldenRatio
  rw [PaperLib.Real.matveevLowerBoundRHS_def, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.cast_ofNat]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hD_sq : (D : ℝ) ^ 2 ≤ (3 * (k : ℝ)) ^ 2 := by nlinarith
  have hlogD_pos : 0 ≤ 1 + Real.log (D : ℝ) := by linarith [Real.log_nonneg hD1]
  have hlogB_pos : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB1]
  have hlogφ_pos : 0 ≤ Real.log Real.goldenRatio := Real.log_nonneg Real.one_lt_goldenRatio.le
  have hlogα_pos : 0 ≤ Real.log α := Real.log_nonneg Real.one_lt_supergoldenRatio.le
  have hrpow45 : (3 : ℝ) ^ (4.5 : ℝ) < 81 * (1732051 / 10 ^ 6 : ℝ) := by
    have h92 : (4.5 : ℝ) = ((9 : ℕ) : ℝ) / 2 := by norm_num
    have hsqrt3 : Real.sqrt 3 < (1732051 / 10 ^ 6 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732051 / 10 ^ 6)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpow_eq : (3 : ℝ) ^ (((9 : ℕ) : ℝ) / 2) = 81 * Real.sqrt 3 := by
      rw [show (((9 : ℕ) : ℝ) / 2) = (9 : ℕ) * (1 / 2 : ℝ) by norm_num,
        Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        show (3 : ℝ) ^ 9 = 81 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h92, hpow_eq]; linarith
  have hDlog : 1 + Real.log (D : ℝ) ≤ 4.1 * Real.log k := by
    linarith [Real.log_le_log (by linarith) hDk, one_add_log_three_mul_lt hk]
  have hBlog : 1 + Real.log B ≤ 2.6 * Real.log n := by
    linarith [Real.log_le_log (by linarith) hBn, one_add_log_bound_n_lt hn]
  have hφlog : Real.log Real.goldenRatio ≤ 481218 / 10 ^ 6 := log_goldenRatio_lt.le
  have hstep1 :
      1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) *
        (1 + Real.log B) *
        (15.6 * (k : ℝ) ^ 2 * Real.log k * (6 * Real.log Real.goldenRatio) *
          ((k : ℝ) * Real.log α)) ≤
      1.4 * 30 ^ 6 * (81 * (1732051 / 10 ^ 6 : ℝ)) * (3 * (k : ℝ)) ^ 2 *
        (4.1 * Real.log k) * (2.6 * Real.log n) *
        (15.6 * (k : ℝ) ^ 2 * Real.log k * (6 * (481218 / 10 ^ 6 : ℝ)) *
          ((k : ℝ) * Real.log α)) := by
    rw [show (3 + 3 : ℕ) = 6 by norm_num]
    gcongr
  have hid_poly :
      1.4 * 30 ^ 6 * (81 * (1732051 / 10 ^ 6 : ℝ)) * (3 * (k : ℝ)) ^ 2 *
        (4.1 * Real.log k) * (2.6 * Real.log n) *
        (15.6 * (k : ℝ) ^ 2 * Real.log k * (6 * (481218 / 10 ^ 6 : ℝ)) *
          ((k : ℝ) * Real.log α)) =
      ((14 / 10 : ℝ) * 30 ^ 6 * (81 * (1732051 / 10 ^ 6 : ℝ)) * 9 * (41 / 10 : ℝ) *
        (26 / 10 : ℝ) * (156 / 10 : ℝ) * 6 * (481218 / 10 ^ 6 : ℝ)) *
        ((k : ℝ) ^ 5 * Real.log k ^ 2 * Real.log n * Real.log α) := by
    ring
  have hconst_le :
      ((14 / 10 : ℝ) * 30 ^ 6 * (81 * (1732051 / 10 ^ 6 : ℝ)) * 9 * (41 / 10 : ℝ) *
        (26 / 10 : ℝ) * (156 / 10 : ℝ) * 6 * (481218 / 10 ^ 6 : ℝ)) ≤
      618755 * 10 ^ 9 := by
    rw [show (30 : ℝ) ^ 6 = 729000000 by norm_num]; norm_num
  have hpoly_nn : 0 ≤ (k : ℝ) ^ 5 * Real.log k ^ 2 * Real.log n * Real.log α := by positivity
  rw [hid_poly] at hstep1
  have h1 := hstep1.trans (mul_le_mul_of_nonneg_right hconst_le hpoly_nn)
  have h618 : (618755 * 10 ^ 9 : ℝ) = 6.18755e14 := by norm_num
  linarith

/-- Polynomial upper bound $0.39 m < n < 5.28 \times 10^{16} k^5 (\log k)^3$ for every integer
solution $(n, k, m)$ of $P_n^{(k)} = N_m$ with $k \ge 2$ and $n \ge k + 2$. -/
theorem lemma_3_1 {k n m : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    0.39 * (m : ℝ) < (n : ℝ) ∧ (n : ℝ) < 5.28e16 * (k : ℝ) ^ 5 * Real.log k ^ 3 := by
  refine ⟨mul_lt_of_kPellStdSeq_eq_narayana hk hn hsol, ?_⟩
  obtain ⟨hn5, hm7⟩ := five_le_of_kPellStdSeq_eq_narayana hk hn hsol
  obtain ⟨hm_gt, hm_lt⟩ := eq_3_14 hk hn hsol
  set γ : ℝ := Int.kPellRoot k
  set α : ℝ := Real.supergoldenRatio
  have hγ_pos : 0 < γ := Int.kPellRoot_pos hk
  have hα_pos : 0 < α := Real.supergoldenRatio_pos
  have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  let E : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({γ, α} : Set ℝ)
  have hE_eq : E = ℚ⟮γ⟯ ⊔ ℚ⟮α⟯ := by
    change IntermediateField.adjoin ℚ ({γ, α} : Set ℝ) = ℚ⟮γ⟯ ⊔ ℚ⟮α⟯
    rw [show ({γ, α} : Set ℝ) = {γ} ∪ {α} by ext x; simp [or_comm],
      IntermediateField.adjoin_union]
  have hint_γ : IsIntegral ℚ γ := (isIntegral_kPellRoot hk).tower_top
  have hint_α : IsIntegral ℚ α := Real.isIntegral_supergoldenRatio.tower_top
  have hfd_γ : FiniteDimensional ℚ ℚ⟮γ⟯ := IntermediateField.adjoin.finiteDimensional hint_γ
  have hfd_α : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint_α
  have hfd_E : FiniteDimensional ℚ E := hE_eq ▸ IntermediateField.finiteDimensional_sup ℚ⟮γ⟯ ℚ⟮α⟯
  have hfin_leR : (Module.finrank ℚ E : ℝ) ≤ 3 * (k : ℝ) := by
    have hsup := IntermediateField.finrank_sup_le ℚ⟮γ⟯ ℚ⟮α⟯
    rw [← hE_eq] at hsup
    have hfin_γ : Module.finrank ℚ ℚ⟮γ⟯ = k := by
      rw [IntermediateField.adjoin.finrank hint_γ, minpoly_rat_kPellRoot hk,
        (Int.monic_kPellCharPoly k).natDegree_map, Int.natDegree_kPellCharPoly k]
    have hfin_α : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
      rw [IntermediateField.adjoin.finrank hint_α, Real.minpoly_rat_supergoldenRatio,
        Polynomial.monic_supergoldenPoly.natDegree_map, Polynomial.natDegree_supergoldenPoly]
    rw [hfin_γ, hfin_α] at hsup
    exact_mod_cast (by omega : Module.finrank ℚ E ≤ 3 * k)
  have hγ_mem : γ ∈ E := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hα_mem : α ∈ E := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hc_mem : cAlphaReal⁻¹ ∈ E := by
    rw [cAlphaReal_def, one_div, inv_inv]
    exact E.add_mem (E.pow_mem hα_mem 3) (E.algebraMap_mem 2)
  have hg_mem : Int.kPellBinetCoeff k γ ∈ E := by
    rw [Int.kPellBinetCoeff_def]
    refine E.div_mem (E.sub_mem hγ_mem E.one_mem) ?_
    refine E.add_mem (E.sub_mem ?_ ?_) (E.sub_mem (E.algebraMap_mem k) E.one_mem)
    · exact E.mul_mem (E.add_mem (E.algebraMap_mem k) E.one_mem) (E.pow_mem hγ_mem 2)
    · exact E.mul_mem (E.mul_mem (E.algebraMap_mem 3) (E.algebraMap_mem k)) hγ_mem
  let η : Fin 3 → E := ![⟨cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ, E.mul_mem hc_mem hg_mem⟩,
    ⟨γ, hγ_mem⟩, ⟨α, hα_mem⟩]
  let b : Fin 3 → ℤ := ![1, (n : ℤ), -((m : ℤ) + 3)]
  have hη_pos : ∀ i : Fin 3, 0 < (η i : ℝ) := by
    intro i; fin_cases i
    · exact mul_pos (inv_pos.mpr hc_pos) (Int.kPellBinetCoeff_kPellRoot_pos hk)
    · exact hγ_pos
    · exact hα_pos
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ)) = lambda1 k n m := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three, lambda1_def]; simp [η, b]; rfl
  have hΛ_ne : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ)) ≠ 0 :=
    hΛ_eq ▸ lambda1_ne_zero hk hn
  let B : ℝ := 2.52 * (n : ℝ) + 3
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ B := by
    intro i; fin_cases i
    · dsimp [b, B]; norm_num; linarith
    · dsimp [b, B]; simp only [Int.cast_natCast, Nat.abs_cast]; linarith
    · dsimp [b, B]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  let A : Fin 3 → ℝ :=
    ![15.6 * (k : ℝ) ^ 2 * Real.log k, 6 * Real.log Real.goldenRatio, (k : ℝ) * Real.log α]
  have hk2_log : 15.6 * 4 * Real.log 2 ≤ 15.6 * (k : ℝ) ^ 2 * Real.log k := by
    have hlog2_le : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkR
    have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    gcongr
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (η i : ℝ))
        (max |Real.log (η i : ℝ)| 0.16) ≤ A i := by
    intro i; fin_cases i
    · change max ((Module.finrank ℚ E : ℝ) *
          NumberField.absLogHeight₁ (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ))
          (max |Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ)| 0.16) ≤
        15.6 * (k : ℝ) ^ 2 * Real.log k
      have hH_le :
          NumberField.absLogHeight₁ (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ) <
            5.2 * (k : ℝ) * Real.log k := by
        have hmul := absLogHeight₁_mul_le_of_mem ⟨cAlphaReal⁻¹, hc_mem⟩
          ⟨Int.kPellBinetCoeff k γ, hg_mem⟩
        have hc_h : NumberField.absLogHeight₁ cAlphaReal⁻¹ = Real.log 31 / 3 := by
          rw [NumberField.absLogHeight₁_inv, absLogHeight₁_cAlphaReal]
        linarith [absLogHeight₁_kPellBinetCoeff_lt hk, log_31_div_three_add_lt hk]
      have hH_part :
          (Module.finrank ℚ E : ℝ) *
            NumberField.absLogHeight₁ (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ) ≤
          15.6 * (k : ℝ) ^ 2 * Real.log k := by
        have h1 := (mul_le_mul_of_nonneg_left hH_le.le (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hfin_leR (by positivity))
        linarith
      have hlog_part : |Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ)| ≤
          15.6 * (k : ℝ) ^ 2 * Real.log k := by
        have hgt1 : 1 < cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ := by
          have hc5 : (5 : ℝ) < cAlphaReal⁻¹ := by
            rw [lt_inv_comm₀ (by norm_num) hc_pos]; linarith [cAlphaReal_lt_one_fifth]
          have hg276 : (0.276 : ℝ) < Int.kPellBinetCoeff k γ := kPellBinetCoeff_kPellRoot_gt hk
          nlinarith
        have hlt3 : cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ < 3 := by
          have hc6 : cAlphaReal⁻¹ < 6 := by
            rw [inv_lt_comm₀ hc_pos (by norm_num)]; linarith [one_sixth_lt_cAlphaReal]
          have hg5 : Int.kPellBinetCoeff k γ < 0.5 := kPellBinetCoeff_kPellRoot_lt hk
          nlinarith [inv_pos.mpr hc_pos, Int.kPellBinetCoeff_kPellRoot_pos hk]
        rw [abs_of_pos (Real.log_pos hgt1)]
        have hlog3 := Real.log_lt_log (by linarith) hlt3
        linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
      exact max_le hH_part (max_le hlog_part (by linarith [Real.log_two_gt_d9]))
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ γ)
          (max |Real.log γ| 0.16) ≤ 6 * Real.log Real.goldenRatio
      have hlogγ_lt : Real.log γ < 2 * Real.log Real.goldenRatio := by
        have hlt := Real.log_lt_log hγ_pos (Int.kPellRoot_lt_goldenRatio_sq hk)
        rwa [Real.log_pow, Nat.cast_ofNat] at hlt
      have hH_part : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ γ ≤
          6 * Real.log Real.goldenRatio := by
        have hlogφ_nn : 0 ≤ Real.log Real.goldenRatio :=
          Real.log_nonneg Real.one_lt_goldenRatio.le
        have h1 := (mul_le_mul_of_nonneg_left (absLogHeight₁_kPellRoot_lt hk).le
          (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hfin_leR (by positivity))
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        rw [show (3 * (k : ℝ)) * (2 * Real.log Real.goldenRatio / (k : ℝ)) =
            6 * Real.log Real.goldenRatio by field_simp [hk0]; ring] at h1
        exact h1
      have hlog_part : |Real.log γ| ≤ 6 * Real.log Real.goldenRatio := by
        rw [abs_of_pos (Real.log_pos (Int.one_lt_kPellRoot hk))]
        linarith [Real.log_pos Real.one_lt_goldenRatio]
      have h16_part : (0.16 : ℝ) ≤ 6 * Real.log Real.goldenRatio := by
        have hφ_gt : (3 : ℝ) / 2 < Real.goldenRatio := by
          have hs : (2 : ℝ) < Real.sqrt 5 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          rw [Real.goldenRatio]; linarith
        have hlogφ_gt := Real.log_lt_log (by norm_num) hφ_gt
        rw [Real.log_div (by norm_num) (by norm_num)] at hlogφ_gt
        linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
      exact max_le hH_part (max_le hlog_part h16_part)
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ α)
          (max |Real.log α| 0.16) ≤ (k : ℝ) * Real.log α
      have hlogα_pos : 0 < Real.log α := Real.log_pos Real.one_lt_supergoldenRatio
      have hH_part : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ α ≤
          (k : ℝ) * Real.log α := by
        rw [absLogHeight₁_supergoldenRatio]
        linarith [mul_le_mul_of_nonneg_right hfin_leR (by positivity : 0 ≤ Real.log α / 3)]
      have hlog_part : |Real.log α| ≤ (k : ℝ) * Real.log α := by
        rw [abs_of_pos hlogα_pos]; nlinarith
      have h16_part : (0.16 : ℝ) ≤ (k : ℝ) * Real.log α := by
        have hαd := lt_log_supergoldenRatio; nlinarith
      exact max_le hH_part (max_le hlog_part h16_part)
  have hub : |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ))| ≤ 2.4 * α ^ (-(m : ℝ)) := by
    rw [hΛ_eq]
    have hlt := abs_lambda1_lt hk hsol
    rw [← Real.rpow_intCast α (-(m : ℤ)), Int.cast_neg, Int.cast_natCast] at hlt
    exact hlt.le
  have hmatveev := PaperLib.Real.mul_log_sub_log_lt_of_matveev E hη_pos hΛ_ne hB hA
    (by norm_num : (0 : ℝ) < 2.4) hα_pos hub
  have hfin_pos : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E))
  have hmatveev_ub := matveev_rhs_ub_aux hk hn5 hfin_pos hfin_leR
    (by dsimp [B]; linarith) (le_refl B)
  set P : ℝ := (k : ℝ) ^ 5 * Real.log k ^ 2 * Real.log n
  have hmatveev_ub' : PaperLib.Real.matveevLowerBoundRHS 3 (Module.finrank ℚ E) B A ≤
      6.18755e14 * P * Real.log α := by
    calc PaperLib.Real.matveevLowerBoundRHS 3 (Module.finrank ℚ E) B A
        ≤ 6.18755e14 * (k : ℝ) ^ 5 * Real.log k ^ 2 * Real.log n *
            Real.log Real.supergoldenRatio := hmatveev_ub
      _ = 6.18755e14 * P * Real.log α := by dsimp [P, α]; ring
  have hP10 : 10 ≤ P := poly_log_ge_ten hk hn5
  have hlog24_lt : Real.log 2.4 < 1.1 := by
    have h1 : Real.log 2.4 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith [Real.log_three_lt_d9]
  have hlogα_gt : (0.38 : ℝ) < Real.log α := by linarith [lt_log_supergoldenRatio]
  have hlogα_pos : 0 < Real.log α := Real.log_pos Real.one_lt_supergoldenRatio
  have hm_bound : (m : ℝ) < 6.23e14 * P := by
    have h1 : (m : ℝ) * Real.log α < 6.18755e14 * P * Real.log α + 1.1 := by linarith
    have h2 : 1.1 ≤ 4.245e12 * P * Real.log α := by
      have h3 : (0.38 : ℝ) * 10 ≤ Real.log α * P :=
        mul_le_mul hlogα_gt.le hP10 (by norm_num) hlogα_pos.le
      linarith
    exact lt_of_mul_lt_mul_right (by linarith) hlogα_pos.le
  set S : ℝ := 5e14 * (k : ℝ) ^ 5 * Real.log k ^ 2
  have hn_div_lt : (n : ℝ) / Real.log n < S := by
    have hn_lt_S : (n : ℝ) < S * Real.log n := by
      have h1 : (n : ℝ) < 0.8 * (m : ℝ) + 1.2 := by linarith
      have h2 : 1.2 ≤ 1.6e12 * P := by linarith
      have hS_eq : S * Real.log n = 5e14 * P := by dsimp [S, P]; ring
      linarith
    exact (div_lt_iff₀ hlogn_pos).mpr hn_lt_S
  have hS_ge : (4 * ((1 : ℕ) : ℝ) ^ 2) ^ 1 ≤ S := by
    have hk5 : (32 : ℝ) ≤ (k : ℝ) ^ 5 := by
      have h : (2 : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hkR 5
      norm_num at h; exact h
    have hlk : (0.69 : ℝ) ≤ Real.log k := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hkR]
    have hS1 : 5e14 * 32 * (0.69 : ℝ) ^ 2 ≤ S := by dsimp [S]; gcongr
    norm_num at hS1 ⊢; linarith
  have hsl := lemma_2_7 (m := 1) (x := (n : ℝ)) le_rfl hS_ge
    (by exact_mod_cast (by omega : 1 < n)) (by simpa only [pow_one] using hn_div_lt)
  rw [pow_one, pow_one] at hsl
  have hlogS_lt : Real.log S < 52.8 * Real.log k := by
    have hS_eq : Real.log S = Real.log 5e14 + 5 * Real.log k + 2 * Real.log (Real.log k) := by
      dsimp [S]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    rw [hS_eq]
    linarith [log_5e14_lt, log_sanchez_luca_rhs_lt hk]
  have hfinal1 : 2 * S * Real.log S < 2 * S * (52.8 * Real.log k) :=
    mul_lt_mul_of_pos_left hlogS_lt (by positivity)
  have hfinal2 : 2 * S * (52.8 * Real.log k) = 5.28e16 * (k : ℝ) ^ 5 * Real.log k ^ 3 := by
    dsimp [S]; ring
  linarith

end Papers.arxiv_2307_03919
