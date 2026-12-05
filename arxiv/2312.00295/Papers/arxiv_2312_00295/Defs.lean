/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shekhar Suman, "On irrationality of Euler's
   constant and related asymptotic formulas", arXiv:2312.00295 (v1),
   https://arxiv.org/abs/2312.00295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.LcmUpto

/-!
# Core Definitions and Elementary Identities for `arXiv:2312.00295v1`

This module defines the double integrals, logarithmic products, and harmonic-binomial sums studied
in Shekhar Suman, *On irrationality of Euler's constant and related asymptotic formulas*
(`arXiv:2312.00295v1`), together with their elementary algebraic identities.

## Main declarations

* `Papers.arxiv_2312_00295.gammaIntegrand`: the integrand
  `(1 - x) / ((1 - x * y) * (-log (x * y)))` for Sondow's double integral representation of `γ`.
* `Papers.arxiv_2312_00295.gammaDoubleIntegral`: Sondow's double integral for Euler's constant.
* `Papers.arxiv_2312_00295.sondowIntegrand`: the integrand
  `((x * (1 - x) * y * (1 - y)) ^ n) / ((1 - x * y) * (-log (x * y)))`.
* `Papers.arxiv_2312_00295.sondowIntegral`: Sondow's double integral `I_n`.
* `Papers.arxiv_2312_00295.sondowS`: Sondow's product `S_n`.
* `Papers.arxiv_2312_00295.sondowL`: the logarithmic combination `L_n = d_{2n}⁻¹ log S_n`.
* `Papers.arxiv_2312_00295.sondowA`: the harmonic-binomial sum
  `A_n = ∑_{j=0}^n \binom{n}{j}^2 H_{n+j}`.
* `Papers.arxiv_2312_00295.realBeta`: real part of `Complex.betaIntegral` on positive parameters.
* `Papers.arxiv_2312_00295.sondowL_eq_neg_sum_harmonic_log_factorial`: exact identity expressing
  `L_n` in terms of harmonic differences and logarithms of factorials.
* `Papers.arxiv_2312_00295.exists_int_lcmUpto_mul_sondowA`: integrality of `d_{2n} A_n`.

## Source correspondence

* `main.tex` lines 44–58 (Section 1, equations `(1)`–`(7)`).
* `main.tex` line 163 (Section 2, equation `(38)`).

## Formalization Notes

None for the definitions and algebraic identities in this module.
-/

@[expose] public section

open scoped BigOperators Nat

open MeasureTheory

namespace Papers.arxiv_2312_00295

/-- The integrand `(1 - x) / ((1 - x * y) * (-Real.log (x * y)))` in Sondow's double integral
representation of Euler's constant. -/
noncomputable def gammaIntegrand (p : ℝ × ℝ) : ℝ :=
  (1 - p.1) / ((1 - p.1 * p.2) * (-Real.log (p.1 * p.2)))

/-- Unfolding lemma for `gammaIntegrand`. -/
theorem gammaIntegrand_def (p : ℝ × ℝ) :
    gammaIntegrand p = (1 - p.1) / ((1 - p.1 * p.2) * (-Real.log (p.1 * p.2))) :=
  rfl

/-- Sondow's double integral `∫₀¹ ∫₀¹ (1 - x) / ((1 - x * y) * (-log (x * y))) dx dy`. -/
noncomputable def gammaDoubleIntegral : ℝ :=
  ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, gammaIntegrand p

/-- Unfolding lemma for `gammaDoubleIntegral`. -/
theorem gammaDoubleIntegral_def :
    gammaDoubleIntegral = ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, gammaIntegrand p :=
  rfl

/-- The integrand `((x * (1 - x) * y * (1 - y)) ^ n) / ((1 - x * y) * (-Real.log (x * y)))`
defining Sondow's integral `I_n`. -/
noncomputable def sondowIntegrand (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n) / ((1 - p.1 * p.2) * (-Real.log (p.1 * p.2)))

/-- Unfolding lemma for `sondowIntegrand`. -/
theorem sondowIntegrand_def (n : ℕ) (p : ℝ × ℝ) :
    sondowIntegrand n p =
      ((p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n) / ((1 - p.1 * p.2) * (-Real.log (p.1 * p.2))) :=
  rfl

/-- Sondow's double integral `I_n` on `(0, 1) × (0, 1)`. -/
noncomputable def sondowIntegral (n : ℕ) : ℝ :=
  ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, sondowIntegrand n p

/-- Unfolding lemma for `sondowIntegral`. -/
theorem sondowIntegral_def (n : ℕ) :
    sondowIntegral n = ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, sondowIntegrand n p :=
  rfl

/-- Sondow's product
`S_n = ∏_{k=1}^n ∏_{i=0}^{min(k-1, n-k)} ∏_{j=i+1}^{n-i} (n + k)^{(2 d_{2n} / j) \binom{n}{i}^2}`
where `d_{2n} = Nat.lcmUpto (2 * n)`. -/
noncomputable def sondowS (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n,
    ∏ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
      ∏ j ∈ Finset.Icc (i + 1) (n - i),
        ((n + k : ℝ) ^ ((2 * ((2 * n).lcmUpto : ℝ) / (j : ℝ)) * ((n.choose i : ℝ) ^ 2)))

/-- Unfolding lemma for `sondowS`. -/
theorem sondowS_def (n : ℕ) :
    sondowS n =
      ∏ k ∈ Finset.Icc 1 n,
        ∏ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
          ∏ j ∈ Finset.Icc (i + 1) (n - i),
            ((n + k : ℝ) ^ ((2 * ((2 * n).lcmUpto : ℝ) / (j : ℝ)) * ((n.choose i : ℝ) ^ 2))) :=
  rfl

/-- Sondow's logarithmic quantity `L_n = d_{2n}⁻¹ log S_n`. -/
noncomputable def sondowL (n : ℕ) : ℝ :=
  ((2 * n).lcmUpto : ℝ)⁻¹ * Real.log (sondowS n)

/-- Unfolding lemma for `sondowL`. -/
theorem sondowL_def (n : ℕ) :
    sondowL n = ((2 * n).lcmUpto : ℝ)⁻¹ * Real.log (sondowS n) :=
  rfl

/-- Sondow's harmonic-binomial sum `A_n = ∑_{j=0}^n \binom{n}{j}^2 H_{n+j}`. -/
noncomputable def sondowA (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * (harmonic (n + j) : ℝ)

/-- Unfolding lemma for `sondowA`. -/
theorem sondowA_def (n : ℕ) :
    sondowA n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * (harmonic (n + j) : ℝ) :=
  rfl

/-- The real Beta function `B(p, q)`, defined as the real part of `Complex.betaIntegral p q`. -/
noncomputable def realBeta (p q : ℝ) : ℝ :=
  (Complex.betaIntegral p q).re

/-- Unfolding lemma for `realBeta`. -/
theorem realBeta_def (p q : ℝ) : realBeta p q = (Complex.betaIntegral p q).re :=
  rfl

/-- Evaluation of `realBeta u (n + 1)` as `n! / ∏_{j=0}^n (u + j)` for `0 < u`. -/
theorem realBeta_nat_add_one_right {u : ℝ} (hu : 0 < u) (n : ℕ) :
    realBeta u (n + 1) = (n ! : ℝ) / ∏ j ∈ Finset.range (n + 1), (u + (j : ℝ)) := by
  have hu' : 0 < (u : ℂ).re := by simpa using hu
  rw [realBeta_def]
  push_cast
  rw [Complex.betaIntegral_eval_nat_add_one_right hu' n]
  have hprod : (∏ j ∈ Finset.range (n + 1), ((u : ℂ) + (j : ℂ))) =
      ((∏ j ∈ Finset.range (n + 1), (u + (j : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hprod, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma finset_one_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma finset_single_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) {a : α} (ha : a ∈ s) : f a ≤ ∏ x ∈ s, f x := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (le_trans zero_le_one (hf a ha))
    (finset_one_le_prod (s.erase a) f fun x hx ↦ hf x (Finset.mem_of_mem_erase hx))

/-- Every factor in `sondowS n` is strictly positive, so `0 < sondowS n`. -/
theorem sondowS_pos (n : ℕ) : 0 < sondowS n := by
  rw [sondowS_def]
  refine Finset.prod_pos fun k hk ↦ Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine Real.rpow_pos_of_pos ?_ _
  positivity

/-- For all `n`, `1 ≤ sondowS n`. -/
theorem one_le_sondowS (n : ℕ) : 1 ≤ sondowS n := by
  rw [sondowS_def]
  refine finset_one_le_prod _ _ fun k hk ↦
    finset_one_le_prod _ _ fun i _ ↦ finset_one_le_prod _ _ fun j _ ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine Real.one_le_rpow ?_ ?_
  · have : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k)
    simpa using this
  · positivity

/-- For `1 ≤ n`, `1 < sondowS n` and hence `0 < Real.log (sondowS n)`. -/
theorem one_lt_sondowS {n : ℕ} (hn : 1 ≤ n) : 1 < sondowS n := by
  rw [sondowS_def]
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have h0 : 0 ∈ Finset.Icc 0 (min (1 - 1) (n - 1)) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hj1 : 1 ∈ Finset.Icc (0 + 1) (n - 0) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hbase : ∀ k ∈ Finset.Icc 1 n, ∀ j : ℕ, (1 : ℝ) ≤ (n + k : ℝ) := by
    intro k hk _
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k)
    simpa using this
  refine lt_of_lt_of_le ?_ (finset_single_le_prod _ _ (fun k hk ↦
    finset_one_le_prod _ _ fun i _ ↦ finset_one_le_prod _ _ fun j _ ↦
      Real.one_le_rpow (hbase k hk j) (by positivity)) h1)
  refine lt_of_lt_of_le ?_ (finset_single_le_prod _ _ (fun i _ ↦
    finset_one_le_prod _ _ fun j _ ↦
      Real.one_le_rpow (hbase 1 h1 j) (by positivity)) h0)
  refine lt_of_lt_of_le ?_ (finset_single_le_prod _ _ (fun j _ ↦
    Real.one_le_rpow (hbase 1 h1 j) (by positivity)) hj1)
  refine Real.one_lt_rpow ?_ ?_
  · have : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    simpa using this
  · have hlcm : (0 : ℝ) < ((2 * n).lcmUpto : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos _)
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
    positivity

/-- Logarithm of `sondowS n` as a triple sum. -/
theorem log_sondowS_eq (n : ℕ) :
    Real.log (sondowS n) =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
          ∑ j ∈ Finset.Icc (i + 1) (n - i),
            ((2 * ((2 * n).lcmUpto : ℝ) / (j : ℝ)) * ((n.choose i : ℝ) ^ 2)) *
              Real.log (n + k : ℝ) := by
  rw [sondowS_def, Real.log_prod]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpos : (0 : ℝ) < (n + k : ℝ) := by positivity
        rw [Real.log_rpow hpos]
      · intro j _
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    · intro i _
      refine (Finset.prod_pos fun j _ ↦ ?_).ne'
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact Real.rpow_pos_of_pos (by positivity) _
  · intro k hk
    refine (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_).ne'
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact Real.rpow_pos_of_pos (by positivity) _

/-- Identity `log S_n = d_{2n} L_n`. -/
theorem log_sondowS_eq_lcmUpto_mul_sondowL (n : ℕ) :
    Real.log (sondowS n) = ((2 * n).lcmUpto : ℝ) * sondowL n := by
  have hlcm : ((2 * n).lcmUpto : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _)
  rw [sondowL_def, mul_inv_cancel_left₀ hlcm]

/-- Triple-sum formula for `L_n`. -/
theorem sondowL_eq_sum (n : ℕ) :
    sondowL n =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
          ∑ j ∈ Finset.Icc (i + 1) (n - i),
            (2 / (j : ℝ)) * ((n.choose i : ℝ) ^ 2) * Real.log (n + k : ℝ) := by
  have hlcm : ((2 * n).lcmUpto : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _)
  rw [sondowL_def, log_sondowS_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hlcm]

private lemma harmonic_Icc_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (j : ℝ) = (harmonic b : ℝ) - (harmonic a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m ham ih =>
    have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc (a + 1) m := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, one_div]
    ring

private lemma log_factorial_Icc_sub (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, Real.log (n + k : ℝ) =
      Real.log ((n + b)! : ℝ) - Real.log ((n + a)! : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m ham ih =>
    have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc (a + 1) m := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih, show n + (m + 1) = (n + m) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- Exact formula expressing `L_n` in terms of harmonic differences and logarithms of factorials:
`L_n = -∑_{j=0}^n \binom{n}{j}^2 2 (H_{n-j} - H_j) log ((n + j)!)`. -/
theorem sondowL_eq_neg_sum_harmonic_log_factorial (n : ℕ) :
    sondowL n =
      -∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j)! : ℝ)) := by
  have h1 : sondowL n =
      ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (n + 1),
        if i + 1 ≤ k ∧ k ≤ n - i then
          ∑ j ∈ Finset.Icc (i + 1) (n - i),
            (2 / (j : ℝ)) * ((n.choose i : ℝ) ^ 2) * Real.log (n + k : ℝ)
        else 0 := by
    rw [sondowL_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [h1, Finset.sum_comm]
  have h2 : (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 n,
      if i + 1 ≤ k ∧ k ≤ n - i then
        ∑ j ∈ Finset.Icc (i + 1) (n - i),
          (2 / (j : ℝ)) * ((n.choose i : ℝ) ^ 2) * Real.log (n + k : ℝ)
      else 0) =
    ∑ i ∈ Finset.range (n + 1),
      if i ≤ n - i then
        2 * (n.choose i : ℝ) ^ 2 * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ)) *
          (Real.log ((n + (n - i))! : ℝ) - Real.log ((n + i)! : ℝ))
      else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with hle
    · have hfilter :
          (Finset.Icc 1 n).filter (fun k ↦ i + 1 ≤ k ∧ k ≤ n - i) = Finset.Icc (i + 1) (n - i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter, hfilter]
      have hfactor : ∀ k ∈ Finset.Icc (i + 1) (n - i),
          (∑ j ∈ Finset.Icc (i + 1) (n - i),
            (2 / (j : ℝ)) * ((n.choose i : ℝ) ^ 2) * Real.log (n + k : ℝ)) =
          (2 * (n.choose i : ℝ) ^ 2 * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ))) *
            Real.log (n + k : ℝ) := by
        intro k _
        rw [← harmonic_Icc_sub hle, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, log_factorial_Icc_sub n hle]
    · apply Finset.sum_eq_zero
      intro k _
      split_ifs with hk
      · omega
      · rfl
  rw [h2]
  let f : ℕ → ℝ := fun i ↦
    (n.choose i : ℝ) ^ 2 *
      (2 * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ)) * Real.log ((n + i)! : ℝ))
  change (∑ i ∈ Finset.range (n + 1),
      if i ≤ n - i then
        2 * (n.choose i : ℝ) ^ 2 * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ)) *
          (Real.log ((n + (n - i))! : ℝ) - Real.log ((n + i)! : ℝ))
      else 0) = -∑ i ∈ Finset.range (n + 1), f i
  have hsym : ∀ i ∈ Finset.range (n + 1), -(f (n - i) + f i) =
      2 * (n.choose i : ℝ) ^ 2 * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ)) *
        (Real.log ((n + (n - i))! : ℝ) - Real.log ((n + i)! : ℝ)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [f, Nat.sub_sub_self hin, Nat.choose_symm hin]
    ring
  have hreflect : ∑ i ∈ Finset.range (n + 1), f (n - i) = ∑ i ∈ Finset.range (n + 1), f i :=
    Finset.sum_range_reflect f (n + 1)
  have hsum_pair :
      ∑ i ∈ Finset.range (n + 1), (f (n - i) + f i) = 2 * ∑ i ∈ Finset.range (n + 1), f i := by
    rw [Finset.sum_add_distrib, hreflect, two_mul]
  have hsplit : ∑ i ∈ Finset.range (n + 1), (f (n - i) + f i) =
      (∑ i ∈ Finset.range (n + 1), if i ≤ n - i then (f (n - i) + f i) else 0) +
      (∑ i ∈ Finset.range (n + 1), if ¬ i ≤ n - i then (f (n - i) + f i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hgt_sum : (∑ i ∈ Finset.range (n + 1), if ¬ i ≤ n - i then (f (n - i) + f i) else 0) =
      ∑ i ∈ Finset.range (n + 1), if i < n - i then (f (n - i) + f i) else 0 := by
    rw [← Finset.sum_range_reflect (fun i ↦ if ¬ i ≤ n - i then (f (n - i) + f i) else 0) (n + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hin]
    by_cases hlt : i < n - i
    · have h1' : (if ¬ n - i ≤ i then f i + f (n - i) else 0) = f i + f (n - i) := by
        split_ifs <;> [omega; rfl]
      have h2' : (if i < n - i then f (n - i) + f i else 0) = f (n - i) + f i := by
        split_ifs; rfl
      rw [h1', h2', add_comm]
    · have h1' : (if ¬ n - i ≤ i then f i + f (n - i) else 0) = 0 := by
        split_ifs <;> [rfl; omega]
      have h2' : (if i < n - i then f (n - i) + f i else 0) = 0 := by
        split_ifs; rfl
      rw [h1', h2']
  have heq_case : ∀ i ∈ Finset.range (n + 1), i = n - i → f (n - i) + f i = 0 := by
    intro i _ heq
    have h1' : f (n - i) = f i := by rw [← heq]
    rw [h1']
    dsimp [f]
    rw [← heq]
    ring
  have hle_vs_lt : (∑ i ∈ Finset.range (n + 1), if i ≤ n - i then (f (n - i) + f i) else 0) =
      ∑ i ∈ Finset.range (n + 1), if i < n - i then (f (n - i) + f i) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    split_ifs with h1' h2'
    · rfl
    · have heq : i = n - i := by omega
      exact heq_case i hi heq
    · omega
    · rfl
  have hrewrite : -(∑ i ∈ Finset.range (n + 1), if i ≤ n - i then (f (n - i) + f i) else 0) =
      ∑ i ∈ Finset.range (n + 1),
        if i ≤ n - i then
          2 * (n.choose i : ℝ) ^ 2 * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ)) *
            (Real.log ((n + (n - i))! : ℝ) - Real.log ((n + i)! : ℝ))
        else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    split_ifs with hle
    · exact hsym i hi
    · exact neg_zero
  linarith

/-- For every `n`, `d_{2n} A_n` is an integer, where `d_{2n} = Nat.lcmUpto (2 * n)`. -/
theorem exists_int_lcmUpto_mul_sondowA (n : ℕ) :
    ∃ m : ℤ, ((2 * n).lcmUpto : ℝ) * sondowA n = (m : ℝ) := by
  have hdvd : ∀ j ∈ Finset.range (n + 1), ∃ z : ℤ,
      ((2 * n).lcmUpto : ℚ) * ((n.choose j : ℚ) ^ 2 * harmonic (n + j)) = (z : ℚ) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hterm : ∀ k ∈ Finset.range (n + j), ∃ w : ℤ,
        ((2 * n).lcmUpto : ℚ) * ((k + 1 : ℚ)⁻¹) = (w : ℚ) := by
      intro k hk
      have hkm : k + 1 ≤ 2 * n := by
        have := Finset.mem_range.mp hk
        omega
      obtain ⟨c, hc⟩ := Nat.dvd_lcmUpto (Nat.succ_pos k) hkm
      refine ⟨(c : ℤ), ?_⟩
      have hcq : ((2 * n).lcmUpto : ℚ) = ((k + 1 : ℕ) : ℚ) * (c : ℚ) := by exact_mod_cast hc
      have hkpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast at hcq ⊢
      rw [hcq]
      field_simp [hkpos]
    choose w hw using hterm
    refine ⟨(n.choose j : ℤ) ^ 2 * ∑ k ∈ (Finset.range (n + j)).attach, w k.1 k.2, ?_⟩
    simp only [harmonic, Finset.mul_sum]
    rw [← Finset.sum_attach]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwk := hw k.1 k.2
    calc
      ((2 * n).lcmUpto : ℚ) * ((n.choose j : ℚ) ^ 2 * ((k.1 : ℚ) + 1)⁻¹)
          = (n.choose j : ℚ) ^ 2 * (((2 * n).lcmUpto : ℚ) * ((k.1 : ℚ) + 1)⁻¹) := by ring
      _ = (n.choose j : ℚ) ^ 2 * (w k.1 k.2 : ℚ) := by rw [hwk]
  choose z hz using hdvd
  refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, z j.1 j.2, ?_⟩
  rw [sondowA_def, Finset.mul_sum]
  have hcast : (∑ j ∈ Finset.range (n + 1),
      ((2 * n).lcmUpto : ℝ) * ((n.choose j : ℝ) ^ 2 * (harmonic (n + j) : ℝ))) =
    (((∑ j ∈ (Finset.range (n + 1)).attach, z j.1 j.2 : ℤ) : ℚ) : ℝ) := by
    rw [← Finset.sum_attach]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzj := congrArg (fun q : ℚ ↦ (q : ℝ)) (hz j.1 j.2)
    push_cast at hzj
    exact hzj
  simpa using hcast

/-- Base value `sondowA 0 = 0`. -/
@[simp]
theorem sondowA_zero : sondowA 0 = 0 := by
  simp [sondowA_def]

/-- Base value `sondowL 0 = 0`. -/
@[simp]
theorem sondowL_zero : sondowL 0 = 0 := by
  simp [sondowL_def, sondowS_def]

/-- Benchmark value `sondowA 1 = 5 / 2`. -/
theorem sondowA_one : sondowA 1 = 5 / 2 := by
  rw [sondowA_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [harmonic_succ]

/-- Benchmark value `sondowL 1 = 2 * Real.log 2`. -/
theorem sondowL_one : sondowL 1 = 2 * Real.log 2 := by
  rw [sondowL_eq_neg_sum_harmonic_log_factorial, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [harmonic_succ]

end Papers.arxiv_2312_00295
