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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2312_00295.Defs

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Papers.arxiv_2312_00295.BetaIntegral
import Papers.arxiv_2312_00295.HarmonicIdentity
import TauCeti.NumberTheory.LcmUpto

/-!
# Asymptotic Formulas, Irrationality Criterion, and Erratum Counterexample for `arXiv:2312.00295v1`

This module formalizes the asymptotic analysis of `A_n` and `L_n`, Sondow's irrationality
criterion for Euler's constant `γ`, the conditional deduction of `Irrational γ` from the
vanishing limit claim, and a counterexample demonstrating that asymptotic equivalence `u_n ~ v_n`
does not preserve limits of weighted fractional parts `c_n {u_n}`.

## Main declarations

* `Papers.arxiv_2312_00295.sondowA_sub_centralBinom_isBigO`: error bound
  `A_n - \binom{2n}{n} (γ + \log(3n/2)) = O(\binom{2n}{n} / n)`.
* `Papers.arxiv_2312_00295.sondowA_isEquivalent`: asymptotic formula
  `A_n ~ (4^n / \sqrt{\pi n}) (γ + \log(3/2) + \log n)`.
* `Papers.arxiv_2312_00295.sondowL_isBigO`: unconditional asymptotic error bound
  `L_n - \binom{2n}{n} \log(3n/2) = O(\binom{2n}{n} / n)`.
* `Papers.arxiv_2312_00295.sondowL_isEquivalent`: unconditional asymptotic formula
  `L_n ~ (4^n / \sqrt{\pi n}) (\log(3/2) + \log n)`.
* `Papers.arxiv_2312_00295.nonneg_lim_sondow_fract`: nonnegativity of the weighted fractional-part
  limit when it exists.
* `Papers.arxiv_2312_00295.fract_log_sondowS_eq`: unconditional reduction of `\{\log S_n\}` to
  `\{d_{2n} I_n - d_{2n} \binom{2n}{n} γ\}`.
* `Papers.arxiv_2312_00295.sondow_irrationality_criterion_of_asymp`: Sondow's sufficient condition
  for `Irrational Real.eulerMascheroniConstant` from Sondow's integral asymptotic.
* `Papers.arxiv_2312_00295.main_theorem_of_asymp_and_limit_zero`: conditional proof of the main
  theorem and `Irrational Real.eulerMascheroniConstant` assuming the integral asymptotic and the
  claimed zero limit.
* `Papers.arxiv_2312_00295.erratum_asymptotic_fract_counterexample`: counterexample showing
  `u ~ v` does not imply `lim c_n {u_n} = lim c_n {v_n}`.

## Source correspondence

* `main.tex` lines 59–70 (Section 1 equation `(8)` and Section 2
  main theorem).
* `main.tex` lines 165–228 (Lemma 4, equations `(47)`–`(61)`).

## Formalization notes

* In `main.tex` line 222 (equation `(59)`), `d_{2n}` is replaced by
  `e^{2n}` inside the fractional part `\{d_{2n} L_n\}` multiplied by `4^{2n} n / d_{2n}` on the
  grounds that `d_{2n} ~ e^{2n}`. This substitution is invalid in general, as shown by
  `erratum_asymptotic_fract_counterexample`, and the subsequent limit `(60)` is asserted without
  proof (supported only by a remark about Mathematica).
-/

public section

open scoped BigOperators Nat Topology
open Asymptotics Filter

namespace Papers.arxiv_2312_00295

private lemma abs_harmonic_sub_log_sub_gamma_le {m : ℕ} (hm : 1 ≤ m) :
    |(harmonic m : ℝ) - Real.log (m : ℝ) - Real.eulerMascheroniConstant| ≤ 1 / (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow : Real.eulerMascheroniSeq m < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hhigh : Real.eulerMascheroniConstant < Real.eulerMascheroniSeq' m :=
    Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  rw [Real.eulerMascheroniSeq] at hlow
  simp only [Real.eulerMascheroniSeq', hm0, ite_false] at hhigh
  have hpos : 0 < (harmonic m : ℝ) - Real.log (m : ℝ) - Real.eulerMascheroniConstant := by
    linarith
  have hlog : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have h1 : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ ((m : ℝ) + 1) / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    linarith
  rw [abs_of_pos hpos]
  linarith

private lemma sum_choose_sq_nat (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), n.choose j ^ 2 = (2 * n).choose n := by
  have hv := Nat.add_choose_eq n n n
  rw [← two_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n.choose i * n.choose j)]
    at hv
  rw [hv]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hjn, sq]

private lemma sum_choose_sq_real (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 = ((2 * n).choose n : ℝ) := by
  exact_mod_cast sum_choose_sq_nat n

private lemma sum_choose_sq_mul_log_symm (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          ((1 / 2 : ℝ) * (Real.log ((n + j : ℕ) : ℝ) + Real.log ((n + (n - j) : ℕ) : ℝ))) := by
  have hrefl :
      ∑ j ∈ Finset.range (n + 1),
          (n.choose (n - j) : ℝ) ^ 2 * Real.log ((n + (n - j) : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ) :=
    Finset.sum_range_reflect (fun j ↦ (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ)) (n + 1)
  have hrefl' :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + (n - j) : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ) := by
    rw [← hrefl]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.choose_symm hjn]
  have h2 :
      2 * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            (Real.log ((n + j : ℕ) : ℝ) + Real.log ((n + (n - j) : ℕ) : ℝ)) := by
    calc
      2 * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ)
          = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ)) +
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) ^ 2 * Real.log ((n + (n - j) : ℕ) : ℝ)) := by
              rw [hrefl', two_mul]
      _ = ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) ^ 2 *
              (Real.log ((n + j : ℕ) : ℝ) + Real.log ((n + (n - j) : ℕ) : ℝ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [show ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * (Real.log ((n + j : ℕ) : ℝ) + Real.log ((n + (n - j) : ℕ) : ℝ))) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (Real.log ((n + j : ℕ) : ℝ) + Real.log ((n + (n - j) : ℕ) : ℝ)) by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring]

private lemma half_log_pair_eq {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (1 / 2 : ℝ) * (Real.log ((n + j : ℕ) : ℝ) + Real.log ((n + (n - j) : ℕ) : ℝ)) =
      Real.log (3 * (n : ℝ) / 2) +
        (1 / 2 : ℝ) * Real.log (1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_pos : (0 : ℝ) < ((n + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_pos : (0 : ℝ) < ((n + (n - j) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
  have hu_le : (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 4 := by
    have hlow : -(1 / 2 : ℝ) ≤ 1 / 2 - (j : ℝ) / (n : ℝ) := by
      have : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hj_le
      linarith
    have hhigh : 1 / 2 - (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      have : (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) := by positivity
      linarith
    nlinarith
  have hpos_inner : (0 : ℝ) < 1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 := by linarith
  have hprod :
      ((n + j : ℕ) : ℝ) * ((n + (n - j) : ℕ) : ℝ) =
        (3 * (n : ℝ) / 2) ^ 2 * (1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2) := by
    have hsub : ((n + (n - j) : ℕ) : ℝ) = 2 * (n : ℝ) - (j : ℝ) := by
      have : n + (n - j) = 2 * n - j := by omega
      rw [this, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub, Nat.cast_add]
    field_simp [hn_pos.ne']
    ring
  rw [← Real.log_mul h1_pos.ne' h2_pos.ne', hprod,
    Real.log_mul (by positivity) hpos_inner.ne', Real.log_pow]
  push_cast
  ring

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hle1 : 1 - u ≤ 1 := by linarith
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hle1), ?_⟩
  have hinv := Real.one_sub_inv_le_log_of_pos hpos
  have hbound : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma mul_choose_eq_mul_choose_pred {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    j * n.choose j = n * (n - 1).choose (j - 1) := by
  have hpos : 0 < (j - 1) ! * (n - j) ! :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.mul_right_cancel hpos ?_
  have hfact_j : j * (j - 1) ! = j ! := Nat.mul_factorial_pred (by omega)
  have hfact_n : n * (n - 1) ! = n ! := Nat.mul_factorial_pred (by omega)
  have hsub : (n - 1) - (j - 1) = n - j := by omega
  calc
    (j * n.choose j) * ((j - 1) ! * (n - j) !)
        = n.choose j * (j * (j - 1) !) * (n - j) ! := by ring
    _ = n.choose j * j ! * (n - j) ! := by rw [hfact_j]
    _ = n ! := Nat.choose_mul_factorial_mul_factorial hjn
    _ = n * (n - 1) ! := hfact_n.symm
    _ = n * ((n - 1).choose (j - 1) * (j - 1) ! * ((n - 1) - (j - 1)) !) := by
        rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = (n * (n - 1).choose (j - 1)) * ((j - 1) ! * (n - j) !) := by rw [hsub]; ring

private lemma choose_mul_choose_ident {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    j * (n - j) * n.choose j ^ 2 = n ^ 2 * (n - 1).choose j * (n - 1).choose (j - 1) := by
  have h1 : j * n.choose j = n * (n - 1).choose (j - 1) :=
    mul_choose_eq_mul_choose_pred hj1 (by omega)
  have h2 : (n - j) * n.choose j = n * (n - 1).choose j := by
    rw [← Nat.choose_symm (by omega : j ≤ n),
      mul_choose_eq_mul_choose_pred (by omega) (by omega),
      ← Nat.choose_symm (by omega : n - j - 1 ≤ n - 1),
      show n - 1 - (n - j - 1) = j by omega]
  calc
    j * (n - j) * n.choose j ^ 2 = (j * n.choose j) * ((n - j) * n.choose j) := by ring
    _ = (n * (n - 1).choose (j - 1)) * (n * (n - 1).choose j) := by rw [h1, h2]
    _ = n ^ 2 * (n - 1).choose j * (n - 1).choose (j - 1) := by ring

private lemma sum_choose_sq_mul_step_nat {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), j * (n - j) * n.choose j ^ 2 =
      n ^ 2 * (2 * (n - 1)).choose n := by
  have hsplit :
      ∑ j ∈ Finset.range (n + 1), j * (n - j) * n.choose j ^ 2 =
        ∑ j ∈ Finset.Icc 1 (n - 1), j * (n - j) * n.choose j ^ 2 := by
    rw [Finset.range_eq_Ico]
    have h0 : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hn_ins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h0, Finset.sum_insert (by simp), hn_ins, Finset.sum_insert hnotmem]
    simp
  rw [hsplit]
  have hcongr :
      ∑ j ∈ Finset.Icc 1 (n - 1), j * (n - j) * n.choose j ^ 2 =
        n ^ 2 * ∑ k ∈ Finset.range (n - 1), (n - 1).choose (k + 1) * (n - 1).choose k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsucc : j - 1 + 1 = j := by omega
      rw [hsucc, choose_mul_choose_ident hj.1 hj.2]
      ring
  have hsum_full :
      ∑ k ∈ Finset.range (n - 1), (n - 1).choose (k + 1) * (n - 1).choose k =
        ∑ k ∈ Finset.range n, (n - 1).choose (k + 1) * (n - 1).choose k := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst hm
    simp [Finset.sum_range_succ]
  rw [hcongr, hsum_full]
  congr 1
  have hv := Nat.add_choose_eq (n - 1) (n - 1) n
  have h2m : (n - 1) + (n - 1) = 2 * (n - 1) := by omega
  rw [h2m, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k ↦ (n - 1).choose i * (n - 1).choose k),
    Finset.sum_range_succ'] at hv
  rw [hv, Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ n - 1 := by
    have := Finset.mem_range.mp hk
    omega
  have hsub : n - (k + 1) = n - 1 - k := by omega
  rw [hsub, ← Nat.choose_symm hkm, mul_comm]

private lemma sum_choose_sq_mul_sq_dev_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 ≤
      ((2 * n).choose n : ℝ) / (4 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 =
        (1 / 4 : ℝ) * ((2 * n).choose n : ℝ) -
          (∑ j ∈ Finset.range (n + 1), (j * (n - j) * n.choose j ^ 2 : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
    have h1 :
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 =
          ∑ j ∈ Finset.range (n + 1),
            ((1 / 4 : ℝ) * (n.choose j : ℝ) ^ 2 -
              ((j * (n - j) * n.choose j ^ 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      push_cast
      rw [Nat.cast_sub hjn]
      field_simp [hn_pos.ne']
      ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_choose_sq_real, ← Finset.sum_div]
  rw [hterm]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num [Finset.sum_range_succ]
  · have hstep :
        (∑ j ∈ Finset.range (n + 1), (j * (n - j) * n.choose j ^ 2 : ℕ) : ℝ) =
          (n : ℝ) ^ 2 * ((2 * (n - 1)).choose n : ℝ) := by
      exact_mod_cast sum_choose_sq_mul_step_nat (by omega)
    rw [hstep, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn_pos.ne')]
    have hbinom_rel :
        ((n : ℝ) - 1) * ((2 * n).choose n : ℝ) =
          2 * (2 * (n : ℝ) - 1) * ((2 * (n - 1)).choose n : ℝ) := by
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      subst hm_eq
      have hm1 : 1 ≤ m := by omega
      have hnat : m * (2 * (m + 1)).choose (m + 1) =
          2 * (2 * m + 1) * (2 * m).choose (m + 1) := by
        have h1 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
          have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [this, Nat.choose_succ_succ,
            ← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1),
            show 2 * m + 1 - (m + 1) = m by omega, two_mul]
          ring
        have h2 : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1),
            show 2 * m + 1 - m = m + 1 by omega]
          have hpred :=
            mul_choose_eq_mul_choose_pred (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)
          rwa [show 2 * m + 1 - 1 = 2 * m by omega] at hpred
        have h3 : (m + 1) * (2 * m).choose (m + 1) = m * (2 * m).choose m := by
          have hpred1 :=
            mul_choose_eq_mul_choose_pred (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m)
          have hpred2 :=
            mul_choose_eq_mul_choose_pred (by omega : 1 ≤ m) (by omega : m ≤ 2 * m)
          rw [show m + 1 - 1 = m by omega, show 2 * m - 1 = (m - 1) + m by omega] at hpred1
          rw [show 2 * m - 1 = (m - 1) + m by omega,
            ← Nat.choose_symm (by omega : m - 1 ≤ (m - 1) + m),
            show (m - 1) + m - (m - 1) = m by omega] at hpred2
          linarith
        calc
          m * (2 * (m + 1)).choose (m + 1)
              = 2 * (m * (2 * m + 1).choose m) := by rw [h1]; ring
          _ = 2 * (2 * m + 1) * (2 * m).choose (m + 1) := by nlinarith
      have hcast :
          ((m * (2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) =
            ((2 * (2 * m + 1) * (2 * m).choose (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      push_cast at hcast ⊢
      linarith
    have h4n2 : (0 : ℝ) < 4 * (n : ℝ) - 2 := by
      have : ((2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this
      linarith
    have hprev :
        ((2 * (n - 1)).choose n : ℝ) =
          ((n : ℝ) - 1) * ((2 * n).choose n : ℝ) / (4 * (n : ℝ) - 2) := by
      rw [eq_div_iff h4n2.ne']
      linarith
    rw [hprev]
    have hcb_nonneg : (0 : ℝ) ≤ ((2 * n).choose n : ℝ) := Nat.cast_nonneg _
    have h2n1_pos : (0 : ℝ) < 4 * (2 * (n : ℝ) - 1) := by linarith
    have hdiff :
        (1 / 4 : ℝ) * ((2 * n).choose n : ℝ) -
          ((n : ℝ) - 1) * ((2 * n).choose n : ℝ) / (4 * (n : ℝ) - 2) =
          ((2 * n).choose n : ℝ) / (4 * (2 * (n : ℝ) - 1)) := by
      rw [eq_div_iff h2n1_pos.ne', sub_mul]
      have hpart1 :
          (1 / 4 : ℝ) * ((2 * n).choose n : ℝ) * (4 * (2 * (n : ℝ) - 1)) =
            ((2 * n).choose n : ℝ) * (2 * (n : ℝ) - 1) := by ring
      have hpart2 :
          ((n : ℝ) - 1) * ((2 * n).choose n : ℝ) / (4 * (n : ℝ) - 2) * (4 * (2 * (n : ℝ) - 1)) =
            2 * ((n : ℝ) - 1) * ((2 * n).choose n : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff h4n2.ne']
        ring
      rw [hpart1, hpart2]
      ring
    rw [hdiff]
    gcongr
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith

/-- Asymptotic error bound for `A_n`:
`A_n - \binom{2n}{n} (γ + \log(3n/2)) = O(\binom{2n}{n} / n)`. -/
theorem sondowA_sub_centralBinom_isBigO :
    (fun n : ℕ ↦ sondowA n - ((2 * n).choose n : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (3 * (n : ℝ) / 2))) =O[Filter.atTop]
      (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcb_nonneg : (0 : ℝ) ≤ ((2 * n).choose n : ℝ) := Nat.cast_nonneg _
  have hdecomp :
      sondowA n - ((2 * n).choose n : ℝ) *
        (Real.eulerMascheroniConstant + Real.log (3 * (n : ℝ) / 2)) =
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            ((harmonic (n + j) : ℝ) - Real.log ((n + j : ℕ) : ℝ) - Real.eulerMascheroniConstant)) +
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 * Real.log (1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2)) := by
    have hsum1 :
        sondowA n - ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant =
          (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) ^ 2 *
              ((harmonic (n + j) : ℝ) - Real.log ((n + j : ℕ) : ℝ) -
                Real.eulerMascheroniConstant)) +
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ) := by
      rw [sondowA_def, ← sum_choose_sq_real, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum2 :
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ) =
          ((2 * n).choose n : ℝ) * Real.log (3 * (n : ℝ) / 2) +
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) ^ 2 *
                Real.log (1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2) := by
      rw [sum_choose_sq_mul_log_symm, ← sum_choose_sq_real, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [half_log_pair_eq hn hjn]
      ring
    linarith
  have hb1 :
      ‖∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          ((harmonic (n + j) : ℝ) - Real.log ((n + j : ℕ) : ℝ) - Real.eulerMascheroniConstant)‖ ≤
        ((2 * n).choose n : ℝ) / (n : ℝ) := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ Finset.range (n + 1),
          |(n.choose j : ℝ) ^ 2 *
            ((harmonic (n + j) : ℝ) - Real.log ((n + j : ℕ) : ℝ) - Real.eulerMascheroniConstant)|
          ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * (1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            gcongr
            refine (abs_harmonic_sub_log_sub_gamma_le (by omega)).trans ?_
            have : (n : ℝ) ≤ ((n + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            exact one_div_le_one_div_of_le hn_pos this
      _ = ((2 * n).choose n : ℝ) / (n : ℝ) := by
            rw [← Finset.sum_mul, sum_choose_sq_real, one_div, ← div_eq_mul_inv]
  have hb2 :
      ‖(1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 * Real.log (1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2)‖ ≤
        ((2 * n).choose n : ℝ) / (4 * (n : ℝ)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    have hsum_le :
        ∑ j ∈ Finset.range (n + 1),
            |(n.choose j : ℝ) ^ 2 *
              Real.log (1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2)| ≤
          2 * (((2 * n).choose n : ℝ) / (4 * (n : ℝ))) := by
      calc
        ∑ j ∈ Finset.range (n + 1),
            |(n.choose j : ℝ) ^ 2 *
              Real.log (1 - (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2)|
            ≤ ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) ^ 2 * (2 * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn
              have hsq_le : (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 4 := by
                have hlow : -(1 / 2 : ℝ) ≤ 1 / 2 - (j : ℝ) / (n : ℝ) := by
                  have : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hj_le
                  linarith
                have hhigh : 1 / 2 - (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
                  have : (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) := by positivity
                  linarith
                nlinarith
              have hu0 : 0 ≤ (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 := by positivity
              have hu1 : (4 / 9 : ℝ) * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 2 := by linarith
              obtain ⟨hneg0, hneg_le⟩ := neg_log_one_sub_le_two_mul hu0 hu1
              rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonpos (by linarith)]
              gcongr
              linarith
        _ = 2 * ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) ^ 2 * (1 / 2 - (j : ℝ) / (n : ℝ)) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ 2 * (((2 * n).choose n : ℝ) / (4 * (n : ℝ))) := by
              gcongr
              exact sum_choose_sq_mul_sq_dev_le hn
    linarith
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [Real.norm_of_nonneg (div_nonneg hcb_nonneg hn_pos.le)]
  linarith [show ((2 * n).choose n : ℝ) / (4 * (n : ℝ)) ≤ ((2 * n).choose n : ℝ) / (n : ℝ) by
    gcongr
    linarith]

private lemma tendsto_inv_mul_log_factor {a : ℝ} :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) / (a + Real.log (n : ℝ))) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ a + Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop a
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  simpa [div_eq_mul_inv] using hinv.mul (tendsto_inv_atTop_zero.comp hlog)

private lemma isEquivalent_of_sub_isBigO_choose_div_nat {f : ℕ → ℝ} {a : ℝ}
    (hO : (fun n : ℕ ↦ f n - ((2 * n).choose n : ℝ) * (a + Real.log (3 * (n : ℝ) / 2)))
      =O[Filter.atTop] (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ))) :
    f ~[Filter.atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
        (a + Real.log (3 / 2) + Real.log (n : ℝ))) := by
  let g : ℕ → ℝ := fun n ↦ ((2 * n).choose n : ℝ) * (a + Real.log (3 / 2) + Real.log (n : ℝ))
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) / (a + Real.log (3 / 2) + Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := tendsto_inv_mul_log_factor
  have hlo1 : (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ)) =o[Filter.atTop] g := by
    rw [isLittleO_iff_tendsto']
    · refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hcb_ne : ((2 * n).choose n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      simp only [g]
      field_simp [hcb_ne]
    · have hlog : Filter.Tendsto (fun n : ℕ ↦ a + Real.log (3 / 2) + Real.log (n : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop (a + Real.log (3 / 2))
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 0] with n hn hpos
      have hcb_ne : ((2 * n).choose n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      intro hzero
      exact absurd hzero (mul_ne_zero hcb_ne hpos.ne')
  have hO' :
      (fun n : ℕ ↦ f n - g n) =O[Filter.atTop] (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ)) := by
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog3 : Real.log (3 * (n : ℝ) / 2) = Real.log (3 / 2) + Real.log (n : ℝ) := by
      rw [show 3 * (n : ℝ) / 2 = (3 / 2 : ℝ) * (n : ℝ) by ring,
        Real.log_mul (by norm_num) hn_pos.ne']
    simp only [g, hlog3]
    ring
  have heq1 : f ~[Filter.atTop] g := (hO'.trans_isLittleO hlo1).isEquivalent
  have heq2 : g ~[Filter.atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
        (a + Real.log (3 / 2) + Real.log (n : ℝ))) :=
    Nat.isEquivalent_two_mul_choose.mul IsEquivalent.refl
  exact heq1.trans heq2

/-- Leading asymptotic formula for `A_n`:
`A_n ~ (4^n / \sqrt{\pi n}) (γ + \log(3/2) + \log n)`. -/
theorem sondowA_isEquivalent :
    sondowA ~[Filter.atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
        (Real.eulerMascheroniConstant + Real.log (3 / 2) + Real.log (n : ℝ))) :=
  isEquivalent_of_sub_isBigO_choose_div_nat sondowA_sub_centralBinom_isBigO

/-- Asymptotic error bound for `L_n` under Sondow's identity and `0 ≤ I_n ≤ 1 / n`:
`L_n - \binom{2n}{n} \log(3n/2) = O(\binom{2n}{n} / n)`. -/
theorem sondowL_isBigO_of_identity
    (h_id : ∀ n : ℕ, 1 ≤ n →
      sondowIntegral n =
        ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant + sondowL n - sondowA n)
    (h_bdd : ∀ n : ℕ, 1 ≤ n → 0 ≤ sondowIntegral n ∧ sondowIntegral n ≤ 1 / (n : ℝ)) :
    (fun n : ℕ ↦ sondowL n - ((2 * n).choose n : ℝ) * Real.log (3 * (n : ℝ) / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ)) := by
  have hI : sondowIntegral =O[Filter.atTop] (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h0, hle⟩ := h_bdd n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcb_ge : (1 : ℝ) ≤ ((2 * n).choose n : ℝ) :=
      Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
    rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
    refine hle.trans ?_
    gcongr
  have hsum := hI.add sondowA_sub_centralBinom_isBigO
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hid := h_id n hn
  change sondowIntegral n +
    (sondowA n - ((2 * n).choose n : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (3 * (n : ℝ) / 2))) =
    sondowL n - ((2 * n).choose n : ℝ) * Real.log (3 * (n : ℝ) / 2)
  linarith

/-- Leading asymptotic formula for `L_n` under Sondow's identity and `0 ≤ I_n ≤ 1 / n`:
`L_n ~ (4^n / \sqrt{\pi n}) (\log(3/2) + \log n)`. -/
theorem sondowL_isEquivalent_of_identity
    (h_id : ∀ n : ℕ, 1 ≤ n →
      sondowIntegral n =
        ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant + sondowL n - sondowA n)
    (h_bdd : ∀ n : ℕ, 1 ≤ n → 0 ≤ sondowIntegral n ∧ sondowIntegral n ≤ 1 / (n : ℝ)) :
    sondowL ~[Filter.atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
        (Real.log (3 / 2) + Real.log (n : ℝ))) := by
  have hO := sondowL_isBigO_of_identity h_id h_bdd
  have hO' :
      (fun n : ℕ ↦ sondowL n - ((2 * n).choose n : ℝ) * (0 + Real.log (3 * (n : ℝ) / 2)))
        =O[Filter.atTop] (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ)) := by
    simpa only [zero_add] using hO
  simpa only [zero_add] using isEquivalent_of_sub_isBigO_choose_div_nat hO'

/-- If the weighted fractional-part sequence `(4^{2n} n / d_{2n}) \{\log S_n\}` converges to `L`,
then `0 ≤ L`. -/
theorem nonneg_lim_sondow_fract {L : ℝ}
    (hL : Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds L)) :
    0 ≤ L := by
  refine ge_of_tendsto' hL fun n ↦ ?_
  have h1 : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ) := by positivity
  exact mul_nonneg h1 (Int.fract_nonneg _)

/-- Exact reduction of `\{\log S_n\}` to `\{d_{2n} I_n - d_{2n} \binom{2n}{n} γ\}` using Sondow's
identity and integrality of `d_{2n} A_n`. -/
theorem fract_log_sondowS_eq_of_identity
    (h_id : ∀ n : ℕ, 1 ≤ n →
      sondowIntegral n =
        ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant + sondowL n - sondowA n)
    {n : ℕ} (hn : 1 ≤ n) :
    Int.fract (Real.log (sondowS n)) =
      Int.fract (((2 * n).lcmUpto : ℝ) * sondowIntegral n -
        ((2 * n).lcmUpto : ℝ) * ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant) := by
  obtain ⟨m, hm⟩ := exists_int_lcmUpto_mul_sondowA n
  rw [log_sondowS_eq_lcmUpto_mul_sondowL]
  have hid := h_id n hn
  have hrewrite :
      ((2 * n).lcmUpto : ℝ) * sondowL n =
        (((2 * n).lcmUpto : ℝ) * sondowIntegral n -
          ((2 * n).lcmUpto : ℝ) * ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant) +
          (m : ℝ) := by
    linear_combination -((2 * n).lcmUpto : ℝ) * hid + hm
  rw [hrewrite, Int.fract_add_intCast]

private lemma lcmUpto_two_mul_add_one_dvd (m : ℕ) :
    (2 * m + 1).lcmUpto ∣ (m + 1).lcmUpto * (2 * m + 1).choose m := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero (by omega)))]
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp,
    Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero (by omega)),
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp,
    Nat.factorization_choose (b := p.log (2 * m + 1) + 1) hp (by omega) (Nat.lt_succ_self _)]
  have hsub :
      Finset.Ioc (p.log (m + 1)) (p.log (2 * m + 1)) ⊆
        (Finset.Ico 1 (p.log (2 * m + 1) + 1)).filter
          (fun i ↦ p ^ i ≤ m % p ^ i + (2 * m + 1 - m) % p ^ i) := by
    intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hlt_m1 : m + 1 < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt hi.1
    have hle_2m1 : p ^ i ≤ 2 * m + 1 :=
      (Nat.pow_le_pow_right hp.pos hi.2).trans (Nat.pow_log_le_self p (by omega))
    have hmod1 : m % p ^ i = m := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (2 * m + 1 - m) % p ^ i = m + 1 := by
      have : 2 * m + 1 - m = m + 1 := by omega
      rw [this]
      exact Nat.mod_eq_of_lt hlt_m1
    rw [hmod1, hmod2]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  omega

private lemma lcmUpto_two_mul_dvd {m : ℕ} (hm : 1 ≤ m) :
    (2 * m).lcmUpto ∣ 2 * (2 * m - 1).lcmUpto := by
  unfold Nat.lcmUpto
  refine Finset.lcm_dvd fun x hx ↦ ?_
  simp only [Finset.mem_Icc] at hx
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact dvd_mul_of_dvd_right (Nat.dvd_lcmUpto hx.1 (by omega)) 2
  · exact Nat.mul_dvd_mul_left 2 (Nat.dvd_lcmUpto hm (by omega))

private lemma lcmUpto_le_four_pow (n : ℕ) : n.lcmUpto ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · decide
    rcases n.even_or_odd with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases eq_or_ne m 0 with rfl | hm
      · decide
      have h1 : m + m + 1 = 2 * m + 1 := by ring
      rw [h1]
      calc
        (2 * m + 1).lcmUpto ≤ (m + 1).lcmUpto * (2 * m + 1).choose m :=
          Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega)))
            (lcmUpto_two_mul_add_one_dvd m)
        _ ≤ 4 ^ (m + 1) * 4 ^ m :=
          Nat.mul_le_mul (ih (m + 1) (by omega)) (Nat.choose_middle_le_pow m)
        _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf
    · have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h1]
      calc
        (2 * (m + 1)).lcmUpto ≤ 2 * (2 * (m + 1) - 1).lcmUpto :=
          Nat.le_of_dvd (mul_pos two_pos (Nat.lcmUpto_pos _)) (lcmUpto_two_mul_dvd (by omega))
        _ = 2 * (2 * m + 1).lcmUpto := by rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        _ ≤ 2 * 4 ^ (2 * m + 1) := Nat.mul_le_mul_left 2 (ih (2 * m + 1) (by omega))
        _ ≤ 4 * 4 ^ (2 * m + 1) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 ^ (2 * (m + 1)) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
          exact (pow_succ' 4 (2 * m + 1)).symm

/-- Sondow's irrationality criterion for Euler's constant `γ`: if
`lim_{n → ∞} (4^{2n} n / d_{2n}) \{\log S_n\} ≠ \pi / (6 \log 2)`, then `γ` is irrational. -/
theorem sondow_irrationality_criterion
    (h_id : ∀ n : ℕ, 1 ≤ n →
      sondowIntegral n =
        ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant + sondowL n - sondowA n)
    (h_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ sondowIntegral n)
    (h_asymp : sondowIntegral ~[Filter.atTop]
      (fun n : ℕ ↦ (Real.pi / (6 * Real.log 2)) * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n)))))
    (h_crit : ¬ Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds (Real.pi / (6 * Real.log 2)))) :
    Irrational Real.eulerMascheroniConstant := by
  by_contra h_rat
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h_rat
  let C : ℝ := Real.pi / (6 * Real.log 2)
  have hC_pos : 0 < C := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have h_ratio :
      Filter.Tendsto
        (fun n : ℕ ↦ sondowIntegral n / (C * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n)))))
        Filter.atTop (nhds 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp h_asymp
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h_lim_prod :
      Filter.Tendsto (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ)) * sondowIntegral n)
        Filter.atTop (nhds C) := by
    have hmul := h_ratio.const_mul C
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have h_ev_le : ∀ᶠ n in Filter.atTop,
      sondowIntegral n ≤ 2 * C * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n))) := by
    have hlt := (tendsto_order.mp h_ratio).2 2 one_lt_two
    filter_upwards [eventually_ge_atTop 1, hlt] with n hn hr
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < C * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n))) := by positivity
    rw [div_lt_iff₀ hden_pos] at hr
    linarith
  have h_ev_eq : ∀ᶠ (n : ℕ) in Filter.atTop,
      ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)) =
        ((4 : ℝ) ^ (2 * n) * (n : ℝ)) * sondowIntegral n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
    filter_upwards [eventually_ge_atTop (max (max q.den 1) N), h_ev_le] with n hn hle
    have hq_den : q.den ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hN_le : N ≤ n := (le_max_right _ _).trans hn
    have hdvd : q.den ∣ (2 * n).lcmUpto := Nat.dvd_lcmUpto q.pos (by omega)
    obtain ⟨c, hc⟩ := hdvd
    have hint_gamma :
        ∃ z : ℤ,
          ((2 * n).lcmUpto : ℝ) * ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant =
            (z : ℝ) := by
      refine ⟨(c : ℤ) * ((2 * n).choose n : ℤ) * q.num, ?_⟩
      rw [hq, Rat.cast_def, hc]
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      push_cast
      field_simp [hden_ne]
    obtain ⟨z, hz⟩ := hint_gamma
    rw [fract_log_sondowS_eq_of_identity h_id hn1, hz, sub_eq_add_neg, ← Int.cast_neg,
      Int.fract_add_intCast]
    have hx0 : 0 ≤ ((2 * n).lcmUpto : ℝ) * sondowIntegral n :=
      mul_nonneg (Nat.cast_nonneg _) (h_nonneg n hn1)
    have hlcm_le : ((2 * n).lcmUpto : ℝ) ≤ (4 : ℝ) ^ (2 * n) := by
      exact_mod_cast lcmUpto_le_four_pow (2 * n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx1 : ((2 * n).lcmUpto : ℝ) * sondowIntegral n < 1 := by
      calc
        ((2 * n).lcmUpto : ℝ) * sondowIntegral n
            ≤ (4 : ℝ) ^ (2 * n) * (2 * C * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n)))) :=
              mul_le_mul hlcm_le hle (h_nonneg n hn1) (by positivity)
        _ = (2 * C) / (n : ℝ) := by field_simp
        _ < 1 := by
              rw [div_lt_one hn_pos]
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN_le
              linarith
    rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
    have hlcm_ne : ((2 * n).lcmUpto : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _)
    field_simp [hlcm_ne]
  exact h_crit (h_lim_prod.congr' (h_ev_eq.mono fun _ h ↦ h.symm))

/-- Conditional deduction of the paper's main theorem and `Irrational Real.eulerMascheroniConstant`
from the claimed limit `(4^{2n} n / d_{2n}) \{\log S_n\} → 0`. -/
theorem main_theorem_of_sondow_limit_zero
    (h_id : ∀ n : ℕ, 1 ≤ n →
      sondowIntegral n =
        ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant + sondowL n - sondowA n)
    (h_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ sondowIntegral n)
    (h_asymp : sondowIntegral ~[Filter.atTop]
      (fun n : ℕ ↦ (Real.pi / (6 * Real.log 2)) * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n)))))
    (h_lim0 : Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds 0)) :
    (¬ Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds (Real.pi / (6 * Real.log 2)))) ∧
    Irrational Real.eulerMascheroniConstant := by
  have h_crit : ¬ Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds (Real.pi / (6 * Real.log 2))) := by
    intro h_eq
    have h0 := tendsto_nhds_unique h_lim0 h_eq
    have hpos : 0 < Real.pi / (6 * Real.log 2) := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    linarith
  exact ⟨h_crit, sondow_irrationality_criterion h_id h_nonneg h_asymp h_crit⟩

/-- Counterexample refuting the substitution of asymptotically equivalent quantities inside
weighted fractional parts: there exist sequences `u ~ v` and weights `c` such that `c_n {u_n}`
and `c_n {v_n}` converge to distinct limits. -/
theorem erratum_asymptotic_fract_counterexample :
    ∃ (u v c : ℕ → ℝ) (L₁ L₂ : ℝ),
      u ~[Filter.atTop] v ∧
      Filter.Tendsto (fun n ↦ c n * Int.fract (u n)) Filter.atTop (nhds L₁) ∧
      Filter.Tendsto (fun n ↦ c n * Int.fract (v n)) Filter.atTop (nhds L₂) ∧
      L₁ ≠ L₂ := by
  refine ⟨fun n ↦ (n : ℝ) + 1 / 4, fun n ↦ (n : ℝ) + 3 / 4, fun _ ↦ 1, 1 / 4, 3 / 4, ?_, ?_, ?_,
    by norm_num⟩
  · refine isEquivalent_of_tendsto_one ?_
    have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 + (1 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ))
    have hden : Filter.Tendsto (fun n : ℕ ↦ 1 + (3 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (3 / 4 : ℝ))
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.div_apply]
    field_simp [hn_ne]
  · have hconst : (fun n : ℕ ↦ (1 : ℝ) * Int.fract ((n : ℝ) + 1 / 4)) = fun _ ↦ 1 / 4 := by
      ext n
      rw [one_mul, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr (by norm_num)]
    rw [hconst]
    exact tendsto_const_nhds
  · have hconst : (fun n : ℕ ↦ (1 : ℝ) * Int.fract ((n : ℝ) + 3 / 4)) = fun _ ↦ 3 / 4 := by
      ext n
      rw [one_mul, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr (by norm_num)]
    rw [hconst]
    exact tendsto_const_nhds

/-- Unconditional asymptotic error bound for `L_n` (Lemma 4, part 1):
`L_n - \binom{2n}{n} \log(3n/2) = O(\binom{2n}{n} / n)`. -/
theorem sondowL_isBigO :
    (fun n : ℕ ↦ sondowL n - ((2 * n).choose n : ℝ) * Real.log (3 * (n : ℝ) / 2))
      =O[Filter.atTop] (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (n : ℝ)) :=
  sondowL_isBigO_of_identity
    (fun _ hn ↦ sondowIntegral_eq_centralBinom_mul_gamma_add_sub hn)
    (fun n hn ↦ ⟨sondowIntegral_nonneg n, sondowIntegral_le_inv hn⟩)

/-- Unconditional leading asymptotic formula for `L_n`:
`L_n ~ (4^n / \sqrt{\pi n}) (\log(3/2) + \log n)`. -/
theorem sondowL_isEquivalent :
    sondowL ~[Filter.atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
        (Real.log (3 / 2) + Real.log (n : ℝ))) :=
  sondowL_isEquivalent_of_identity
    (fun _ hn ↦ sondowIntegral_eq_centralBinom_mul_gamma_add_sub hn)
    (fun n hn ↦ ⟨sondowIntegral_nonneg n, sondowIntegral_le_inv hn⟩)

/-- Unconditional exact reduction of `\{\log S_n\}` to
`\{d_{2n} I_n - d_{2n} \binom{2n}{n} γ\}`. -/
theorem fract_log_sondowS_eq {n : ℕ} (hn : 1 ≤ n) :
    Int.fract (Real.log (sondowS n)) =
      Int.fract (((2 * n).lcmUpto : ℝ) * sondowIntegral n -
        ((2 * n).lcmUpto : ℝ) * ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant) :=
  fract_log_sondowS_eq_of_identity
    (fun _ hm ↦ sondowIntegral_eq_centralBinom_mul_gamma_add_sub hm) hn

/-- Sondow's sufficient condition for the irrationality of Euler's constant `γ` from Sondow's
integral asymptotic `I_n ~ (\pi / (6 \log 2)) / (n 4^{2n})`. -/
theorem sondow_irrationality_criterion_of_asymp
    (h_asymp : sondowIntegral ~[Filter.atTop]
      (fun n : ℕ ↦ (Real.pi / (6 * Real.log 2)) * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n)))))
    (h_crit : ¬ Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds (Real.pi / (6 * Real.log 2)))) :
    Irrational Real.eulerMascheroniConstant :=
  sondow_irrationality_criterion
    (fun _ hn ↦ sondowIntegral_eq_centralBinom_mul_gamma_add_sub hn)
    (fun n _ ↦ sondowIntegral_nonneg n)
    h_asymp h_crit

/-- Conditional deduction of the paper's main theorem and `Irrational Real.eulerMascheroniConstant`
from Sondow's integral asymptotic and the claimed limit
`(4^{2n} n / d_{2n}) \{\log S_n\} → 0`. -/
theorem main_theorem_of_asymp_and_limit_zero
    (h_asymp : sondowIntegral ~[Filter.atTop]
      (fun n : ℕ ↦ (Real.pi / (6 * Real.log 2)) * (1 / ((n : ℝ) * (4 : ℝ) ^ (2 * n)))))
    (h_lim0 : Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds 0)) :
    (¬ Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ (2 * n) * (n : ℝ) / ((2 * n).lcmUpto : ℝ)) *
        Int.fract (Real.log (sondowS n)))
      Filter.atTop (nhds (Real.pi / (6 * Real.log 2)))) ∧
    Irrational Real.eulerMascheroniConstant :=
  main_theorem_of_sondow_limit_zero
    (fun _ hn ↦ sondowIntegral_eq_centralBinom_mul_gamma_add_sub hn)
    (fun n _ ↦ sondowIntegral_nonneg n)
    h_asymp h_lim0

end Papers.arxiv_2312_00295
