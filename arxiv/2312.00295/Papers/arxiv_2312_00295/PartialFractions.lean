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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Partial Fraction Decomposition and Stirling Identities for `arXiv:2312.00295v1`

This module formalizes the Stirling number evaluations, rising and falling factorial expansions,
the partial fraction decomposition of `1 / (x (x + 1) ... (x + n))^2` (Lemma 1 of
`arXiv:2312.00295v1`), and the resulting harmonic-binomial identity used in Lemma 3.

## Main declarations

* `Papers.arxiv_2312_00295.stirlingFirst_succ_two`: the Stirling identity
  `Nat.stirlingFirst (n + 1) 2 = n! * harmonic n`.
* `Papers.arxiv_2312_00295.ascPochhammer_coeff_eq_stirlingFirst`: expansion of the rising
  factorial polynomial in terms of unsigned Stirling numbers of the first kind.
* `Papers.arxiv_2312_00295.descPochhammer_coeff_eq_stirlingFirst`: expansion of the falling
  factorial polynomial in terms of signed Stirling numbers of the first kind.
* `Papers.arxiv_2312_00295.partialFractionA`: the simple-pole residue coefficient
  `a_k = 2 (H_k - H_{n-k}) / (k! (n - k)!)^2`.
* `Papers.arxiv_2312_00295.partialFractionB`: the double-pole coefficient
  `b_k = 1 / (k! (n - k)!)^2`.
* `Papers.arxiv_2312_00295.inv_prod_sq_eq_partial_fractions`: Lemma 1 of `arXiv:2312.00295v1`.
* `Papers.arxiv_2312_00295.sum_choose_sq_harmonic_sub_eq_zero`: the harmonic-binomial identity
  `∑_{j=0}^n \binom{n}{j}^2 (2 j (H_{n-j} - H_j) + 1) = 0` for `1 ≤ n`.

## Source correspondence

* `main.tex` lines 72–116
  (Section 2, Lemma 1, equations `(12)`–`(24)`).
* `main.tex` lines 153–159 (Section 2, equations `(36)`–`(37)`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Nat Polynomial

open Polynomial

namespace Papers.arxiv_2312_00295

/-- Unsigned Stirling number of the first kind `{n + 1 \brack 2} = n! H_n`. -/
theorem stirlingFirst_succ_two (n : ℕ) :
    (Nat.stirlingFirst (n + 1) 2 : ℚ) = (n ! : ℚ) * harmonic n := by
  induction n with
  | zero =>
    have h0 : Nat.stirlingFirst 1 2 = 0 := Nat.stirlingFirst_eq_zero_of_lt (by omega)
    simp [h0]
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ (n + 1) 1, Nat.cast_add, Nat.cast_mul, ih,
      Nat.stirlingFirst_one_right, harmonic_succ, Nat.factorial_succ]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast at hne ⊢
    field_simp [hne]

/-- Coefficient of `X^j` in the rising factorial polynomial `ascPochhammer R n` is
`{n \brack j}`. -/
theorem ascPochhammer_coeff_eq_stirlingFirst {R : Type*} [CommSemiring R] (n j : ℕ) :
    (ascPochhammer R n).coeff j = (Nat.stirlingFirst n j : R) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_add, Polynomial.coeff_add,
      mul_comm (ascPochhammer R n) X, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
    cases j with
    | zero =>
      cases n <;> simp [ih 0]
    | succ j =>
      rw [Polynomial.coeff_X_mul, ih j, ih (j + 1), Nat.stirlingFirst_succ_succ, Nat.cast_add,
        Nat.cast_mul]
      ring

/-- Coefficient of `X^j` in the falling factorial polynomial `descPochhammer R n` is
`(-1)^(n - j) {n \brack j}`. -/
theorem descPochhammer_coeff_eq_stirlingFirst {R : Type*} [CommRing R] (n j : ℕ) :
    (descPochhammer R n).coeff j = (-1 : R) ^ (n - j) * (Nat.stirlingFirst n j : R) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [descPochhammer_succ_right, sub_eq_add_neg, mul_add, Polynomial.coeff_add,
      mul_comm (descPochhammer R n) X, ← Polynomial.C_eq_natCast, ← Polynomial.C_neg,
      Polynomial.coeff_mul_C]
    cases j with
    | zero =>
      simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero]
      cases n <;> simp [ih 0]
    | succ j =>
      rw [Polynomial.coeff_X_mul, ih (j + 1), ih j, Nat.stirlingFirst_succ_succ, Nat.cast_add,
        Nat.cast_mul]
      by_cases hjn : j ≤ n
      · have hsub : n + 1 - (j + 1) = n - j := by omega
        have hsub2 : n - j = (n - (j + 1)) + 1 ∨ n < j + 1 := by omega
        rcases hsub2 with h1 | hlt
        · rw [hsub, h1, pow_succ]
          ring
        · have hz : Nat.stirlingFirst n (j + 1) = 0 := Nat.stirlingFirst_eq_zero_of_lt hlt
          rw [hsub, hz]
          simp
      · have hz1 : Nat.stirlingFirst n (j + 1) = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (by omega)
        have hz2 : Nat.stirlingFirst n j = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (by omega)
        rw [hz1, hz2]
        simp

/-- Simple-pole coefficient `a_k = 2 (H_k - H_{n-k}) / (k! (n - k)!)^2` in Lemma 1. -/
def partialFractionA (n k : ℕ) : ℚ :=
  2 * (harmonic k - harmonic (n - k)) / ((k ! * (n - k)!) : ℚ) ^ 2

/-- Unfolding lemma for `partialFractionA`. -/
theorem partialFractionA_def (n k : ℕ) :
    partialFractionA n k =
      2 * (harmonic k - harmonic (n - k)) / ((k ! * (n - k)!) : ℚ) ^ 2 :=
  rfl

/-- Double-pole coefficient `b_k = 1 / (k! (n - k)!)^2` in Lemma 1. -/
def partialFractionB (n k : ℕ) : ℚ :=
  1 / ((k ! * (n - k)!) : ℚ) ^ 2

/-- Unfolding lemma for `partialFractionB`. -/
theorem partialFractionB_def (n k : ℕ) :
    partialFractionB n k = 1 / ((k ! * (n - k)!) : ℚ) ^ 2 :=
  rfl

private noncomputable def fullProdPoly (K : Type*) [CommRing K] (n : ℕ) : K[X] :=
  ∏ j ∈ Finset.range (n + 1), (X + Polynomial.C (j : K))

private noncomputable def deletedProdPoly (K : Type*) [CommRing K] (n k : ℕ) : K[X] :=
  ∏ j ∈ (Finset.range (n + 1)).erase k, (X + Polynomial.C (j : K))

private lemma fullProdPoly_eq_mul_deleted {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n) :
    fullProdPoly K n = (X + Polynomial.C (k : K)) * deletedProdPoly K n k := by
  rw [fullProdPoly, deletedProdPoly]
  exact (Finset.mul_prod_erase (Finset.range (n + 1)) (fun j ↦ X + Polynomial.C (j : K))
    (Finset.mem_range.mpr (by omega))).symm

private lemma natDegree_fullProdPoly {K : Type*} [CommRing K] [Nontrivial K]
    (n : ℕ) : (fullProdPoly K n).natDegree = n + 1 := by
  rw [fullProdPoly, Polynomial.natDegree_prod_of_monic]
  · have hdeg : ∀ j ∈ Finset.range (n + 1), (X + Polynomial.C (j : K)).natDegree = 1 :=
      fun j _ ↦ Polynomial.natDegree_X_add_C (j : K)
    rw [Finset.sum_congr rfl hdeg]
    simp
  · intro j _
    exact Polynomial.monic_X_add_C (j : K)

private lemma natDegree_deletedProdPoly {K : Type*} [CommRing K] [Nontrivial K]
    {n k : ℕ} (hk : k ≤ n) : (deletedProdPoly K n k).natDegree = n := by
  rw [deletedProdPoly, Polynomial.natDegree_prod_of_monic]
  · have hdeg : ∀ j ∈ (Finset.range (n + 1)).erase k,
        (X + Polynomial.C (j : K)).natDegree = 1 :=
      fun j _ ↦ Polynomial.natDegree_X_add_C (j : K)
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range,
      Nat.add_sub_cancel, smul_eq_mul, mul_one]
  · intro j _
    exact Polynomial.monic_X_add_C (j : K)

private lemma prod_range_neg_sub {K : Type*} [CommRing K] (k : ℕ) :
    ∏ j ∈ Finset.range k, ((j : K) - (k : K)) = (-1 : K) ^ k * (k ! : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hshift : ∏ j ∈ Finset.range k, ((j : K) - ((k + 1 : ℕ) : K)) =
        (-1 : K) ^ k * ∏ j ∈ Finset.range k, (((k + 1 - j : ℕ) : K)) := by
      rw [← Finset.card_range k, ← Finset.prod_const (-1 : K), Finset.card_range,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k + 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [Nat.cast_sub hjk]
      ring
    have hfact : ∀ d : ℕ, ∏ j ∈ Finset.range d, (((d + 1 - j : ℕ) : K)) = ((d + 1)! : K) := by
      intro d
      induction d with
      | zero => simp
      | succ r ihr =>
        rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, Nat.cast_mul]
        have hcongr' : ∏ x ∈ Finset.range r, (((r + 1 + 1 - (x + 1) : ℕ) : K)) =
            ∏ x ∈ Finset.range r, (((r + 1 - x : ℕ) : K)) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          congr 1
          omega
        rw [hcongr', ihr, mul_comm]
    rw [hshift, hfact k, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma prod_Ioc_sub {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n) :
    ∏ j ∈ Finset.Ioc k n, ((j : K) - (k : K)) = ((n - k)! : K) := by
  have hbij : Finset.Ioc k n = (Finset.range (n - k)).map (addLeftEmbedding (k + 1)) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨j - k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hbij, Finset.prod_map]
  have hcongr : ∀ i ∈ Finset.range (n - k),
      (((addLeftEmbedding (k + 1) i : ℕ) : K) - (k : K)) = ((i + 1 : ℕ) : K) := by
    intro i _
    simp only [addLeftEmbedding_apply]
    push_cast
    ring
  rw [Finset.prod_congr rfl hcongr]
  clear hbij hcongr
  set m := n - k
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma eval_deletedProdPoly_neg {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n) :
    (deletedProdPoly K n k).eval (-(k : K)) =
      (-1 : K) ^ k * ((k ! * (n - k)!) : K) := by
  rw [deletedProdPoly, Polynomial.eval_prod]
  have hpart : (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Ioc k n := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ioc k n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ioc] at hj2
    omega
  rw [hpart, Finset.prod_union hdisj]
  have hcongr : ∀ j : ℕ,
      (Polynomial.X + Polynomial.C (j : K)).eval (-(k : K)) = (j : K) - (k : K) := by
    intro j
    simp [sub_eq_add_neg, add_comm]
  simp_rw [hcongr]
  rw [prod_range_neg_sub, prod_Ioc_sub hk]
  ring

private lemma sum_inv_sub_range_eq_neg_harmonic {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ∑ i ∈ Finset.range k, ((i : K) - (k : K))⁻¹ = -(harmonic k : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_sub, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast, neg_add, add_comm]
    have hshift : ∑ i ∈ Finset.range k, (((i + 1 : ℕ) : K) - ((k + 1 : ℕ) : K))⁻¹ =
        ∑ i ∈ Finset.range k, ((i : K) - (k : K))⁻¹ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      push_cast
      ring
    rw [hshift, ih]
    have hhk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast at hhk ⊢
    field_simp [hhk]
    ring

private lemma sum_inv_sub_eq_harmonic_sub {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ (Finset.range (n + 1)).erase k, ((i : K) - (k : K))⁻¹ =
      (harmonic (n - k) : K) - (harmonic k : K) := by
  have hpart : (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Ioc k n := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ioc k n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ioc] at hj2
    omega
  rw [hpart, Finset.sum_union hdisj, sum_inv_sub_range_eq_neg_harmonic]
  have hright : ∑ i ∈ Finset.Ioc k n, ((i : K) - (k : K))⁻¹ = (harmonic (n - k) : K) := by
    have hbij : Finset.Ioc k n = (Finset.range (n - k)).map (addLeftEmbedding (k + 1)) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨j - k - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hbij, Finset.sum_map]
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, addLeftEmbedding_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (((k + 1 + i : ℕ) : K) - (k : K))⁻¹ = ((i + 1 : ℕ) : K)⁻¹
    congr 1
    push_cast
    ring
  rw [hright]
  ring

private lemma eval_derivative_prod_linear {K : Type*} [Field K] (s : Finset ℕ) (a : K)
    (ha : ∀ j ∈ s, a + (j : K) ≠ 0) :
    (Polynomial.derivative (∏ j ∈ s, (X + Polynomial.C (j : K)))).eval a =
      (∏ j ∈ s, (a + (j : K))) * ∑ j ∈ s, (a + (j : K))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hai : a + (i : K) ≠ 0 := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, a + (j : K) ≠ 0 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, ih has]
    have heval_s : (∏ x ∈ s, (X + Polynomial.C (x : K)).eval a) = ∏ j ∈ s, (a + (j : K)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    rw [heval_s]
    field_simp [hai]

private lemma eval_derivative_deletedProdPoly_neg {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hk : k ≤ n) :
    (Polynomial.derivative (deletedProdPoly K n k)).eval (-(k : K)) =
      (deletedProdPoly K n k).eval (-(k : K)) *
        ((harmonic (n - k) : K) - (harmonic k : K)) := by
  rw [deletedProdPoly, eval_derivative_prod_linear]
  · have hprod : (∏ j ∈ (Finset.range (n + 1)).erase k, (-(k : K) + (j : K))) =
        (deletedProdPoly K n k).eval (-(k : K)) := by
      rw [deletedProdPoly, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    rw [hprod]
    congr 1
    have hsum : (∑ j ∈ (Finset.range (n + 1)).erase k, (-(k : K) + (j : K))⁻¹) =
        ∑ j ∈ (Finset.range (n + 1)).erase k, ((j : K) - (k : K))⁻¹ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, sum_inv_sub_eq_harmonic_sub hk]
  · intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    intro heq
    apply hjk
    rw [neg_add_eq_sub, sub_eq_zero] at heq
    exact Nat.cast_injective heq

private lemma X_add_C_dvd_deletedProdPoly {K : Type*} [CommRing K]
    {n k m : ℕ} (hm : m ≤ n) (hkm : k ≠ m) :
    (X + Polynomial.C (m : K)) ∣ deletedProdPoly K n k := by
  rw [deletedProdPoly]
  refine Finset.dvd_prod_of_mem _ ?_
  exact Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_range.mpr (by omega)⟩

private lemma finset_sum_poly_eval {K : Type*} [Semiring K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (x : K) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma cast_partialFractionA (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    (partialFractionA n k : K) =
      2 * ((harmonic k : K) - (harmonic (n - k) : K)) /
        (((k ! : K) * ((n - k)! : K)) ^ 2) := by
  rw [partialFractionA_def, sq, sq]
  push_cast
  rfl

private lemma cast_partialFractionB (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    (partialFractionB n k : K) = 1 / (((k ! : K) * ((n - k)! : K)) ^ 2) := by
  rw [partialFractionB_def, sq, sq]
  push_cast
  rfl

private lemma partialFraction_poly_identity (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (Polynomial.C (partialFractionA n k : K) * (X + Polynomial.C (k : K)) +
        Polynomial.C (partialFractionB n k : K)) *
        (deletedProdPoly K n k) ^ 2 = 1 := by
  let P : K[X] := ∑ k ∈ Finset.range (n + 1),
    (Polynomial.C (partialFractionA n k : K) * (X + Polynomial.C (k : K)) +
      Polynomial.C (partialFractionB n k : K)) *
      (deletedProdPoly K n k) ^ 2
  change P = 1
  suffices hzero : 1 - P = 0 from (sub_eq_zero.mp hzero).symm
  have hdvd_all : ∀ m ∈ Finset.range (n + 1), (X + Polynomial.C (m : K)) ^ 2 ∣ 1 - P := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have heval0 : (1 - P).eval (-(m : K)) = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero]
      dsimp [P]
      rw [finset_sum_poly_eval, Finset.sum_eq_single m]
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_pow, neg_add_cancel, mul_zero, zero_add,
          eval_deletedProdPoly_neg hmn, cast_partialFractionB]
        have hfact : ((m ! : K) * ((n - m)! : K)) ≠ 0 := by
          exact_mod_cast (by positivity : m ! * (n - m)! ≠ 0)
        have hsq : ((-1 : K) ^ m * ((m ! : K) * ((n - m)! : K))) ^ 2 =
            ((m ! : K) * ((n - m)! : K)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [hsq, one_div_mul_cancel (pow_ne_zero 2 hfact)]
      · intro k hk hkm
        obtain ⟨q, hq⟩ := X_add_C_dvd_deletedProdPoly (K := K) hmn hkm
        rw [hq]
        simp
      · intro hnot
        exact absurd hm hnot
    have hder0 : (Polynomial.derivative (1 - P)).eval (-(m : K)) = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, Polynomial.eval_neg,
        neg_eq_zero]
      dsimp [P]
      rw [Polynomial.derivative_sum, finset_sum_poly_eval, Finset.sum_eq_single m]
      · simp only [Polynomial.derivative_mul, Polynomial.derivative_add,
          Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_pow,
          Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
          zero_mul, add_zero, zero_add, mul_one, mul_zero, neg_add_cancel,
          eval_derivative_deletedProdPoly_neg hmn, eval_deletedProdPoly_neg hmn,
          cast_partialFractionA, cast_partialFractionB]
        have hfact : ((m ! : K) * ((n - m)! : K)) ≠ 0 := by
          exact_mod_cast (by positivity : m ! * (n - m)! ≠ 0)
        have hsq : ((-1 : K) ^ m * ((m ! : K) * ((n - m)! : K))) ^ 2 =
            ((m ! : K) * ((n - m)! : K)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [hsq]
        field_simp [hfact]
        rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
        ring
      · intro k hk hkm
        obtain ⟨q, hq⟩ := X_add_C_dvd_deletedProdPoly (K := K) hmn hkm
        rw [hq, mul_pow]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.add_one_sub_one,
          pow_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel,
          zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul, add_zero]
      · intro hnot
        exact absurd hm hnot
    have hdvd1 : (X + Polynomial.C (m : K)) ∣ 1 - P := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      exact heval0
    obtain ⟨q, hq⟩ := hdvd1
    have hdvd2 : (X + Polynomial.C (m : K)) ∣ q := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have hder_q := congrArg (fun f : K[X] ↦ (Polynomial.derivative f).eval (-(m : K))) hq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hder_q
      have hlin : -(m : K) + (m : K) = 0 := neg_add_cancel _
      rw [hlin, zero_mul, add_zero, hder0] at hder_q
      exact hder_q.symm
    obtain ⟨r, hr⟩ := hdvd2
    refine ⟨r, ?_⟩
    rw [hq, hr]
    ring
  have hprod_dvd : (fullProdPoly K n) ^ 2 ∣ 1 - P := by
    rw [fullProdPoly, ← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime ?_ hdvd_all
    intro i hi j hj hij
    refine IsCoprime.pow ?_
    have hne : ((i : K) - (j : K)) ≠ 0 := by
      intro heq
      apply hij
      exact Nat.cast_injective (sub_eq_zero.mp heq)
    refine ⟨Polynomial.C (((i : K) - (j : K))⁻¹), -Polynomial.C (((i : K) - (j : K))⁻¹), ?_⟩
    have hpoly_id : Polynomial.C (((i : K) - (j : K))⁻¹) * (X + Polynomial.C (i : K)) +
        -Polynomial.C (((i : K) - (j : K))⁻¹) * (X + Polynomial.C (j : K)) =
        Polynomial.C (((i : K) - (j : K))⁻¹ * ((i : K) - (j : K))) := by
      rw [map_mul, map_sub]
      ring
    rw [hpoly_id, inv_mul_cancel₀ hne, map_one]
  have hdeg_lt : (1 - P).natDegree < ((fullProdPoly K n) ^ 2).natDegree := by
    have hdeg_full : ((fullProdPoly K n) ^ 2).natDegree = 2 * n + 2 := by
      rw [Polynomial.natDegree_pow, natDegree_fullProdPoly]
      ring
    rw [hdeg_full]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le 1 P) ?_
    rw [Polynomial.natDegree_one]
    refine max_lt (by omega) ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun k hk ↦ ?_⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have hdeg_lin :
        (Polynomial.C (partialFractionA n k : K) * (X + Polynomial.C (k : K)) +
          Polynomial.C (partialFractionB n k : K)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      rw [Polynomial.natDegree_C]
      refine max_le ?_ (Nat.zero_le 1)
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_add_C]
    have hdeg_sq : ((deletedProdPoly K n k) ^ 2).natDegree = 2 * n := by
      rw [Polynomial.natDegree_pow, natDegree_deletedProdPoly hkn, mul_comm]
    omega
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt hprod_dvd hdeg_lt

/-- **Lemma 1** of `arXiv:2312.00295v1`: partial fraction decomposition
`1 / (∏_{j=0}^n (x + j))^2 = ∑_{k=0}^n a_k / (x + k) + ∑_{k=0}^n b_k / (x + k)^2`
over any field `K` of characteristic zero whenever `x + k ≠ 0` for all `0 ≤ k ≤ n`. -/
theorem inv_prod_sq_eq_partial_fractions {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {x : K} (hx : ∀ k ∈ Finset.range (n + 1), x + (k : K) ≠ 0) :
    1 / (∏ j ∈ Finset.range (n + 1), (x + (j : K))) ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (partialFractionA n k : K) / (x + (k : K)) +
        ∑ k ∈ Finset.range (n + 1), (partialFractionB n k : K) / (x + (k : K)) ^ 2 := by
  have hid := congrArg (fun f : K[X] ↦ f.eval x) (partialFraction_poly_identity K n)
  rw [finset_sum_poly_eval, Polynomial.eval_one] at hid
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow] at hid
  have hmul_eq : (∏ j ∈ Finset.range (n + 1), (x + (j : K))) ^ 2 *
      (∑ k ∈ Finset.range (n + 1), (partialFractionA n k : K) / (x + (k : K)) +
        ∑ k ∈ Finset.range (n + 1), (partialFractionB n k : K) / (x + (k : K)) ^ 2) = 1 := by
    rw [← hid, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hxk : x + (k : K) ≠ 0 := hx k hk
    have hsplit : (∏ j ∈ Finset.range (n + 1), (x + (j : K))) =
        (x + (k : K)) * (deletedProdPoly K n k).eval x := by
      have hp := congrArg (fun f : K[X] ↦ f.eval x) (fullProdPoly_eq_mul_deleted (K := K) hkn)
      simpa [fullProdPoly, Polynomial.eval_prod] using hp
    rw [hsplit]
    field_simp [hxk]
  exact (eq_one_div_of_mul_eq_one_right hmul_eq).symm

private lemma finset_sum_poly_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma deletedProdPoly_coeff_self {n k : ℕ} (hk : k ≤ n) :
    (deletedProdPoly ℚ n k).coeff n = 1 := by
  have hmonic : (deletedProdPoly ℚ n k).Monic := by
    rw [deletedProdPoly]
    exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (j : ℚ)
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_deletedProdPoly (K := ℚ) hk] at hmonic
  exact hmonic

private lemma deletedProdPoly_coeff_pred {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    (deletedProdPoly ℚ n k).coeff (n - 1) =
      ∑ j ∈ (Finset.range (n + 1)).erase k, (j : ℚ) := by
  rw [deletedProdPoly]
  have hgen : ∀ s : Finset ℕ, s.Nonempty →
      (∏ j ∈ s, (X + Polynomial.C (j : ℚ))).coeff (s.card - 1) = ∑ j ∈ s, (j : ℚ) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        Nat.add_sub_cancel]
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simp
      · have hmon : (∏ j ∈ s, (X + Polynomial.C (j : ℚ))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (j : ℚ)
        have hdeg : (∏ j ∈ s, (X + Polynomial.C (j : ℚ))).natDegree = s.card := by
          rw [Polynomial.natDegree_prod_of_monic]
          · have hdeg1 : ∀ j ∈ s, (X + Polynomial.C (j : ℚ)).natDegree = 1 :=
              fun j _ ↦ Polynomial.natDegree_X_add_C (j : ℚ)
            rw [Finset.sum_congr rfl hdeg1]
            simp
          · intro j _
            exact Polynomial.monic_X_add_C (j : ℚ)
        have hcard1 : 1 ≤ s.card := Finset.one_le_card.mpr hs'
        have hcoeff_top : (∏ j ∈ s, (X + Polynomial.C (j : ℚ))).coeff s.card = 1 := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at hmon
          exact hmon
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have hs_sub : s.card = (s.card - 1) + 1 := by omega
        conv_lhs =>
          arg 1
          rw [hs_sub, Polynomial.coeff_X_mul]
        rw [ih hs', hcoeff_top]
        ring
  have hne : ((Finset.range (n + 1)).erase k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
      Finset.card_range]
    omega
  have hcard : ((Finset.range (n + 1)).erase k).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range,
      Nat.add_sub_cancel]
  simpa [hcard] using hgen ((Finset.range (n + 1)).erase k) hne

/-- Harmonic-binomial identity used in Lemma 3 of `arXiv:2312.00295v1`:
`∑_{j=0}^n \binom{n}{j}^2 (2 j (H_{n-j} - H_j) + 1) = 0` for all `1 ≤ n`. -/
theorem sum_choose_sq_harmonic_sub_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℚ) ^ 2 * (2 * (j : ℚ) * (harmonic (n - j) - harmonic j) + 1) = 0 := by
  have hcoeff := congrArg (fun f : ℚ[X] ↦ f.coeff (2 * n)) (partialFraction_poly_identity ℚ n)
  have h1_zero : (1 : ℚ[X]).coeff (2 * n) = 0 := by
    rw [Polynomial.coeff_one]
    split_ifs <;> [omega; rfl]
  rw [h1_zero, finset_sum_poly_coeff] at hcoeff
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((Polynomial.C (partialFractionA n k : ℚ) * (X + Polynomial.C (k : ℚ)) +
        Polynomial.C (partialFractionB n k : ℚ)) *
        (deletedProdPoly ℚ n k) ^ 2).coeff (2 * n) =
      partialFractionA n k * ((k : ℚ) + 2 * ∑ j ∈ (Finset.range (n + 1)).erase k, (j : ℚ)) +
        partialFractionB n k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set Q := deletedProdPoly ℚ n k
    have hQdeg : Q.natDegree = n := natDegree_deletedProdPoly (K := ℚ) hkn
    have hQtop : Q.coeff n = 1 := deletedProdPoly_coeff_self hkn
    have hQpred : Q.coeff (n - 1) = ∑ j ∈ (Finset.range (n + 1)).erase k, (j : ℚ) :=
      deletedProdPoly_coeff_pred hkn hn
    have hQhi : ∀ d, n < d → Q.coeff d = 0 := fun d hd ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg]; exact hd)
    have hQ2_top : (Q ^ 2).coeff (2 * n) = 1 := by
      rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (n, n)]
      · rw [hQtop, mul_one]
      · intro p hp hne
        have hp_sum := Finset.mem_antidiagonal.mp hp
        rcases lt_or_gt_of_ne (fun h1 : p.1 = n ↦ hne (Prod.ext h1 (by omega))) with hlt | hgt
        · rw [hQhi p.2 (by omega), mul_zero]
        · rw [hQhi p.1 hgt, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    have hQ2_pred : (Q ^ 2).coeff (2 * n - 1) =
        2 * ∑ j ∈ (Finset.range (n + 1)).erase k, (j : ℚ) := by
      rw [sq, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Q.coeff i * Q.coeff j)]
      have hsub_len : (2 * n - 1).succ = 2 * n := by omega
      rw [hsub_len]
      have hsplit : ∑ i ∈ Finset.range (2 * n), Q.coeff i * Q.coeff (2 * n - 1 - i) =
          (∑ i ∈ Finset.range (2 * n),
            if i = n - 1 ∨ i = n then Q.coeff i * Q.coeff (2 * n - 1 - i) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hcase
        · rfl
        · by_cases h1 : i ≤ n
          · rw [hQhi (2 * n - 1 - i) (by omega), mul_zero]
          · rw [hQhi i (by omega), zero_mul]
      rw [hsplit]
      have htwo : (∑ i ∈ Finset.range (2 * n),
          if i = n - 1 ∨ i = n then Q.coeff i * Q.coeff (2 * n - 1 - i) else 0) =
          Q.coeff (n - 1) * Q.coeff (2 * n - 1 - (n - 1)) +
            Q.coeff n * Q.coeff (2 * n - 1 - n) := by
        have hmem1 : n - 1 ∈ Finset.range (2 * n) := Finset.mem_range.mpr (by omega)
        have hmem2 : n ∈ (Finset.range (2 * n)).erase (n - 1) :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
        have hrest : ∑ x ∈ ((Finset.range (2 * n)).erase (n - 1)).erase n,
            (if x = n - 1 ∨ x = n then Q.coeff x * Q.coeff (2 * n - 1 - x) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx2 : x ≠ n := (Finset.mem_erase.mp hx).1
          have hx1 : x ≠ n - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx1, hx2]
        rw [hrest]
        simp
      rw [htwo, show 2 * n - 1 - (n - 1) = n by omega, show 2 * n - 1 - n = n - 1 by omega,
        hQtop, hQpred]
      ring
    have h2n_succ : 2 * n = (2 * n - 1) + 1 := by omega
    have hXQ2 : (X * Q ^ 2).coeff (2 * n) = (Q ^ 2).coeff (2 * n - 1) := by
      conv_lhs => rw [h2n_succ]
      exact Polynomial.coeff_X_mul (Q ^ 2) (2 * n - 1)
    rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, add_mul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hXQ2, hQ2_top, hQ2_pred]
    ring
  have hcoeff' : ∑ k ∈ Finset.range (n + 1),
      (partialFractionA n k * ((k : ℚ) + 2 * ∑ j ∈ (Finset.range (n + 1)).erase k, (j : ℚ)) +
        partialFractionB n k) = 0 := by
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    symm
    simpa only [Rat.cast_id] using hterm k hk
  have hsumA_zero : ∑ k ∈ Finset.range (n + 1), partialFractionA n k = 0 := by
    have hrefl := Finset.sum_range_reflect (fun k ↦ partialFractionA n k) (n + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hneg : ∀ k ∈ Finset.range (n + 1), partialFractionA n (n - k) = -partialFractionA n k := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [partialFractionA_def, Nat.sub_sub_self hkn]
      ring
    have hsum_neg : ∑ k ∈ Finset.range (n + 1), partialFractionA n (n - k) =
        -∑ k ∈ Finset.range (n + 1), partialFractionA n k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hneg
    linarith
  have herase_sum : ∀ k ∈ Finset.range (n + 1),
      (k : ℚ) + 2 * ∑ j ∈ (Finset.range (n + 1)).erase k, (j : ℚ) =
        2 * (∑ j ∈ Finset.range (n + 1), (j : ℚ)) - (k : ℚ) := by
    intro k hk
    rw [← Finset.add_sum_erase (Finset.range (n + 1)) (fun j ↦ (j : ℚ)) hk]
    ring
  have hcoeff2 : ∑ k ∈ Finset.range (n + 1),
      (partialFractionA n k * (-(k : ℚ)) + partialFractionB n k) = 0 := by
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (partialFractionA n k * ((k : ℚ) + 2 * ∑ j ∈ (Finset.range (n + 1)).erase k, (j : ℚ)) +
          partialFractionB n k) =
      (2 * ∑ j ∈ Finset.range (n + 1), (j : ℚ)) *
        (∑ k ∈ Finset.range (n + 1), partialFractionA n k) +
      ∑ k ∈ Finset.range (n + 1),
        (partialFractionA n k * (-(k : ℚ)) + partialFractionB n k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [herase_sum k hk]
      ring
    rw [hsplit, hsumA_zero, mul_zero, zero_add] at hcoeff'
    exact hcoeff'
  have hscale : ((n ! : ℚ) ^ 2) *
      (∑ k ∈ Finset.range (n + 1),
        (partialFractionA n k * (-(k : ℚ)) + partialFractionB n k)) = 0 := by
    rw [hcoeff2, mul_zero]
  rw [Finset.mul_sum] at hscale
  rw [← hscale]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℚ) * ((k ! * (n - k)!) : ℚ) = (n ! : ℚ) := by
    have hnat : n.choose k * (k ! * (n - k)!) = n ! := by
      simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hkn
    exact_mod_cast hnat
  have hfact_ne : ((k ! * (n - k)!) : ℚ) ≠ 0 := by positivity
  rw [partialFractionA_def, partialFractionB_def, ← hchoose]
  field_simp [hfact_ne]
  ring

end Papers.arxiv_2312_00295
