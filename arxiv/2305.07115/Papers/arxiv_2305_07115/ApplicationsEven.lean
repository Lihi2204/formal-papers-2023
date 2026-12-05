module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07115.SubdivisionLaurent
public import Papers.arxiv_2305_07115.HolderSquaring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Even-`n` Subdivision Applications: 4-, 8-, and 12-Point Schemes

This module formalizes the three even-`n` (`n = 2m` for `m = 1, 2, 3`) application pairs of dual
`4m`-point binary approximating subdivision schemes and their induced `(6m - 1)`-point relaxed
quaternary schemes: 4-point/5-point (`beta4`, `e4`, `p = 5`), 8-point/11-12-point (`beta8`, `e8`,
`p = 9`), and 12-point/17-point (`beta12`, `e12`, `p = 13`). For each pair we prove mask
nonnegativity, affine invariance, exact rational quaternary coefficients, equivalence with two
binary steps, and exact binary and quaternary Laurent symbol factorizations.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `m = 1`: `cor1_binaryStep_rules`, `cor1_evenQuaternaryCoeffA_symbolic`,
  `cor1_evenQuaternaryCoeffB_symbolic`, `beta4`, `beta4_sum_one`, `beta4_nonneg`, `cor1_coeffA`,
  `cor1_coeffB`, `cor1_quaternary_eq_binary_comp`, `cor1_mask_sum_one`, `e4`,
  `binaryLaurent_beta4_factor`, `quaternaryLaurent_beta4_factor`.
- `m = 2`: `cor2_binaryStep_rules`, `beta8`, `beta8_sum_one`, `beta8_nonneg`, `cor2_coeffA`,
  `cor2_coeffB`, `cor2_quaternary_eq_binary_comp`, `cor2_mask_sum_one`, `e8`,
  `binaryLaurent_beta8_factor`, `quaternaryLaurent_beta8_factor`.
- `m = 3`: `cor3_binaryStep_rules`, `beta12`, `beta12_sum_one`, `beta12_nonneg`, `cor3_coeffA`,
  `cor3_coeffB`, `cor3_quaternary_eq_binary_comp`, `cor3_mask_sum_one`, `e12`,
  `binaryLaurent_beta12_factor`, `quaternaryLaurent_beta12_factor`.

## Source correspondence

Formalizes Section 3, Corollaries 3.1, 3.2, and 3.3 of Rabia Hameed and Sidra Nosheen,
`arXiv:2305.07115` (v1), and the associated Section 4 Laurent symbol factorizations:

- Corollary 3.1 (`\label{cor-1}`, `(\ref{constaa1})`, `(\ref{a41})`, `(\ref{constaa2})`,
  `(\ref{a42})`): `cor1_*`, `beta4*`, `e4*`, `binaryLaurent_beta4_factor`,
  `quaternaryLaurent_beta4_factor`.
- Corollary 3.2 (`(\ref{constaa})`, `(\ref{a43})`, `(\ref{const32})`, `(\ref{a44})`):
  `cor2_*`, `beta8*`, `e8*`, `binaryLaurent_beta8_factor`, `quaternaryLaurent_beta8_factor`.
- Corollary 3.3 (`(\ref{consta32})`, `(\ref{a45})`, `(\ref{const36})`, `(\ref{a66-1})`,
  `(\ref{a66-2})`): `cor3_*`, `beta12*`, `e12*`, `binaryLaurent_beta12_factor`,
  `quaternaryLaurent_beta12_factor`.
-/

public section

namespace Papers.arxiv_2305_07115

/-! ### Private Laurent & Summation Helpers -/

section PrivateHelpers

private lemma ite_nonneg {p : Prop} [Decidable p] {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ if p then a else b := by
  split_ifs <;> assumption

private lemma T_one_pow {R : Type*} [Semiring R] (j : ℕ) :
    (LaurentPolynomial.T 1 : LaurentPolynomial R) ^ j = LaurentPolynomial.T (j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; push_cast; rfl

private lemma laurent_coeff_sum {ι R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → LaurentPolynomial R) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_cons, ih]

private lemma laurent_coeff_C_mul_T {R : Type*} [Semiring R] (r : R) (a k : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T a).coeff k = if a = k then r else 0 := by
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero]

private lemma laurentCompSq_laurentOfCoeff {t : ℕ} (e : Fin (t + 1) → ℝ) :
    laurentCompSq (laurentOfCoeff e) =
      AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ))
        (laurentOfCoeff e) := by
  rw [laurentOfCoeff_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, laurentCompSq_C, laurentCompSq_T]
  have hT (a : ℤ) : (LaurentPolynomial.T a : LaurentPolynomial ℝ) = AddMonoidAlgebra.single a 1 :=
    by rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
  congr 1
  · rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]; simp
  · rw [hT, hT, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl

private lemma quaternary_factor_of_binary {n p t : ℕ} {d : ℤ}
    {β : ℤ → ℝ} {e : Fin (t + 1) → ℝ}
    (h : binaryLaurent n β =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ p *
        (LaurentPolynomial.T (-d) * laurentOfCoeff e)) :
    quaternaryLaurent n β =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ p *
        (LaurentPolynomial.T (-(1 + 3 * d)) * laurentOfCoeff (polyMulSq e)) := by
  rw [quaternaryLaurent_factor_transfer n p β _ h]
  congr 1
  rw [map_mul, laurentCompSq_T, laurentOfCoeff_polyMulSq, ← laurentCompSq_laurentOfCoeff]
  calc LaurentPolynomial.T (-1) * (LaurentPolynomial.T (-d) * laurentOfCoeff e) *
          (LaurentPolynomial.T (2 * -d) * laurentCompSq (laurentOfCoeff e))
      = (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-d) * LaurentPolynomial.T (2 * -d)) *
          (laurentOfCoeff e * laurentCompSq (laurentOfCoeff e)) := by ring
    _ = LaurentPolynomial.T (-(1 + 3 * d)) *
          (laurentOfCoeff e * laurentCompSq (laurentOfCoeff e)) := by
        rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; congr 2; ring

private lemma binaryLaurent_factor_of_coeff_eq {n p t : ℕ} (hdeg : p + t = 4 * n - 1) (hn : 1 ≤ n)
    (β : ℤ → ℚ) (eQ : Fin (t + 1) → ℚ) (e : Fin (t + 1) → ℝ)
    (he : ∀ i, e i = (eQ i : ℝ))
    (hcoeff : ∀ m : Fin (4 * n),
      (if m.1 % 2 = 0 then β (2 * ((m.1 / 2 : ℕ) : ℤ) - 2 * (n : ℤ) + 2)
       else β (2 * (n : ℤ) - 2 * ((m.1 / 2 : ℕ) : ℤ))) =
      (1 / 2 : ℚ) ^ p *
        ∑ i : Fin (t + 1), if i.1 ≤ m.1 then (Nat.choose p (m.1 - i.1) : ℚ) * eQ i else 0) :
    binaryLaurent n (fun k ↦ (β k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ p *
        (LaurentPolynomial.T (-(2 * (n : ℤ) - 1)) * laurentOfCoeff e) := by
  set d : ℤ := 2 * (n : ℤ) - 1
  have hpow :
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ p =
        ∑ j ∈ Finset.range (p + 1),
          LaurentPolynomial.C ((1 / 2 : ℝ) ^ p * (Nat.choose p j : ℝ)) *
            LaurentPolynomial.T (j : ℤ) := by
    rw [mul_pow, ← map_pow, add_comm (1 : LaurentPolynomial ℝ), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, T_one_pow, ← map_natCast LaurentPolynomial.C, map_mul]; ring
  have hrhs_sum :
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ p *
          (LaurentPolynomial.T (-d) * laurentOfCoeff e) =
        ∑ i : Fin (t + 1), ∑ j ∈ Finset.range (p + 1),
          LaurentPolynomial.C ((1 / 2 : ℝ) ^ p * ((Nat.choose p j : ℝ) * e i)) *
            LaurentPolynomial.T (((j + i.1 : ℕ) : ℤ) - d) := by
    rw [hpow, laurentOfCoeff_def, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc (LaurentPolynomial.C ((1 / 2 : ℝ) ^ p * (Nat.choose p j : ℝ)) *
              LaurentPolynomial.T (j : ℤ)) *
            (LaurentPolynomial.T (-d) *
              (LaurentPolynomial.C (e i) * LaurentPolynomial.T (i.1 : ℤ)))
        = (LaurentPolynomial.C ((1 / 2 : ℝ) ^ p * (Nat.choose p j : ℝ)) *
              LaurentPolynomial.C (e i)) *
            (LaurentPolynomial.T (j : ℤ) * LaurentPolynomial.T (i.1 : ℤ) *
              LaurentPolynomial.T (-d)) := by ring
      _ = LaurentPolynomial.C ((1 / 2 : ℝ) ^ p * ((Nat.choose p j : ℝ) * e i)) *
            LaurentPolynomial.T (((j + i.1 : ℕ) : ℤ) - d) := by
          rw [← map_mul, mul_assoc ((1 / 2 : ℝ) ^ p), ← LaurentPolynomial.T_add,
            ← LaurentPolynomial.T_add]
          rfl
  apply LaurentPolynomial.ext; intro k
  rw [hrhs_sum, laurent_coeff_sum]; simp_rw [laurent_coeff_sum, laurent_coeff_C_mul_T]
  by_cases hrange : -d ≤ k ∧ k ≤ 2 * (n : ℤ)
  · set mNat : ℕ := (k + d).toNat
    let m : Fin (4 * n) := ⟨mNat, by omega⟩
    have hrhs :
        (∑ i : Fin (t + 1), ∑ j ∈ Finset.range (p + 1),
          if ((j + i.1 : ℕ) : ℤ) - d = k then
            (1 / 2 : ℝ) ^ p * ((Nat.choose p j : ℝ) * e i) else 0) =
        ((1 / 2 : ℚ) ^ p *
          ∑ i : Fin (t + 1),
            if i.1 ≤ m.1 then (Nat.choose p (m.1 - i.1) : ℚ) * eQ i else 0 : ℚ) := by
      have hinner (i : Fin (t + 1)) :
          (∑ j ∈ Finset.range (p + 1),
            if ((j + i.1 : ℕ) : ℤ) - d = k then
              (1 / 2 : ℝ) ^ p * ((Nat.choose p j : ℝ) * e i) else 0) =
          (1 / 2 : ℝ) ^ p *
            (if i.1 ≤ mNat then (Nat.choose p (mNat - i.1) : ℝ) * e i else 0) := by
        by_cases hi : i.1 ≤ mNat
        · have heq : ∀ j : ℕ, (((j + i.1 : ℕ) : ℤ) - d = k) ↔ (j = mNat - i.1) := fun _ ↦ by
            omega
          simp_rw [heq, Finset.sum_ite_eq', Finset.mem_range]
          rw [ite_eq_left_iff.mpr (fun hn' ↦ (hn' hi).elim)]
          by_cases hle : mNat - i.1 < p + 1
          · rw [ite_eq_left_iff.mpr (fun hn' ↦ (hn' hle).elim)]
          · rw [ite_eq_right_iff.mpr (fun hp ↦ (hle hp).elim),
              Nat.choose_eq_zero_of_lt (by omega)]
            simp
        · rw [ite_eq_right_iff.mpr (fun hp ↦ (hi hp).elim), mul_zero]
          refine Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr (fun hp ↦ by omega)
      simp_rw [hinner, ← Finset.mul_sum]; push_cast; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [he, m]
    rw [hrhs, ← hcoeff m]
    by_cases hpar : mNat % 2 = 0
    · rw [show k = 2 * (((mNat / 2 : ℕ) : ℤ) - (n : ℤ) + 1) - 1 by omega,
        coeff_binaryLaurent_two_mul_sub_one, ite_eq_left_iff.mpr (fun _ ↦ by omega),
        ite_eq_left_iff.mpr (fun hn' ↦ (hn' hpar).elim)]
      congr 2; ring
    · rw [show k = 2 * (((mNat / 2 : ℕ) : ℤ) - (n : ℤ) + 1) by omega,
        coeff_binaryLaurent_two_mul, ite_eq_left_iff.mpr (fun _ ↦ by omega),
        ite_eq_right_iff.mpr (fun hp' ↦ (hpar hp').elim)]
      congr 2; ring
  · have hrhs0 :
        (∑ i : Fin (t + 1), ∑ j ∈ Finset.range (p + 1),
          if ((j + i.1 : ℕ) : ℤ) - d = k then
            (1 / 2 : ℝ) ^ p * ((Nat.choose p j : ℝ) * e i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j < p + 1 := Finset.mem_range.mp hj
      have hi' : i.1 < t + 1 := i.2
      exact ite_eq_right_iff.mpr (fun _ ↦ by omega)
    rw [hrhs0]
    rcases Int.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [coeff_binaryLaurent_two_mul, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    · rw [show 2 * q + 1 = 2 * (q + 1) - 1 by ring, coeff_binaryLaurent_two_mul_sub_one,
        ite_eq_right_iff.mpr (fun _ ↦ by omega)]

private lemma binaryStep_rules_of_Icc {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} {S : Finset ℤ} (hS : Finset.Icc (-(n : ℤ) + 1) n = S)
    (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β g (2 * φ - 1) = ∑ lam ∈ S, β (2 * lam) • g (φ + (lam - 1)) ∧
    binaryStep n β g (2 * φ) = ∑ lam ∈ S, β (2 - 2 * lam) • g (φ + lam) := by
  rw [binaryStep_two_mul_sub_one, binaryStep_two_mul, hS]
  exact ⟨Finset.sum_congr rfl fun _ _ ↦ by rw [add_sub_assoc], rfl⟩

private lemma evenQuaternaryCoeffA_of_Icc {m : ℕ} {S : Finset ℤ}
    (hS : Finset.Icc (-(m : ℤ) + 1) m = S) (β : ℤ → ℚ) (s : ℤ) :
    evenQuaternaryCoeffA m β s =
      ∑ lam ∈ S,
        if -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m - 1 then
          β (4 - 4 * lam) * β (-2 * (s - lam)) + β (2 - 4 * lam) * β (2 + 2 * (s - lam))
        else 0 := by
  rw [evenQuaternaryCoeffA_eq_sum, hS]

private lemma evenQuaternaryCoeffB_of_Icc {m : ℕ} {S : Finset ℤ}
    (hS : Finset.Icc (-(m : ℤ) + 1) m = S) (β : ℤ → ℚ) (s : ℤ) :
    evenQuaternaryCoeffB m β s =
      (∑ lam ∈ S,
        if -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m - 1 then
          β (4 - 4 * lam) * β (2 + 2 * (s - lam)) else 0) +
      (∑ lam ∈ S,
        if -(2 * (m : ℤ)) ≤ s - lam - 1 ∧ s - lam - 1 ≤ 2 * m - 1 then
          β (2 - 4 * lam) * β (-2 * (s - lam - 1)) else 0) := by
  rw [evenQuaternaryCoeffB_eq_sum, hS]

private lemma evenQuaternaryCoeffA_one {R : Type*} [CommSemiring R] (β : ℤ → R) (s : ℤ) :
    evenQuaternaryCoeffA 1 β s =
      (if -2 ≤ s ∧ s ≤ 1 then β 4 * β (-2 * s) + β 2 * β (2 + 2 * s) else 0) +
      (if -2 ≤ s - 1 ∧ s - 1 ≤ 1 then
        β 0 * β (-2 * (s - 1)) + β (-2) * β (2 + 2 * (s - 1)) else 0) := by
  rw [evenQuaternaryCoeffA_eq_sum]; norm_num only [Nat.cast_one, neg_add_cancel, mul_one]
  rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Int.reduceEq,
    not_false_eq_true]; norm_num

private lemma evenQuaternaryCoeffB_one {R : Type*} [CommSemiring R] (β : ℤ → R) (s : ℤ) :
    evenQuaternaryCoeffB 1 β s =
      ((if -2 ≤ s ∧ s ≤ 1 then β 4 * β (2 + 2 * s) else 0) +
       (if -2 ≤ s - 1 ∧ s - 1 ≤ 1 then β 0 * β (2 + 2 * (s - 1)) else 0)) +
      ((if -2 ≤ s - 1 ∧ s - 1 ≤ 1 then β 2 * β (-2 * (s - 1)) else 0) +
       (if -2 ≤ s - 2 ∧ s - 2 ≤ 1 then β (-2) * β (-2 * (s - 2)) else 0)) := by
  rw [evenQuaternaryCoeffB_eq_sum]; norm_num only [Nat.cast_one, neg_add_cancel, mul_one]
  rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Int.reduceEq,
    not_false_eq_true]
  rw [show s - 1 - 1 = s - 2 by ring]; norm_num

private lemma sum_fin3 (f : Fin 3 → ℚ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_three]

private lemma sum_fin7 (f : Fin 7 → ℚ) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

private lemma sum_fin11 (f : Fin 11 → ℚ) :
    ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ]; ring

end PrivateHelpers

/-! ### 1. 4-Point Binary and 5-Point Relaxed Quaternary Scheme (`m = 1`) -/

section Scheme4Point

/-- Explicit 4-point dual binary subdivision rules for a general mask `β`. -/
theorem cor1_binaryStep_rules {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep 2 β g (2 * φ - 1) =
        β (-2) • g (φ - 2) + β 0 • g (φ - 1) + β 2 • g φ + β 4 • g (φ + 1) ∧
    binaryStep 2 β g (2 * φ) =
        β 4 • g (φ - 1) + β 2 • g φ + β 0 • g (φ + 1) + β (-2) • g (φ + 2) := by
  obtain ⟨h1, h2⟩ := binaryStep_rules_of_Icc (n := 2) (S := {-1, 0, 1, 2}) (by decide) β g φ
  rw [h1, h2]; constructor <;>
    (simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceEq, or_self, not_false_eq_true]; norm_num [sub_eq_add_neg]; abel)

/-- Symbolic expansion of the five collapsed `A`-coefficients of the 5-point relaxed quaternary
scheme induced by a general 4-point binary mask `β`. -/
theorem cor1_evenQuaternaryCoeffA_symbolic {R : Type*} [CommSemiring R] (β : ℤ → R) :
    evenQuaternaryCoeffA 1 β (-2) = β 4 ^ 2 + β 2 * β (-2) ∧
    evenQuaternaryCoeffA 1 β (-1) = β 4 * β 2 + β 0 * β 4 + β 2 * β 0 + β (-2) ^ 2 ∧
    evenQuaternaryCoeffA 1 β 0 = β 4 * β 0 + β 0 * β 2 + β 2 ^ 2 + β (-2) * β 0 ∧
    evenQuaternaryCoeffA 1 β 1 = β 4 * β (-2) + β 0 ^ 2 + β 2 * β 4 + β (-2) * β 2 ∧
    evenQuaternaryCoeffA 1 β 2 = β 0 * β (-2) + β (-2) * β 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [evenQuaternaryCoeffA_one]; norm_num) <;> ring

/-- Symbolic expansion of the six collapsed `B`-coefficients of the 5-point relaxed quaternary
scheme induced by a general 4-point binary mask `β`. -/
theorem cor1_evenQuaternaryCoeffB_symbolic {R : Type*} [CommSemiring R] (β : ℤ → R) :
    evenQuaternaryCoeffB 1 β (-2) = β 4 * β (-2) ∧
    evenQuaternaryCoeffB 1 β (-1) = β 4 * β 0 + β 0 * β (-2) + β 2 * β 4 ∧
    evenQuaternaryCoeffB 1 β 0 = β 4 * β 2 + β 0 ^ 2 + β 2 ^ 2 + β (-2) * β 4 ∧
    evenQuaternaryCoeffB 1 β 1 = β 4 ^ 2 + β 0 * β 2 + β 2 * β 0 + β (-2) * β 2 ∧
    evenQuaternaryCoeffB 1 β 2 = β 0 * β 4 + β 2 * β (-2) + β (-2) * β 0 ∧
    evenQuaternaryCoeffB 1 β 3 = β (-2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [evenQuaternaryCoeffB_one]; norm_num) <;> ring

/-- Rational refinement mask of the 4-point dual binary approximating subdivision scheme. -/
def beta4 (k : ℤ) : ℚ :=
  if k = -2 then 1 / 384 else if k = 0 then 121 / 384
  else if k = 2 then 235 / 384 else if k = 4 then 9 / 128 else 0

/-- Defining equation for `beta4`. -/
theorem beta4_def : beta4 = fun k ↦
    if k = -2 then 1 / 384 else if k = 0 then 121 / 384
    else if k = 2 then 235 / 384 else if k = 4 then 9 / 128 else 0 := by rfl

/-- Pointwise evaluation of `beta4`. -/
theorem beta4_apply (k : ℤ) : beta4 k =
    if k = -2 then 1 / 384 else if k = 0 then 121 / 384
    else if k = 2 then 235 / 384 else if k = 4 then 9 / 128 else 0 := by rfl

/-- The 4-point binary mask `beta4` sums to `1`. -/
theorem beta4_sum_one : ∑ lam ∈ Finset.Icc (-1 : ℤ) 2, beta4 (2 * lam) = 1 := by
  rw [show Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceEq, or_self, not_false_eq_true, beta4_apply]; norm_num

/-- Every entry of the 4-point binary mask `beta4` is nonnegative. -/
theorem beta4_nonneg (k : ℤ) : 0 ≤ beta4 k := by
  rw [beta4_apply]; repeat first | refine ite_nonneg (by norm_num) ?_ | exact le_rfl

/-- Exact rational values of the five `A`-coefficients of the 5-point relaxed quaternary scheme. -/
theorem cor1_coeffA :
    evenQuaternaryCoeffA 1 beta4 (-2) = 241 / 36864 ∧
    evenQuaternaryCoeffA 1 beta4 (-1) = 1189 / 4608 ∧
    evenQuaternaryCoeffA 1 beta4 0 = 1209 / 2048 ∧
    evenQuaternaryCoeffA 1 beta4 1 = 83 / 576 ∧
    evenQuaternaryCoeffA 1 beta4 2 = 37 / 36864 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [evenQuaternaryCoeffA_one]; norm_num [beta4_apply])

/-- Exact rational values of the six `B`-coefficients of the 5-point relaxed quaternary scheme. -/
theorem cor1_coeffB :
    evenQuaternaryCoeffB 1 beta4 (-2) = 3 / 16384 ∧
    evenQuaternaryCoeffB 1 beta4 (-1) = 9733 / 147456 ∧
    evenQuaternaryCoeffB 1 beta4 0 = 38119 / 73728 ∧
    evenQuaternaryCoeffB 1 beta4 1 = 3213 / 8192 ∧
    evenQuaternaryCoeffB 1 beta4 2 = 3623 / 147456 ∧
    evenQuaternaryCoeffB 1 beta4 3 = 1 / 147456 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [evenQuaternaryCoeffB_one]; norm_num [beta4_apply])

/-- One step of the 5-point relaxed quaternary scheme equals two steps of the 4-point binary
scheme. -/
theorem cor1_quaternary_eq_binary_comp {M : Type*} [AddCommMonoid M] [Module ℚ M] (g : ℤ → M) :
    quaternaryEvenStep 1 beta4 g = binaryStep 2 beta4 (binaryStep 2 beta4 g) :=
  quaternaryEvenStep_eq_binaryStep_comp 1 beta4 g

/-- Both collapsed quaternary masks of the 5-point relaxed quaternary scheme sum to `1`. -/
theorem cor1_mask_sum_one :
    (∑ s ∈ Finset.Icc (-2 : ℤ) 2, evenQuaternaryCoeffA 1 beta4 s = 1) ∧
    (∑ s ∈ Finset.Icc (-2 : ℤ) 3, evenQuaternaryCoeffB 1 beta4 s = 1) := by
  simpa using evenQuaternary_mask_sum_one 1 beta4 (by simpa using beta4_sum_one)

private def e4Q : Fin 3 → ℚ := ![1 / 12, 11 / 6, 1 / 12]

/-- Residual symbol coefficient vector of the 4-point binary subdivision scheme after factoring
out `((1 + T) / 2) ^ 5`. -/
noncomputable def e4 : Fin 3 → ℝ := ![1 / 12, 11 / 6, 1 / 12]

/-- Defining equation for `e4`. -/
theorem e4_def : e4 = ![1 / 12, 11 / 6, 1 / 12] := by rfl

/-- Entrywise evaluation of `e4`. -/
@[simp]
theorem e4_apply (i : Fin 3) : e4 i = (![1 / 12, 11 / 6, 1 / 12] : Fin 3 → ℝ) i := by rfl

/-- Every entry of `e4` is nonnegative. -/
theorem e4_nonneg (i : Fin 3) : 0 ≤ e4 i := by
  fin_cases i <;> norm_num [e4_apply]

/-- Exact Laurent polynomial factorization of the 4-point binary symbol. -/
theorem binaryLaurent_beta4_factor :
    binaryLaurent 2 (fun k ↦ (beta4 k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 5 *
        (LaurentPolynomial.T (-3) * laurentOfCoeff e4) := by
  simpa using binaryLaurent_factor_of_coeff_eq (n := 2) (p := 5) (t := 2) (by decide) (by decide)
    beta4 e4Q e4 (fun i ↦ by fin_cases i <;> simp [e4Q]) fun m ↦ by
      rw [sum_fin3]; fin_cases m <;> norm_num [beta4_apply, e4Q, Nat.choose]

/-- Exact Laurent polynomial factorization of the 5-point relaxed quaternary symbol. -/
theorem quaternaryLaurent_beta4_factor :
    quaternaryLaurent 2 (fun k ↦ (beta4 k : ℝ)) =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ 5 *
        (LaurentPolynomial.T (-10) * laurentOfCoeff (polyMulSq e4)) := by
  simpa using quaternary_factor_of_binary (d := 3) binaryLaurent_beta4_factor

end Scheme4Point

/-! ### 2. 8-Point Binary and 11/12-Point Relaxed Quaternary Scheme (`m = 2`) -/

section Scheme8Point

/-- Explicit 8-point dual binary subdivision rules for a general mask `β`. -/
theorem cor2_binaryStep_rules {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep 4 β g (2 * φ - 1) =
        β (-6) • g (φ - 4) + β (-4) • g (φ - 3) + β (-2) • g (φ - 2) + β 0 • g (φ - 1) +
        β 2 • g φ + β 4 • g (φ + 1) + β 6 • g (φ + 2) + β 8 • g (φ + 3) ∧
    binaryStep 4 β g (2 * φ) =
        β 8 • g (φ - 3) + β 6 • g (φ - 2) + β 4 • g (φ - 1) + β 2 • g φ +
        β 0 • g (φ + 1) + β (-2) • g (φ + 2) + β (-4) • g (φ + 3) + β (-6) • g (φ + 4) := by
  obtain ⟨h1, h2⟩ := binaryStep_rules_of_Icc (n := 4)
    (S := {-3, -2, -1, 0, 1, 2, 3, 4}) (by decide) β g φ
  rw [h1, h2]; constructor <;>
    (simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceEq, or_self, not_false_eq_true]; norm_num [sub_eq_add_neg]; abel)

/-- Rational refinement mask of the 8-point dual binary approximating subdivision scheme. -/
def beta8 (k : ℤ) : ℚ :=
  if k = -6 then 1 / 82575360 else if k = -4 then 26039 / 27525120
  else if k = -2 then 1385999 / 27525120 else if k = 0 then 26672209 / 82575360
  else if k = 2 then 4210971 / 9175040 else if k = 4 then 1440007 / 9175040
  else if k = 6 then 806047 / 82575360 else if k = 8 then 243 / 9175040 else 0

/-- Defining equation for `beta8`. -/
theorem beta8_def : beta8 = fun k ↦
    if k = -6 then 1 / 82575360 else if k = -4 then 26039 / 27525120
    else if k = -2 then 1385999 / 27525120 else if k = 0 then 26672209 / 82575360
    else if k = 2 then 4210971 / 9175040 else if k = 4 then 1440007 / 9175040
    else if k = 6 then 806047 / 82575360 else if k = 8 then 243 / 9175040 else 0 := by rfl

/-- Pointwise evaluation of `beta8`. -/
theorem beta8_apply (k : ℤ) : beta8 k =
    if k = -6 then 1 / 82575360 else if k = -4 then 26039 / 27525120
    else if k = -2 then 1385999 / 27525120 else if k = 0 then 26672209 / 82575360
    else if k = 2 then 4210971 / 9175040 else if k = 4 then 1440007 / 9175040
    else if k = 6 then 806047 / 82575360 else if k = 8 then 243 / 9175040 else 0 := by rfl

/-- The 8-point binary mask `beta8` sums to `1`. -/
theorem beta8_sum_one : ∑ lam ∈ Finset.Icc (-3 : ℤ) 4, beta8 (2 * lam) = 1 := by
  rw [show Finset.Icc (-3 : ℤ) 4 = {-3, -2, -1, 0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceEq, or_self, not_false_eq_true, beta8_apply]; norm_num

/-- Every entry of the 8-point binary mask `beta8` is nonnegative. -/
theorem beta8_nonneg (k : ℤ) : 0 ≤ beta8 k := by
  rw [beta8_apply]; repeat first | refine ite_nonneg (by norm_num) ?_ | exact le_rfl

/-- Exact rational values of the eleven `A`-coefficients of the 11/12-point relaxed quaternary
scheme. -/
theorem cor2_coeffA :
    evenQuaternaryCoeffA 2 beta8 (-5) = 698627 / 852336259891200 ∧
    evenQuaternaryCoeffA 2 beta8 (-4) = 3879598117 / 284112086630400 ∧
    evenQuaternaryCoeffA 2 beta8 (-3) = 350941180003 / 142056043315200 ∧
    evenQuaternaryCoeffA 2 beta8 (-2) = 36602385889 / 676457349120 ∧
    evenQuaternaryCoeffA 2 beta8 (-1) = 5641800724981 / 20293720473600 ∧
    evenQuaternaryCoeffA 2 beta8 0 = 247891317863 / 579820584960 ∧
    evenQuaternaryCoeffA 2 beta8 1 = 527402518309 / 2536715059200 ∧
    evenQuaternaryCoeffA 2 beta8 2 = 2067049873661 / 71028021657600 ∧
    evenQuaternaryCoeffA 2 beta8 3 = 48690122269 / 56822417326080 ∧
    evenQuaternaryCoeffA 2 beta8 4 = 1902910423 / 852336259891200 ∧
    evenQuaternaryCoeffA 2 beta8 5 = 239 / 20293720473600 := by
  have hA := evenQuaternaryCoeffA_of_Icc (m := 2) (S := {-1, 0, 1, 2}) (by decide) beta8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hA]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Int.reduceEq, or_self, not_false_eq_true]; norm_num [beta8_apply])

/-- Exact rational values of the twelve `B`-coefficients of the 11/12-point relaxed quaternary
scheme. -/
theorem cor2_coeffB :
    evenQuaternaryCoeffB 2 beta8 (-5) = 27 / 84181359001600 ∧
    evenQuaternaryCoeffB 2 beta8 (-4) = 30898837 / 108233175859200 ∧
    evenQuaternaryCoeffB 2 beta8 (-3) = 1754117761421 / 6818690079129600 ∧
    evenQuaternaryCoeffB 2 beta8 (-2) = 32344488846199 / 2272896693043200 ∧
    evenQuaternaryCoeffB 2 beta8 (-1) = 163622535291293 / 1136448346521600 ∧
    evenQuaternaryCoeffB 2 beta8 0 = 12926815750607 / 32469952757760 ∧
    evenQuaternaryCoeffB 2 beta8 1 = 56015931444329 / 162349763788800 ∧
    evenQuaternaryCoeffB 2 beta8 2 = 104604880235159 / 1136448346521600 ∧
    evenQuaternaryCoeffB 2 beta8 3 = 75466139809 / 12025908428800 ∧
    evenQuaternaryCoeffB 2 beta8 4 = 148716800989 / 2272896693043200 ∧
    evenQuaternaryCoeffB 2 beta8 5 = 58359331 / 2272896693043200 ∧
    evenQuaternaryCoeffB 2 beta8 6 = 1 / 6818690079129600 := by
  have hB := evenQuaternaryCoeffB_of_Icc (m := 2) (S := {-1, 0, 1, 2}) (by decide) beta8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hB]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Int.reduceEq, or_self, not_false_eq_true]; norm_num [beta8_apply])

/-- One step of the 11/12-point relaxed quaternary scheme equals two steps of the 8-point binary
scheme. -/
theorem cor2_quaternary_eq_binary_comp {M : Type*} [AddCommMonoid M] [Module ℚ M] (g : ℤ → M) :
    quaternaryEvenStep 2 beta8 g = binaryStep 4 beta8 (binaryStep 4 beta8 g) :=
  quaternaryEvenStep_eq_binaryStep_comp 2 beta8 g

/-- Both collapsed quaternary masks of the 11/12-point relaxed quaternary scheme sum to `1`. -/
theorem cor2_mask_sum_one :
    (∑ s ∈ Finset.Icc (-5 : ℤ) 5, evenQuaternaryCoeffA 2 beta8 s = 1) ∧
    (∑ s ∈ Finset.Icc (-5 : ℤ) 6, evenQuaternaryCoeffB 2 beta8 s = 1) := by
  simpa using evenQuaternary_mask_sum_one 2 beta8 (by simpa using beta8_sum_one)

private def e8Q : Fin 7 → ℚ :=
  ![1 / 161280, 121 / 8960, 19493 / 53760, 50311 / 40320, 19493 / 53760, 121 / 8960, 1 / 161280]

/-- Residual symbol coefficient vector of the 8-point binary subdivision scheme after factoring
out `((1 + T) / 2) ^ 9`. -/
noncomputable def e8 : Fin 7 → ℝ :=
  ![1 / 161280, 121 / 8960, 19493 / 53760, 50311 / 40320, 19493 / 53760, 121 / 8960, 1 / 161280]

/-- Defining equation for `e8`. -/
theorem e8_def : e8 =
    ![1 / 161280, 121 / 8960, 19493 / 53760, 50311 / 40320, 19493 / 53760, 121 / 8960,
      1 / 161280] := by rfl

/-- Entrywise evaluation of `e8`. -/
@[simp]
theorem e8_apply (i : Fin 7) : e8 i =
    (![1 / 161280, 121 / 8960, 19493 / 53760, 50311 / 40320, 19493 / 53760, 121 / 8960,
      1 / 161280] : Fin 7 → ℝ) i := by rfl

/-- Every entry of `e8` is nonnegative. -/
theorem e8_nonneg (i : Fin 7) : 0 ≤ e8 i := by
  fin_cases i <;> norm_num [e8_apply]

/-- Exact Laurent polynomial factorization of the 8-point binary symbol. -/
theorem binaryLaurent_beta8_factor :
    binaryLaurent 4 (fun k ↦ (beta8 k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 9 *
        (LaurentPolynomial.T (-7) * laurentOfCoeff e8) := by
  simpa using binaryLaurent_factor_of_coeff_eq (n := 4) (p := 9) (t := 6) (by decide) (by decide)
    beta8 e8Q e8 (fun i ↦ by fin_cases i <;> simp [e8Q]) fun m ↦ by
      rw [sum_fin7]; fin_cases m <;> norm_num [beta8_apply, e8Q, Nat.choose]

/-- Exact Laurent polynomial factorization of the 11/12-point relaxed quaternary symbol. -/
theorem quaternaryLaurent_beta8_factor :
    quaternaryLaurent 4 (fun k ↦ (beta8 k : ℝ)) =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ 9 *
        (LaurentPolynomial.T (-22) * laurentOfCoeff (polyMulSq e8)) := by
  simpa using quaternary_factor_of_binary (d := 7) binaryLaurent_beta8_factor

end Scheme8Point

/-! ### 3. 12-Point Binary and 17-Point Relaxed Quaternary Scheme (`m = 3`) -/

section Scheme12Point

/-- Explicit 12-point dual binary subdivision rules for a general mask `β`. -/
theorem cor3_binaryStep_rules {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep 6 β g (2 * φ - 1) =
        β (-10) • g (φ - 6) + β (-8) • g (φ - 5) + β (-6) • g (φ - 4) + β (-4) • g (φ - 3) +
        β (-2) • g (φ - 2) + β 0 • g (φ - 1) + β 2 • g φ + β 4 • g (φ + 1) +
        β 6 • g (φ + 2) + β 8 • g (φ + 3) + β 10 • g (φ + 4) + β 12 • g (φ + 5) ∧
    binaryStep 6 β g (2 * φ) =
        β 12 • g (φ - 5) + β 10 • g (φ - 4) + β 8 • g (φ - 3) + β 6 • g (φ - 2) +
        β 4 • g (φ - 1) + β 2 • g φ + β 0 • g (φ + 1) + β (-2) • g (φ + 2) +
        β (-4) • g (φ + 3) + β (-6) • g (φ + 4) + β (-8) • g (φ + 5) + β (-10) • g (φ + 6) := by
  obtain ⟨h1, h2⟩ := binaryStep_rules_of_Icc (n := 6)
    (S := {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6}) (by decide) β g φ
  rw [h1, h2]; constructor <;>
    (simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceEq, or_self, not_false_eq_true]; norm_num [sub_eq_add_neg]; abel)

/-- Rational refinement mask of the 12-point dual binary approximating subdivision scheme. -/
def beta12 (k : ℤ) : ℚ :=
  if k = -10 then 1 / 167423193907200 else if k = -8 then 48828113 / 167423193907200
  else if k = -6 then 410601629 / 2232309252096 else if k = -4 then 52548530917 / 6200859033600
  else if k = -2 then 2471063221063 / 27903865651200
  else if k = 0 then 1680588922139 / 5580773130240
  else if k = 2 then 2134020225233 / 5580773130240 else if k = 4 then 69086299223 / 372051542016
  else if k = 6 then 1785493468247 / 55807731302400
  else if k = 8 then 261595441397 / 167423193907200
  else if k = 10 then 1975200979 / 167423193907200 else if k = 12 then 2187 / 2066953011200 else 0

/-- Defining equation for `beta12`. -/
theorem beta12_def : beta12 = fun k ↦
    if k = -10 then 1 / 167423193907200 else if k = -8 then 48828113 / 167423193907200
    else if k = -6 then 410601629 / 2232309252096 else if k = -4 then 52548530917 / 6200859033600
    else if k = -2 then 2471063221063 / 27903865651200
    else if k = 0 then 1680588922139 / 5580773130240
    else if k = 2 then 2134020225233 / 5580773130240 else if k = 4 then 69086299223 / 372051542016
    else if k = 6 then 1785493468247 / 55807731302400
    else if k = 8 then 261595441397 / 167423193907200
    else if k = 10 then 1975200979 / 167423193907200
    else if k = 12 then 2187 / 2066953011200 else 0 := by rfl

/-- Pointwise evaluation of `beta12`. -/
theorem beta12_apply (k : ℤ) : beta12 k =
    if k = -10 then 1 / 167423193907200 else if k = -8 then 48828113 / 167423193907200
    else if k = -6 then 410601629 / 2232309252096 else if k = -4 then 52548530917 / 6200859033600
    else if k = -2 then 2471063221063 / 27903865651200
    else if k = 0 then 1680588922139 / 5580773130240
    else if k = 2 then 2134020225233 / 5580773130240 else if k = 4 then 69086299223 / 372051542016
    else if k = 6 then 1785493468247 / 55807731302400
    else if k = 8 then 261595441397 / 167423193907200
    else if k = 10 then 1975200979 / 167423193907200
    else if k = 12 then 2187 / 2066953011200 else 0 := by rfl

/-- The 12-point binary mask `beta12` sums to `1`. -/
theorem beta12_sum_one : ∑ lam ∈ Finset.Icc (-5 : ℤ) 6, beta12 (2 * lam) = 1 := by
  rw [show Finset.Icc (-5 : ℤ) 6 = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceEq, or_self, not_false_eq_true, beta12_apply]; norm_num

/-- Every entry of the 12-point binary mask `beta12` is nonnegative. -/
theorem beta12_nonneg (k : ℤ) : 0 ≤ beta12 k := by
  rw [beta12_apply]; repeat first | refine ite_nonneg (by norm_num) ?_ | exact le_rfl

/-- Exact rational values of the seventeen `A`-coefficients of the 17-point relaxed quaternary
scheme. -/
theorem cor3_coeffA :
    evenQuaternaryCoeffA 3 beta12 (-8) = 170185003 / 143012887031060669399040000 ∧
    evenQuaternaryCoeffA 3 beta12 (-7) = 11618623511827 / 2275205020948692467712000 ∧
    evenQuaternaryCoeffA 3 beta12 (-6) = 2639470801758827761 / 87595393306524660006912000 ∧
    evenQuaternaryCoeffA 3 beta12 (-5) = 268509519026918532793 / 25027255230435617144832000 ∧
    evenQuaternaryCoeffA 3 beta12 (-4) = 16029066874929664797821 / 23358771548406576001843200 ∧
    evenQuaternaryCoeffA 3 beta12 (-3) =
      11208054761546257498631183 / 875953933065246600069120000 ∧
    evenQuaternaryCoeffA 3 beta12 (-2) = 32207048328244229783317 / 361964435150928347136000 ∧
    evenQuaternaryCoeffA 3 beta12 (-1) = 4187024370524574208415201 / 15926435146640847273984000 ∧
    evenQuaternaryCoeffA 3 beta12 0 = 678810440255672301860419 / 1930476987471617851392000 ∧
    evenQuaternaryCoeffA 3 beta12 1 = 689073490261723216665251 / 3185287029328169454796800 ∧
    evenQuaternaryCoeffA 3 beta12 2 = 338960562772283782004933 / 5688012552371731169280000 ∧
    evenQuaternaryCoeffA 3 beta12 3 = 1191634131193759734219757 / 175190786613049320013824000 ∧
    evenQuaternaryCoeffA 3 beta12 4 = 8792959297188237328469 / 31852870293281694547968000 ∧
    evenQuaternaryCoeffA 3 beta12 5 = 19346249685396093203 / 6488547652335160000512000 ∧
    evenQuaternaryCoeffA 3 beta12 6 = 1048707451741153 / 218988483266311650017280 ∧
    evenQuaternaryCoeffA 3 beta12 7 = 245027153519101 / 875953933065246600069120000 ∧
    evenQuaternaryCoeffA 3 beta12 8 = 2450263 / 1401526292904394560110592000 := by
  have hA := evenQuaternaryCoeffA_of_Icc (m := 3) (S := {-2, -1, 0, 1, 2, 3}) (by decide) beta12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hA]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Int.reduceEq, or_self, not_false_eq_true]; norm_num [beta12_apply])

/-- Exact rational values of the eighteen `B`-coefficients of the 17-point relaxed quaternary
scheme. -/
theorem cor3_coeffB :
    evenQuaternaryCoeffB 3 beta12 (-8) = 27 / 4272294750508747325440000 ∧
    evenQuaternaryCoeffB 3 beta12 (-7) = 358812277001921 / 28030525858087891202211840000 ∧
    evenQuaternaryCoeffB 3 beta12 (-6) = 2203625183357673913 / 3503815732260986400276480000 ∧
    evenQuaternaryCoeffB 3 beta12 (-5) = 103411470339072618307 / 140152629290439456011059200 ∧
    evenQuaternaryCoeffB 3 beta12 (-4) = 637615639085108558009 / 6229005746241753600491520 ∧
    evenQuaternaryCoeffB 3 beta12 (-3) =
      23767610644231508920682471 / 7007631464521972800552960000 ∧
    evenQuaternaryCoeffB 3 beta12 (-2) =
      132394698240692877731080079 / 3503815732260986400276480000 ∧
    evenQuaternaryCoeffB 3 beta12 (-1) = 7705315847678086375114273 / 45504100418973849354240000 ∧
    evenQuaternaryCoeffB 3 beta12 0 = 17075025982837018547243819 / 50964592469250711276748800 ∧
    evenQuaternaryCoeffB 3 beta12 1 = 1033280151597605241630239 / 3397639497950047418449920 ∧
    evenQuaternaryCoeffB 3 beta12 2 = 40126522029222497908818157 / 318528702932816945479680000 ∧
    evenQuaternaryCoeffB 3 beta12 3 = 79334867894972096989478381 / 3503815732260986400276480000 ∧
    evenQuaternaryCoeffB 3 beta12 4 = 11078992716719243713520413 / 7007631464521972800552960000 ∧
    evenQuaternaryCoeffB 3 beta12 5 = 3248016674151168146933 / 93435086193626304007372800 ∧
    evenQuaternaryCoeffB 3 beta12 6 = 4496423852919659533 / 28030525858087891202211840 ∧
    evenQuaternaryCoeffB 3 beta12 7 = 231433236694503691 / 3503815732260986400276480000 ∧
    evenQuaternaryCoeffB 3 beta12 8 = 8680597683899 / 28030525858087891202211840000 ∧
    evenQuaternaryCoeffB 3 beta12 9 = 1 / 28030525858087891202211840000 := by
  have hB := evenQuaternaryCoeffB_of_Icc (m := 3) (S := {-2, -1, 0, 1, 2, 3}) (by decide) beta12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hB]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Int.reduceEq, or_self, not_false_eq_true]; norm_num [beta12_apply])

/-- One step of the 17-point relaxed quaternary scheme equals two steps of the 12-point binary
scheme. -/
theorem cor3_quaternary_eq_binary_comp {M : Type*} [AddCommMonoid M] [Module ℚ M] (g : ℤ → M) :
    quaternaryEvenStep 3 beta12 g = binaryStep 6 beta12 (binaryStep 6 beta12 g) :=
  quaternaryEvenStep_eq_binaryStep_comp 3 beta12 g

/-- Both collapsed quaternary masks of the 17-point relaxed quaternary scheme sum to `1`. -/
theorem cor3_mask_sum_one :
    (∑ s ∈ Finset.Icc (-8 : ℤ) 8, evenQuaternaryCoeffA 3 beta12 s = 1) ∧
    (∑ s ∈ Finset.Icc (-8 : ℤ) 9, evenQuaternaryCoeffB 3 beta12 s = 1) := by
  simpa using evenQuaternary_mask_sum_one 3 beta12 (by simpa using beta12_sum_one)

private def e12Q : Fin 11 → ℚ :=
  ![1 / 20437401600, 88567 / 10218700800, 1723159 / 756940800, 56523143 / 851558400,
    526681537 / 1135411200, 176923631 / 189235200, 526681537 / 1135411200,
    56523143 / 851558400, 1723159 / 756940800, 88567 / 10218700800, 1 / 20437401600]

/-- Residual symbol coefficient vector of the 12-point binary subdivision scheme after factoring
out `((1 + T) / 2) ^ 13`. -/
noncomputable def e12 : Fin 11 → ℝ :=
  ![1 / 20437401600, 88567 / 10218700800, 1723159 / 756940800, 56523143 / 851558400,
    526681537 / 1135411200, 176923631 / 189235200, 526681537 / 1135411200,
    56523143 / 851558400, 1723159 / 756940800, 88567 / 10218700800, 1 / 20437401600]

/-- Defining equation for `e12`. -/
theorem e12_def : e12 =
    ![1 / 20437401600, 88567 / 10218700800, 1723159 / 756940800, 56523143 / 851558400,
      526681537 / 1135411200, 176923631 / 189235200, 526681537 / 1135411200,
      56523143 / 851558400, 1723159 / 756940800, 88567 / 10218700800, 1 / 20437401600] := by rfl

/-- Entrywise evaluation of `e12`. -/
@[simp]
theorem e12_apply (i : Fin 11) : e12 i =
    (![1 / 20437401600, 88567 / 10218700800, 1723159 / 756940800, 56523143 / 851558400,
      526681537 / 1135411200, 176923631 / 189235200, 526681537 / 1135411200,
      56523143 / 851558400, 1723159 / 756940800, 88567 / 10218700800,
      1 / 20437401600] : Fin 11 → ℝ) i := by rfl

/-- Every entry of `e12` is nonnegative. -/
theorem e12_nonneg (i : Fin 11) : 0 ≤ e12 i := by fin_cases i <;> norm_num [e12_apply]

/-- Exact Laurent polynomial factorization of the 12-point binary symbol. -/
theorem binaryLaurent_beta12_factor :
    binaryLaurent 6 (fun k ↦ (beta12 k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 13 *
        (LaurentPolynomial.T (-11) * laurentOfCoeff e12) := by
  simpa using binaryLaurent_factor_of_coeff_eq (n := 6) (p := 13) (t := 10) (by decide) (by decide)
    beta12 e12Q e12 (fun i ↦ by fin_cases i <;> simp [e12Q]) fun m ↦ by
      rw [sum_fin11]; fin_cases m <;> norm_num [beta12_apply, e12Q, Nat.choose]

/-- Exact Laurent polynomial factorization of the 17-point relaxed quaternary symbol. -/
theorem quaternaryLaurent_beta12_factor :
    quaternaryLaurent 6 (fun k ↦ (beta12 k : ℝ)) =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ 13 *
        (LaurentPolynomial.T (-34) * laurentOfCoeff (polyMulSq e12)) := by
  simpa using quaternary_factor_of_binary (d := 11) binaryLaurent_beta12_factor

end Scheme12Point

end Papers.arxiv_2305_07115
