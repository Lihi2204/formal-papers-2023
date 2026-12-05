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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Odd-`n` Subdivision Scheme Applications and Symbol Factorizations

Formalizes the four odd-`n` (`n = 2m + 1`) binary/quaternary approximating subdivision pairs:
2-point Chaikin (`m = 0`), 6-point positive (`m = 1`), 10-point signed (`m = 2`), and 10-point
positive (`m = 2`), with exact quaternary masks, one-step equivalence, Laurent factorizations,
and the Corollary 3.6 convex-combination counterexamples, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Section 3 of Rabia Hameed and Sidra Nosheen, arXiv:2305.07115 (v1):
- Corollary 3.4 (`(\ref{consta40})`, `(\ref{beta-chaikin})`, `(\ref{consta41})`): `beta2`, `e2`,
  `cor4_binaryStep_rules`, `cor4_coeffA`, `cor4_coeffB`, `cor4_quaternaryStep_rules`,
  `cor4_quaternary_eq_binary_comp`, `cor4_mask_sum_one`, `binaryLaurent_beta2_factor`,
  `binaryLaurent_beta2_factor_C`, `quaternaryLaurent_beta2_factor`.
- Corollary 3.5 (`(\ref{consta42})`, `(\ref{a46})`, `(\ref{beta-r-1})`, `(\ref{consta43})`,
  `(\ref{a47})`): `cor5_binaryStep_rules`, `cor5_sym_coeffA`, `cor5_sym_coeffB`, `beta6`, `e6`,
  `cor5_coeffA`, `cor5_coeffB`, `cor5_quaternary_eq_binary_comp`, `cor5_mask_sum_one`,
  `binaryLaurent_beta6_factor`, `quaternaryLaurent_beta6_factor`.
- Corollary 3.6 (`\label{cor-6}`, `(\ref{const76})`, `(\ref{const77})`, `(\ref{const80})`,
  `(\ref{a77})`): `cor6_binaryStep_rules`, `beta10Signed`, `e10Signed`, `cor6_binary_not_convex`,
  `cor6_quaternary_not_convex`, `cor6_coeffA`, `cor6_coeffB`, `cor6_quaternary_eq_binary_comp`,
  `cor6_mask_sum_one`, `binaryLaurent_beta10Signed_factor`,
  `quaternaryLaurent_beta10Signed_factor`.
- Corollary 3.7 (`\label{cor-7}`, `(\ref{const82})`, `(\ref{const83})`, `(\ref{t83})`):
  `beta10Pos`, `e10Pos`, `cor7_coeffA`, `cor7_coeffB`, `cor7_coeffA_pos`, `cor7_coeffB_pos`,
  `cor7_quaternary_eq_binary_comp`, `cor7_mask_sum_one`, `binaryLaurent_beta10Pos_factor`,
  `quaternaryLaurent_beta10Pos_factor`.

## Formalization Notes

- Section 3, Corollary 3.6 (`\label{cor-6}`, arXiv:2305.07115v1): describes both the 10-point
  binary rules `(\ref{const76})` (`(\ref{const77})`) and the 14-point/15-point quaternary rules
  `(\ref{const80})` (`(\ref{a77})`) as convex combinations. The weights sum to `1` (affine
  combinations), but several entries are strictly negative (`cor6_binary_not_convex`,
  `cor6_quaternary_not_convex`).
-/

public section

namespace Papers.arxiv_2305_07115

/-! ### Private Arithmetic and Laurent-Factorization Helpers -/

section PrivateHelpers

private lemma sum_Icc_neg1_1 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-1 : ℤ) 1, f x = f (-1) + f 0 + f 1 := by
  rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]; simp [add_assoc]
private lemma sum_Icc_neg2_2 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-2 : ℤ) 2, f x = f (-2) + f (-1) + f 0 + f 1 + f 2 := by
  rw [show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide]; simp [add_assoc]
private lemma sum_Icc_neg2_3 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-2 : ℤ) 3, f x = f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
  rw [show Finset.Icc (-2 : ℤ) 3 = {-2, -1, 0, 1, 2, 3} by decide]; simp [add_assoc]
private lemma sum_Icc_neg4_5 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-4 : ℤ) 5, f x =
      f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc (-4 : ℤ) 5 = {-4, -3, -2, -1, 0, 1, 2, 3, 4, 5} by decide]
  simp [add_assoc]

private lemma choose7_eq (j : ℕ) :
    Nat.choose 7 j = if j = 0 ∨ j = 7 then 1 else if j = 1 ∨ j = 6 then 7
      else if j = 2 ∨ j = 5 then 21 else if j = 3 ∨ j = 4 then 35 else 0 := by
  by_cases hj : j ≤ 7
  · interval_cases j <;> decide
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; split_ifs <;> omega
private lemma choose11_eq (j : ℕ) :
    Nat.choose 11 j = if j = 0 ∨ j = 11 then 1 else if j = 1 ∨ j = 10 then 11
      else if j = 2 ∨ j = 9 then 55 else if j = 3 ∨ j = 8 then 165
      else if j = 4 ∨ j = 7 then 330 else if j = 5 ∨ j = 6 then 462 else 0 := by
  by_cases hj : j ≤ 11
  · interval_cases j <;> decide
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; split_ifs <;> omega

private lemma finsupp_sum_apply_aux {ι R : Type*} [AddCommMonoid R] (S : Finset ι)
    (F : ι → ℤ →₀ R) (d : ℤ) : (∑ i ∈ S, F i) d = ∑ i ∈ S, F i d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, Finset.sum_insert ha, ih]

private lemma laurentCompSq_eq_mulLeft (f : LaurentPolynomial ℝ) :
    laurentCompSq f =
      AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ)) f := by
  have hC (r : ℝ) : AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ))
      (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply]
    change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (2 : ℤ))
        (AddMonoidAlgebra.single (0 : ℤ) r) = AddMonoidAlgebra.single (0 : ℤ) r
    rw [AddMonoidAlgebra.mapDomain_single]; simp
  have hT (k : ℤ) : AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ))
      (LaurentPolynomial.T k) = LaurentPolynomial.T (2 * k) := by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply]
    change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (2 : ℤ))
        (AddMonoidAlgebra.single k (1 : ℝ)) = AddMonoidAlgebra.single (2 * k) (1 : ℝ)
    rw [AddMonoidAlgebra.mapDomain_single]; rfl
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T k a => rw [map_mul, map_mul, laurentCompSq_C, laurentCompSq_T, hC, hT]

private lemma one_add_T_pow (p : ℕ) :
    (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℝ) ^ p =
      ∑ j ∈ Finset.range (p + 1),
        LaurentPolynomial.C ((p.choose j : ℕ) : ℝ) * LaurentPolynomial.T (j : ℤ) := by
  have hT (j : ℕ) : (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) ^ j =
      LaurentPolynomial.T (j : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; push_cast; rfl
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, hT, ← map_natCast LaurentPolynomial.C, mul_comm]

private def binCoeffQ (n : ℕ) (β : ℤ → ℚ) (r : ℕ) : ℚ :=
  if r % 2 = 0 then β ((r : ℤ) - 2 * (n : ℤ) + 2) else β (2 * (n : ℤ) + 1 - (r : ℤ))

private lemma coeff_binaryLaurent_rat (n : ℕ) (β : ℤ → ℚ) (d : ℤ) :
    (binaryLaurent n (fun k ↦ (β k : ℝ))).coeff d =
      if -(2 * (n : ℤ) - 1) ≤ d ∧ d ≤ 2 * (n : ℤ) then
        (binCoeffQ n β (d + (2 * (n : ℤ) - 1)).toNat : ℝ)
      else 0 := by
  rcases Int.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [coeff_binaryLaurent_two_mul]
    by_cases hk : -(n : ℤ) + 1 ≤ k ∧ k ≤ n
    · have hk' : -(2 * (n : ℤ) - 1) ≤ 2 * k ∧ 2 * k ≤ 2 * n := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), ite_eq_left_iff.mpr (fun h ↦ (h hk').elim)]
      set r := (2 * k + (2 * (n : ℤ) - 1)).toNat
      have hr : (r : ℤ) = 2 * k + (2 * (n : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
      unfold binCoeffQ; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; congr 2; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hk (by omega)).elim)]
  · rw [show 2 * k + 1 = 2 * (k + 1) - 1 by ring, coeff_binaryLaurent_two_mul_sub_one]
    by_cases hk : -(n : ℤ) + 1 ≤ k + 1 ∧ k + 1 ≤ n
    · have hk' : -(2 * (n : ℤ) - 1) ≤ 2 * (k + 1) - 1 ∧ 2 * (k + 1) - 1 ≤ 2 * n := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), ite_eq_left_iff.mpr (fun h ↦ (h hk').elim)]
      set r := (2 * (k + 1) - 1 + (2 * (n : ℤ) - 1)).toNat
      have hr : (r : ℤ) = 2 * (k + 1) - 1 + (2 * (n : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
      unfold binCoeffQ; rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]; congr 2; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hk (by omega)).elim)]

private lemma binaryLaurent_factor_of_rat (n p t : ℕ) (hdeg : p + t + 1 ≤ 4 * n)
    (β : ℤ → ℚ) (eQ : Fin (t + 1) → ℚ) (e : Fin (t + 1) → ℝ) (he : ∀ k, e k = (eQ k : ℝ))
    (hcheck : ∀ r : Fin (4 * n), binCoeffQ n β r.1 = (1 / 2 : ℚ) ^ p *
      ∑ k : Fin (t + 1), if k.1 ≤ r.1 then (p.choose (r.1 - k.1) : ℚ) * eQ k else 0) :
    binaryLaurent n (fun k ↦ (β k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ p *
        (LaurentPolynomial.T (-(2 * (n : ℤ) - 1)) * laurentOfCoeff e) := by
  have hrhs : (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ p *
      (LaurentPolynomial.T (-(2 * (n : ℤ) - 1)) * laurentOfCoeff e) =
      LaurentPolynomial.C ((1 / 2 : ℝ) ^ p) * (LaurentPolynomial.T (-(2 * (n : ℤ) - 1)) *
        ((1 + LaurentPolynomial.T 1) ^ p * laurentOfCoeff e)) := by
    rw [mul_pow, ← map_pow]; ring
  rw [hrhs]; apply LaurentPolynomial.ext; intro d
  rw [coeff_binaryLaurent_rat, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul,
    show d - -(2 * (n : ℤ) - 1) = d + (2 * (n : ℤ) - 1) by ring]
  have hprod (u : ℤ) :
      ((1 + LaurentPolynomial.T 1 : LaurentPolynomial ℝ) ^ p * laurentOfCoeff e).coeff u =
        ∑ k : Fin (t + 1), ∑ j ∈ Finset.range (p + 1),
          if (j : ℤ) + (k.1 : ℤ) = u then ((p.choose j : ℕ) : ℝ) * e k else 0 := by
    rw [one_add_T_pow, laurentOfCoeff_def, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
      finsupp_sum_apply_aux, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (LaurentPolynomial.C ((p.choose j : ℕ) : ℝ) * LaurentPolynomial.T (j : ℤ)) *
          (LaurentPolynomial.C (e k) * LaurentPolynomial.T (k.1 : ℤ)) =
        LaurentPolynomial.C (((p.choose j : ℕ) : ℝ) * e k) *
          LaurentPolynomial.T ((j : ℤ) + (k.1 : ℤ)) by
        rw [map_mul, LaurentPolynomial.T_add]; ring,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero]
  rw [hprod]
  by_cases hd : -(2 * (n : ℤ) - 1) ≤ d ∧ d ≤ 2 * (n : ℤ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)]
    set r := (d + (2 * (n : ℤ) - 1)).toNat
    have hr : (r : ℤ) = d + (2 * (n : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
    rw [hcheck ⟨r, by omega⟩]; push_cast; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 ≤ r
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), Rat.cast_mul, Rat.cast_natCast]
      have hcond (j : ℕ) : ((j : ℤ) + (k.1 : ℤ) = d + (2 * (n : ℤ) - 1)) ↔ (j = r - k.1) := by
        omega
      simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_range]
      by_cases hlt : r - k.1 < p + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), he k]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim),
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), Rat.cast_zero]
      exact (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hd h).elim)]; symm; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; exact ite_eq_right_iff.mpr (fun h ↦ by omega)

private lemma quaternaryLaurent_factor_of_binary {n p t : ℕ} {d : ℤ} {β : ℤ → ℝ}
    {e : Fin (t + 1) → ℝ}
    (h : binaryLaurent n β =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ p *
        (LaurentPolynomial.T (-d) * laurentOfCoeff e)) :
    quaternaryLaurent n β =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ p *
        (LaurentPolynomial.T (-3 * d - 1) * laurentOfCoeff (polyMulSq e)) := by
  rw [quaternaryLaurent_factor_transfer n p β (LaurentPolynomial.T (-d) * laurentOfCoeff e) h,
    map_mul, laurentCompSq_T, laurentCompSq_eq_mulLeft]
  congr 1
  rw [show LaurentPolynomial.T (-1) * (LaurentPolynomial.T (-d) * laurentOfCoeff e) *
      (LaurentPolynomial.T (2 * -d) *
        AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ)) (laurentOfCoeff e)) =
      (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-d) * LaurentPolynomial.T (2 * -d)) *
      (laurentOfCoeff e * AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ))
        (laurentOfCoeff e)) by ring,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
    show (-1 : ℤ) + -d + 2 * -d = -3 * d - 1 by ring, ← laurentOfCoeff_polyMulSq]

end PrivateHelpers

/-! ### 1. 2-Point Binary Chaikin and 2-Point/3-Point Relaxed Quaternary Pair (`m = 0`) -/

section ChaikinPair

/-- Explicit two-rule expansion of the 2-point (`m = 0`) dual binary subdivision scheme. -/
theorem cor4_binaryStep_rules {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep 1 β g (2 * φ - 1) = β 0 • g (φ - 1) + β 2 • g φ ∧
    binaryStep 1 β g (2 * φ) = β 2 • g φ + β 0 • g (φ + 1) := by
  have hIcc : Finset.Icc (-(1 : ℤ) + 1) 1 = {0, 1} := by decide
  refine ⟨by rw [binaryStep_two_mul_sub_one, Nat.cast_one, hIcc]; simp [add_sub_cancel_right],
    by rw [binaryStep_two_mul, Nat.cast_one, hIcc]; simp⟩

/-- Rational mask of the 2-point binary Chaikin subdivision scheme. -/
def beta2 (k : ℤ) : ℚ := if k = 0 then 1 / 4 else if k = 2 then 3 / 4 else 0
/-- Unapplied defining equation for `beta2`. -/
theorem beta2_def :
    beta2 = fun k : ℤ ↦ if k = 0 then (1 / 4 : ℚ) else if k = 2 then 3 / 4 else 0 := by rfl
/-- Pointwise evaluation formula for `beta2`. -/
@[simp] theorem beta2_apply (k : ℤ) :
    beta2 k = if k = 0 then (1 / 4 : ℚ) else if k = 2 then 3 / 4 else 0 := by rfl

/-- The 2-point Chaikin binary mask sums to `1`. -/
theorem beta2_sum_one : ∑ lam ∈ Finset.Icc (0 : ℤ) 1, beta2 (2 * lam) = 1 := by
  rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_singleton]; norm_num [beta2_apply]

/-- Every entry of the 2-point Chaikin binary mask is nonnegative. -/
theorem beta2_nonneg (k : ℤ) : 0 ≤ beta2 k := by rw [beta2_apply]; split_ifs <;> norm_num

/-- Exact rational coefficients `â₁, â₂, â₃` of the relaxed quaternary scheme for `beta2`. -/
theorem cor4_coeffA :
    oddQuaternaryCoeffA 0 beta2 (-1) = 3 / 16 ∧
    oddQuaternaryCoeffA 0 beta2 0 = 3 / 4 ∧
    oddQuaternaryCoeffA 0 beta2 1 = 1 / 16 := by
  simp only [oddQuaternaryCoeffA_eq_sum, Nat.cast_zero, neg_zero, mul_zero, zero_add,
    Finset.Icc_self, Finset.sum_singleton]; norm_num [beta2_apply]

/-- Exact rational coefficients `b̂₁, b̂₂` of the relaxed quaternary scheme for `beta2`. -/
theorem cor4_coeffB :
    oddQuaternaryCoeffB 0 beta2 0 = 5 / 8 ∧ oddQuaternaryCoeffB 0 beta2 1 = 3 / 8 := by
  simp only [oddQuaternaryCoeffB_eq_sum, Nat.cast_zero, neg_zero, mul_zero, zero_add,
    Finset.Icc_self, Finset.sum_singleton]; norm_num [beta2_apply]

/-- Explicit four-rule evaluation of the 2-point/3-point relaxed quaternary scheme for `beta2`. -/
theorem cor4_quaternaryStep_rules {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep 0 beta2 g (4 * φ - 2) =
      (3 / 16 : ℚ) • g (φ - 1) + (3 / 4 : ℚ) • g φ + (1 / 16 : ℚ) • g (φ + 1) ∧
    quaternaryOddStep 0 beta2 g (4 * φ - 1) =
      (1 / 16 : ℚ) • g (φ - 1) + (3 / 4 : ℚ) • g φ + (3 / 16 : ℚ) • g (φ + 1) ∧
    quaternaryOddStep 0 beta2 g (4 * φ) = (5 / 8 : ℚ) • g φ + (3 / 8 : ℚ) • g (φ + 1) ∧
    quaternaryOddStep 0 beta2 g (4 * φ + 1) = (3 / 8 : ℚ) • g φ + (5 / 8 : ℚ) • g (φ + 1) := by
  obtain ⟨ha1, ha2, ha3⟩ := cor4_coeffA; obtain ⟨hb1, hb2⟩ := cor4_coeffB
  have hA : Finset.Icc (-(3 * (0 : ℤ)) - 1) (3 * 0 + 1) = {-1, 0, 1} := by decide
  have hB : Finset.Icc (-(3 * (0 : ℤ))) (3 * 0 + 1) = {0, 1} := by decide
  refine ⟨by rw [quaternaryOddStep_four_mul_sub_two_linear, Nat.cast_zero, hA]
             simp [ha1, ha2, ha3, add_assoc, sub_eq_add_neg],
          by rw [quaternaryOddStep_four_mul_sub_one_linear, Nat.cast_zero, hA]
             simp [ha1, ha2, ha3, add_assoc, sub_eq_add_neg],
          by rw [quaternaryOddStep_four_mul_zero_linear, Nat.cast_zero, hB]; simp [hb1, hb2],
          by rw [quaternaryOddStep_four_mul_add_one_linear, Nat.cast_zero, hB]; simp [hb1, hb2]⟩

/-- One step of the Chaikin-induced relaxed quaternary scheme equals two binary steps. -/
theorem cor4_quaternary_eq_binary_comp {M : Type*} [AddCommMonoid M] [Module ℚ M] (g : ℤ → M) :
    quaternaryOddStep 0 beta2 g = binaryStep 1 beta2 (binaryStep 1 beta2 g) :=
  quaternaryOddStep_eq_binaryStep_comp 0 beta2 g

/-- Both collapsed quaternary masks of the Chaikin-induced scheme sum to `1`. -/
theorem cor4_mask_sum_one :
    (∑ s ∈ Finset.Icc (-1 : ℤ) 1, oddQuaternaryCoeffA 0 beta2 s = 1) ∧
    (∑ s ∈ Finset.Icc (0 : ℤ) 1, oddQuaternaryCoeffB 0 beta2 s = 1) := by
  simpa using oddQuaternary_mask_sum_one 0 beta2 (by simpa using beta2_sum_one)

/-- Residual coefficient vector of the 2-point binary Chaikin Laurent symbol (`p = 3`). -/
noncomputable def e2 : Fin 1 → ℝ := ![2]
/-- Unapplied defining equation for `e2`. -/
theorem e2_def : e2 = ![2] := by rfl
/-- Entrywise evaluation of `e2`. -/
@[simp] theorem e2_apply (k : Fin 1) : e2 k = (![2] : Fin 1 → ℝ) k := by rfl

/-- Every entry of `e2` is nonnegative. -/
theorem e2_nonneg (k : Fin 1) : 0 ≤ e2 k := by fin_cases k; simp [e2_apply]

/-- Exact Laurent factorization of the 2-point binary Chaikin symbol using `laurentOfCoeff e2`. -/
theorem binaryLaurent_beta2_factor :
    binaryLaurent 1 (fun k ↦ (beta2 k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 3 *
        (LaurentPolynomial.T (-1) * laurentOfCoeff e2) := by
  simpa using binaryLaurent_factor_of_rat 1 3 0 (by omega) beta2 ![2] e2
    (fun k ↦ by fin_cases k; simp [e2_apply])
    (fun r ↦ by fin_cases r <;> simp [binCoeffQ] <;> norm_num [beta2_apply])

/-- Exact Laurent factorization of the 2-point binary Chaikin symbol in constant-residual form. -/
theorem binaryLaurent_beta2_factor_C :
    binaryLaurent 1 (fun k ↦ (beta2 k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 3 *
        (LaurentPolynomial.T (-1) * LaurentPolynomial.C 2) := by
  rw [binaryLaurent_beta2_factor, laurentOfCoeff_def]; simp [e2_apply]

/-- Exact Laurent factorization of the Chaikin-induced relaxed quaternary symbol. -/
theorem quaternaryLaurent_beta2_factor :
    quaternaryLaurent 1 (fun k ↦ (beta2 k : ℝ)) =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ 3 *
        (LaurentPolynomial.T (-4) * laurentOfCoeff (polyMulSq e2)) := by
  simpa using quaternaryLaurent_factor_of_binary (d := 1) binaryLaurent_beta2_factor

end ChaikinPair

/-! ### 2. 6-Point Binary and 8-Point Relaxed Quaternary Pair (`m = 1`) -/

section SixPointPair

/-- Explicit two-rule expansion of the 6-point (`m = 1`) dual binary subdivision scheme. -/
theorem cor5_binaryStep_rules {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep 3 β g (2 * φ - 1) =
      β (-4) • g (φ - 3) + β (-2) • g (φ - 2) + β 0 • g (φ - 1) +
      β 2 • g φ + β 4 • g (φ + 1) + β 6 • g (φ + 2) ∧
    binaryStep 3 β g (2 * φ) =
      β 6 • g (φ - 2) + β 4 • g (φ - 1) + β 2 • g φ +
      β 0 • g (φ + 1) + β (-2) • g (φ + 2) + β (-4) • g (φ + 3) := by
  refine ⟨by rw [binaryStep_two_mul_sub_one, Nat.cast_ofNat, show -(3 : ℤ) + 1 = -2 by norm_num,
      sum_Icc_neg2_3]; simp only [add_sub_assoc]; norm_num [← sub_eq_add_neg],
    by rw [binaryStep_two_mul, Nat.cast_ofNat, show -(3 : ℤ) + 1 = -2 by norm_num,
      sum_Icc_neg2_3]; norm_num [← sub_eq_add_neg]⟩

/-- Symbolic quadratic formulas for the nine `4 * φ - 2` quaternary weights `ǎ₁, …, ǎ₉`. -/
theorem cor5_sym_coeffA {R : Type*} [CommSemiring R] (β : ℤ → R) :
    oddQuaternaryCoeffA 1 β (-4) = β 6 * β (-4) ∧
    oddQuaternaryCoeffA 1 β (-3) = β 6 * β (-2) + β 2 * β (-4) + β 4 * β 6 ∧
    oddQuaternaryCoeffA 1 β (-2) =
      β 6 * β 0 + β 2 * β (-2) + β (-2) * β (-4) + β 4 ^ 2 + β 0 * β 6 ∧
    oddQuaternaryCoeffA 1 β (-1) =
      β 6 * β 2 + β 2 * β 0 + β (-2) ^ 2 + β 4 * β 2 + β 0 * β 4 + β (-4) * β 6 ∧
    oddQuaternaryCoeffA 1 β 0 =
      β 6 * β 4 + β 2 ^ 2 + β (-2) * β 0 + β 4 * β 0 + β 0 * β 2 + β (-4) * β 4 ∧
    oddQuaternaryCoeffA 1 β 1 =
      β 6 ^ 2 + β 2 * β 4 + β (-2) * β 2 + β 4 * β (-2) + β 0 ^ 2 + β (-4) * β 2 ∧
    oddQuaternaryCoeffA 1 β 2 =
      β 2 * β 6 + β (-2) * β 4 + β 4 * β (-4) + β 0 * β (-2) + β (-4) * β 0 ∧
    oddQuaternaryCoeffA 1 β 3 = β (-2) * β 6 + β 0 * β (-4) + β (-4) * β (-2) ∧
    oddQuaternaryCoeffA 1 β 4 = β (-4) ^ 2 := by
  simp only [oddQuaternaryCoeffA_eq_sum, Nat.cast_one, sum_Icc_neg1_1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  all_goals ring

/-- Symbolic quadratic formulas for the eight `4 * φ` quaternary weights `b̌₁, …, b̌₈`. -/
theorem cor5_sym_coeffB {R : Type*} [CommSemiring R] (β : ℤ → R) :
    oddQuaternaryCoeffB 1 β (-3) = β 6 ^ 2 + β 4 * β (-4) ∧
    oddQuaternaryCoeffB 1 β (-2) = β 6 * β 4 + β 2 * β 6 + β 4 * β (-2) + β 0 * β (-4) ∧
    oddQuaternaryCoeffB 1 β (-1) =
      β 6 * β 2 + β 2 * β 4 + β (-2) * β 6 + β 4 * β 0 + β 0 * β (-2) + β (-4) ^ 2 ∧
    oddQuaternaryCoeffB 1 β 0 =
      β 6 * β 0 + β 2 ^ 2 + β (-2) * β 4 + β 4 * β 2 + β 0 ^ 2 + β (-4) * β (-2) ∧
    oddQuaternaryCoeffB 1 β 1 =
      β 6 * β (-2) + β 2 * β 0 + β (-2) * β 2 + β 4 ^ 2 + β 0 * β 2 + β (-4) * β 0 ∧
    oddQuaternaryCoeffB 1 β 2 =
      β 6 * β (-4) + β 2 * β (-2) + β (-2) * β 0 + β 4 * β 6 + β 0 * β 4 + β (-4) * β 2 ∧
    oddQuaternaryCoeffB 1 β 3 = β 2 * β (-4) + β (-2) ^ 2 + β 0 * β 6 + β (-4) * β 4 ∧
    oddQuaternaryCoeffB 1 β 4 = β (-2) * β (-4) + β (-4) * β 6 := by
  simp only [oddQuaternaryCoeffB_eq_sum, Nat.cast_one, sum_Icc_neg1_1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  all_goals ring

/-- Rational mask of the 6-point binary approximating subdivision scheme. -/
def beta6 (k : ℤ) : ℚ :=
  if k = -4 then 1 / 122880 else if k = -2 then 3119 / 122880
  else if k = 0 then 6719 / 20480 else if k = 2 then 31927 / 61440
  else if k = 4 then 15349 / 122880 else if k = 6 then 81 / 40960 else 0
/-- Pointwise evaluation formula for `beta6`. -/
@[simp] theorem beta6_apply (k : ℤ) :
    beta6 k =
      if k = -4 then (1 / 122880 : ℚ) else if k = -2 then 3119 / 122880
      else if k = 0 then 6719 / 20480 else if k = 2 then 31927 / 61440
      else if k = 4 then 15349 / 122880 else if k = 6 then 81 / 40960 else 0 := by rfl

/-- The 6-point binary mask sums to `1`. -/
theorem beta6_sum_one : ∑ lam ∈ Finset.Icc (-2 : ℤ) 3, beta6 (2 * lam) = 1 := by
  rw [sum_Icc_neg2_3]; norm_num [beta6_apply]

/-- Every entry of the 6-point binary mask is nonnegative. -/
theorem beta6_nonneg (k : ℤ) : 0 ≤ beta6 k := by rw [beta6_apply]; split_ifs <;> norm_num

/-- Exact rational coefficients `ǎ₁, …, ǎ₉` of the 8-point quaternary scheme for `beta6`. -/
theorem cor5_coeffA :
    oddQuaternaryCoeffA 1 beta6 (-4) = 27 / 1677721600 ∧
    oddQuaternaryCoeffA 1 beta6 (-3) = 2275789 / 7549747200 ∧
    oddQuaternaryCoeffA 1 beta6 (-2) = 9086963 / 301989888 ∧
    oddQuaternaryCoeffA 1 beta6 (-1) = 699721619 / 2516582400 ∧
    oddQuaternaryCoeffA 1 beta6 0 = 369990379 / 754974720 ∧
    oddQuaternaryCoeffA 1 beta6 1 = 1426235351 / 7549747200 ∧
    oddQuaternaryCoeffA 1 beta6 2 = 31530847 / 2516582400 ∧
    oddQuaternaryCoeffA 1 beta6 3 = 16027 / 301989888 ∧
    oddQuaternaryCoeffA 1 beta6 4 = 1 / 15099494400 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := cor5_sym_coeffA beta6
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; norm_num [beta6_apply]

/-- Exact rational coefficients `b̌₁, …, b̌₈` of the 8-point quaternary scheme for `beta6`. -/
theorem cor5_coeffB :
    oddQuaternaryCoeffB 1 beta6 (-3) = 37199 / 7549747200 ∧
    oddQuaternaryCoeffB 1 beta6 (-2) = 33580087 / 7549747200 ∧
    oddQuaternaryCoeffB 1 beta6 (-1) = 290148073 / 2516582400 ∧
    oddQuaternaryCoeffB 1 beta6 0 = 674031991 / 1509949440 ∧
    oddQuaternaryCoeffB 1 beta6 1 = 558397097 / 1509949440 ∧
    oddQuaternaryCoeffB 1 beta6 2 = 157912247 / 2516582400 ∧
    oddQuaternaryCoeffB 1 beta6 3 = 9801833 / 7549747200 ∧
    oddQuaternaryCoeffB 1 beta6 4 = 1681 / 7549747200 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cor5_sym_coeffB beta6
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; norm_num [beta6_apply]

/-- One step of the 8-point relaxed quaternary scheme equals two 6-point binary steps. -/
theorem cor5_quaternary_eq_binary_comp {M : Type*} [AddCommMonoid M] [Module ℚ M] (g : ℤ → M) :
    quaternaryOddStep 1 beta6 g = binaryStep 3 beta6 (binaryStep 3 beta6 g) :=
  quaternaryOddStep_eq_binaryStep_comp 1 beta6 g

/-- Both collapsed quaternary masks induced by `beta6` sum to `1`. -/
theorem cor5_mask_sum_one :
    (∑ s ∈ Finset.Icc (-4 : ℤ) 4, oddQuaternaryCoeffA 1 beta6 s = 1) ∧
    (∑ s ∈ Finset.Icc (-3 : ℤ) 4, oddQuaternaryCoeffB 1 beta6 s = 1) := by
  simpa using oddQuaternary_mask_sum_one 1 beta6 (by simpa using beta6_sum_one)

/-- Residual coefficient vector of the 6-point binary Laurent symbol (`p = 7`). -/
noncomputable def e6 : Fin 5 → ℝ := ![1 / 960, 59 / 240, 241 / 160, 59 / 240, 1 / 960]
/-- Unapplied defining equation for `e6`. -/
theorem e6_def : e6 = ![1 / 960, 59 / 240, 241 / 160, 59 / 240, 1 / 960] := by rfl
/-- Entrywise evaluation of `e6`. -/
@[simp] theorem e6_apply (k : Fin 5) :
    e6 k = (![1 / 960, 59 / 240, 241 / 160, 59 / 240, 1 / 960] : Fin 5 → ℝ) k := by rfl

/-- Every entry of `e6` is nonnegative. -/
theorem e6_nonneg (k : Fin 5) : 0 ≤ e6 k := by fin_cases k <;> norm_num [e6_apply]

/-- Exact Laurent factorization of the 6-point binary symbol (`p = 7`, shift `-5`). -/
theorem binaryLaurent_beta6_factor :
    binaryLaurent 3 (fun k ↦ (beta6 k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 7 *
        (LaurentPolynomial.T (-5) * laurentOfCoeff e6) := by
  simpa using binaryLaurent_factor_of_rat 3 7 4 (by omega) beta6
    ![1 / 960, 59 / 240, 241 / 160, 59 / 240, 1 / 960] e6
    (fun k ↦ by fin_cases k <;> norm_num [e6_apply])
    (fun r ↦ by
      fin_cases r <;> simp only [binCoeffQ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
        Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] <;>
      norm_num [choose7_eq, beta6_apply])

/-- Exact Laurent factorization of the 8-point quaternary symbol (`p = 7`, shift `-16`). -/
theorem quaternaryLaurent_beta6_factor :
    quaternaryLaurent 3 (fun k ↦ (beta6 k : ℝ)) =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ 7 *
        (LaurentPolynomial.T (-16) * laurentOfCoeff (polyMulSq e6)) := by
  simpa using quaternaryLaurent_factor_of_binary (d := 5) binaryLaurent_beta6_factor

end SixPointPair

/-! ### 3. 10-Point Signed Binary and 14-Point Relaxed Quaternary Pair (`m = 2`) -/

section TenPointSignedPair

/-- Explicit two-rule expansion of the 10-point (`m = 2`) dual binary subdivision scheme. -/
theorem cor6_binaryStep_rules {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep 5 β g (2 * φ - 1) =
      β (-8) • g (φ - 5) + β (-6) • g (φ - 4) + β (-4) • g (φ - 3) + β (-2) • g (φ - 2) +
      β 0 • g (φ - 1) + β 2 • g φ + β 4 • g (φ + 1) + β 6 • g (φ + 2) +
      β 8 • g (φ + 3) + β 10 • g (φ + 4) ∧
    binaryStep 5 β g (2 * φ) =
      β 10 • g (φ - 4) + β 8 • g (φ - 3) + β 6 • g (φ - 2) + β 4 • g (φ - 1) +
      β 2 • g φ + β 0 • g (φ + 1) + β (-2) • g (φ + 2) + β (-4) • g (φ + 3) +
      β (-6) • g (φ + 4) + β (-8) • g (φ + 5) := by
  refine ⟨by rw [binaryStep_two_mul_sub_one, Nat.cast_ofNat, show -(5 : ℤ) + 1 = -4 by norm_num,
      sum_Icc_neg4_5]; simp only [add_sub_assoc]; norm_num [← sub_eq_add_neg],
    by rw [binaryStep_two_mul, Nat.cast_ofNat, show -(5 : ℤ) + 1 = -4 by norm_num,
      sum_Icc_neg4_5]; norm_num [← sub_eq_add_neg]⟩

/-- Signed rational mask of the 10-point binary approximating subdivision scheme. -/
def beta10Signed (k : ℤ) : ℚ :=
  if k = -8 then 12155 / 33554432 else if k = -6 then -138567 / 33554432
  else if k = -4 then 188955 / 8388608 else if k = -2 then -692835 / 8388608
  else if k = 0 then 4849845 / 16777216 else if k = 2 then 14549535 / 16777216
  else if k = 4 then -969969 / 8388608 else if k = 6 then 230945 / 8388608
  else if k = 8 then -159885 / 33554432 else if k = 10 then 13585 / 33554432 else 0
/-- Pointwise evaluation formula for `beta10Signed`. -/
@[simp] theorem beta10Signed_apply (k : ℤ) :
    beta10Signed k =
      if k = -8 then (12155 / 33554432 : ℚ) else if k = -6 then -138567 / 33554432
      else if k = -4 then 188955 / 8388608 else if k = -2 then -692835 / 8388608
      else if k = 0 then 4849845 / 16777216 else if k = 2 then 14549535 / 16777216
      else if k = 4 then -969969 / 8388608 else if k = 6 then 230945 / 8388608
      else if k = 8 then -159885 / 33554432 else if k = 10 then 13585 / 33554432 else 0 := by rfl

/-- The signed 10-point binary mask weights sum to `1` (affine combination). -/
theorem beta10Signed_sum_one : ∑ lam ∈ Finset.Icc (-4 : ℤ) 5, beta10Signed (2 * lam) = 1 := by
  rw [sum_Icc_neg4_5]; norm_num [beta10Signed_apply]

/-- Counterexample showing `beta10Signed` is not convex (`beta10Signed (-6) < 0`). -/
theorem cor6_binary_not_convex : beta10Signed (-6) < 0 := by norm_num [beta10Signed_apply]

/-- Exact rational coefficients `ã₁, …, ã₁₅` of the quaternary scheme for `beta10Signed`. -/
theorem cor6_coeffA :
    oddQuaternaryCoeffA 2 beta10Signed (-7) = 165125675 / 1125899906842624 ∧
    oddQuaternaryCoeffA 2 beta10Signed (-6) = 896759435 / 140737488355328 ∧
    oddQuaternaryCoeffA 2 beta10Signed (-5) = 208816685055 / 1125899906842624 ∧
    oddQuaternaryCoeffA 2 beta10Signed (-4) = -350111003385 / 140737488355328 ∧
    oddQuaternaryCoeffA 2 beta10Signed (-3) = 15443267900775 / 1125899906842624 ∧
    oddQuaternaryCoeffA 2 beta10Signed (-2) = -845664470365 / 17592186044416 ∧
    oddQuaternaryCoeffA 2 beta10Signed (-1) = 165267038051115 / 1125899906842624 ∧
    oddQuaternaryCoeffA 2 beta10Signed 0 = 66176709385215 / 70368744177664 ∧
    oddQuaternaryCoeffA 2 beta10Signed 1 = -67374962898815 / 1125899906842624 ∧
    oddQuaternaryCoeffA 2 beta10Signed 2 = 1418419563275 / 140737488355328 ∧
    oddQuaternaryCoeffA 2 beta10Signed 3 = -772276338691 / 1125899906842624 ∧
    oddQuaternaryCoeffA 2 beta10Signed 4 = -17904682965 / 140737488355328 ∧
    oddQuaternaryCoeffA 2 beta10Signed 5 = 6861145005 / 1125899906842624 ∧
    oddQuaternaryCoeffA 2 beta10Signed 6 = 351267345 / 70368744177664 ∧
    oddQuaternaryCoeffA 2 beta10Signed 7 = 147744025 / 1125899906842624 := by
  simp only [oddQuaternaryCoeffA_eq_sum, Nat.cast_ofNat, sum_Icc_neg2_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [beta10Signed_apply]

/-- Exact rational coefficients `b̃₁, …, b̃₁₄` of the quaternary scheme for `beta10Signed`. -/
theorem cor6_coeffB :
    oddQuaternaryCoeffB 2 beta10Signed (-6) = -879424975 / 562949953421312 ∧
    oddQuaternaryCoeffB 2 beta10Signed (-5) = -7313797205 / 562949953421312 ∧
    oddQuaternaryCoeffB 2 beta10Signed (-4) = 198710020223 / 281474976710656 ∧
    oddQuaternaryCoeffB 2 beta10Signed (-3) = -1928438555615 / 281474976710656 ∧
    oddQuaternaryCoeffB 2 beta10Signed (-2) = 20280883755275 / 562949953421312 ∧
    oddQuaternaryCoeffB 2 beta10Signed (-1) = -78511743180975 / 562949953421312 ∧
    oddQuaternaryCoeffB 2 beta10Signed 0 = 105752643189765 / 140737488355328 ∧
    oddQuaternaryCoeffB 2 beta10Signed 1 = 63006444414771 / 140737488355328 ∧
    oddQuaternaryCoeffB 2 beta10Signed 2 = -64970510830665 / 562949953421312 ∧
    oddQuaternaryCoeffB 2 beta10Signed 3 = 17600920061725 / 562949953421312 ∧
    oddQuaternaryCoeffB 2 beta10Signed 4 = -1671012940025 / 281474976710656 ∧
    oddQuaternaryCoeffB 2 beta10Signed 5 = 163784577385 / 281474976710656 ∧
    oddQuaternaryCoeffB 2 beta10Signed 6 = -3080205843 / 562949953421312 ∧
    oddQuaternaryCoeffB 2 beta10Signed 7 = -759578105 / 562949953421312 := by
  simp only [oddQuaternaryCoeffB_eq_sum, Nat.cast_ofNat, sum_Icc_neg2_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [beta10Signed_apply]

/-- Counterexample showing the relaxed quaternary mask for `beta10Signed` is not convex. -/
theorem cor6_quaternary_not_convex : oddQuaternaryCoeffB 2 beta10Signed (-6) < 0 := by
  rw [cor6_coeffB.1]; norm_num

/-- Formal refutation of the convex-combination claim in Corollary 3.6:
neither the 10-point binary mask `beta10Signed` nor its induced 14/15-point quaternary mask has
all weights nonnegative. -/
theorem cor6_convex_combination_disproved :
    ¬ (∀ k : ℤ, 0 ≤ beta10Signed k) ∧
    ¬ (∀ s ∈ Finset.Icc (-7 : ℤ) 7, 0 ≤ oddQuaternaryCoeffA 2 beta10Signed s) ∧
    ¬ (∀ s ∈ Finset.Icc (-6 : ℤ) 7, 0 ≤ oddQuaternaryCoeffB 2 beta10Signed s) :=
  ⟨fun h ↦ absurd (h (-6)) (not_le.mpr cor6_binary_not_convex),
   fun h ↦ absurd (h (-4) (by decide)) (by rw [cor6_coeffA.2.2.2.1]; norm_num),
   fun h ↦ absurd (h (-6) (by decide)) (not_le.mpr cor6_quaternary_not_convex)⟩

/-- One step of the signed 14-point quaternary scheme equals two 10-point binary steps. -/
theorem cor6_quaternary_eq_binary_comp {M : Type*} [AddCommMonoid M] [Module ℚ M] (g : ℤ → M) :
    quaternaryOddStep 2 beta10Signed g =
      binaryStep 5 beta10Signed (binaryStep 5 beta10Signed g) :=
  quaternaryOddStep_eq_binaryStep_comp 2 beta10Signed g

/-- Both collapsed quaternary masks induced by `beta10Signed` sum to `1`. -/
theorem cor6_mask_sum_one :
    (∑ s ∈ Finset.Icc (-7 : ℤ) 7, oddQuaternaryCoeffA 2 beta10Signed s = 1) ∧
    (∑ s ∈ Finset.Icc (-6 : ℤ) 7, oddQuaternaryCoeffB 2 beta10Signed s = 1) := by
  simpa using oddQuaternary_mask_sum_one 2 beta10Signed (by simpa using beta10Signed_sum_one)

/-- Residual coefficient vector of the signed 10-point binary Laurent symbol (`p = 11`). -/
noncomputable def e10Signed : Fin 9 → ℝ :=
  ![12155 / 16384, -15015 / 2048, 128557 / 4096, -151921 / 2048, 825489 / 8192,
    -151921 / 2048, 128557 / 4096, -15015 / 2048, 12155 / 16384]
/-- Unapplied defining equation for `e10Signed`. -/
theorem e10Signed_def :
    e10Signed = ![12155 / 16384, -15015 / 2048, 128557 / 4096, -151921 / 2048, 825489 / 8192,
      -151921 / 2048, 128557 / 4096, -15015 / 2048, 12155 / 16384] := by rfl
/-- Entrywise evaluation of `e10Signed`. -/
@[simp] theorem e10Signed_apply (k : Fin 9) :
    e10Signed k = (![12155 / 16384, -15015 / 2048, 128557 / 4096, -151921 / 2048,
      825489 / 8192, -151921 / 2048, 128557 / 4096, -15015 / 2048,
      12155 / 16384] : Fin 9 → ℝ) k := by rfl

/-- Exact Laurent factorization of the signed 10-point binary symbol (`p = 11`, shift `-9`). -/
theorem binaryLaurent_beta10Signed_factor :
    binaryLaurent 5 (fun k ↦ (beta10Signed k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 11 *
        (LaurentPolynomial.T (-9) * laurentOfCoeff e10Signed) := by
  simpa using binaryLaurent_factor_of_rat 5 11 8 (by omega) beta10Signed
    ![12155 / 16384, -15015 / 2048, 128557 / 4096, -151921 / 2048, 825489 / 8192,
      -151921 / 2048, 128557 / 4096, -15015 / 2048, 12155 / 16384] e10Signed
    (fun k ↦ by fin_cases k <;> norm_num [e10Signed_apply])
    (fun r ↦ by
      fin_cases r <;> simp only [binCoeffQ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
        Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] <;>
      norm_num [choose11_eq, beta10Signed_apply])

/-- Exact Laurent factorization of the signed 14-point quaternary symbol (`p = 11`, `-28`). -/
theorem quaternaryLaurent_beta10Signed_factor :
    quaternaryLaurent 5 (fun k ↦ (beta10Signed k : ℝ)) =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ 11 *
        (LaurentPolynomial.T (-28) * laurentOfCoeff (polyMulSq e10Signed)) := by
  simpa using quaternaryLaurent_factor_of_binary (d := 9) binaryLaurent_beta10Signed_factor

end TenPointSignedPair

/-! ### 4. 10-Point Positive Binary and 14-Point Positive Relaxed Quaternary Pair (`m = 2`) -/

section TenPointPositivePair

/-- Positive rational mask of the 10-point binary approximating subdivision scheme. -/
def beta10Pos (k : ℤ) : ℚ :=
  if k = -8 then 1 / 95126814720 else if k = -6 then 390623 / 19025362944
  else if k = -4 then 13138903 / 3397386240 else if k = -2 then 1704546247 / 23781703680
  else if k = 0 then 14871214991 / 47563407360 else if k = 2 then 19761725357 / 47563407360
  else if k = 4 then 833871641 / 4756340736 else if k = 6 then 488824339 / 23781703680
  else if k = 8 then 40156777 / 95126814720 else if k = 10 then 243 / 1174405120 else 0
/-- Pointwise evaluation formula for `beta10Pos`. -/
@[simp] theorem beta10Pos_apply (k : ℤ) :
    beta10Pos k =
      if k = -8 then (1 / 95126814720 : ℚ) else if k = -6 then 390623 / 19025362944
      else if k = -4 then 13138903 / 3397386240 else if k = -2 then 1704546247 / 23781703680
      else if k = 0 then 14871214991 / 47563407360 else if k = 2 then 19761725357 / 47563407360
      else if k = 4 then 833871641 / 4756340736 else if k = 6 then 488824339 / 23781703680
      else if k = 8 then 40156777 / 95126814720 else if k = 10 then 243 / 1174405120 else 0 := by
  rfl

/-- The positive 10-point binary mask weights sum to `1`. -/
theorem beta10Pos_sum_one : ∑ lam ∈ Finset.Icc (-4 : ℤ) 5, beta10Pos (2 * lam) = 1 := by
  rw [sum_Icc_neg4_5]; norm_num [beta10Pos_apply]

/-- Every entry of the positive 10-point binary mask is nonnegative. -/
theorem beta10Pos_nonneg (k : ℤ) : 0 ≤ beta10Pos k := by
  rw [beta10Pos_apply]; split_ifs <;> norm_num

/-- Exact rational coefficients `c₁, …, c₁₅` of the relaxed quaternary scheme for `beta10Pos`. -/
theorem cor7_coeffA :
    oddQuaternaryCoeffA 2 beta10Pos (-7) = 3 / 1379227385882214400 ∧
    oddQuaternaryCoeffA 2 beta10Pos (-6) = 103850537699 / 1131138859846651084800 ∧
    oddQuaternaryCoeffA 2 beta10Pos (-5) = 384468662194361 / 603274058584880578560 ∧
    oddQuaternaryCoeffA 2 beta10Pos (-4) = 193184601091081183 / 1131138859846651084800 ∧
    oddQuaternaryCoeffA 2 beta10Pos (-3) = 62359154801651076991 / 9049110878773208678400 ∧
    oddQuaternaryCoeffA 2 beta10Pos (-2) = 10438071559376400791 / 141392357480831385600 ∧
    oddQuaternaryCoeffA 2 beta10Pos (-1) = 116970620124289395991 / 430910041846343270400 ∧
    oddQuaternaryCoeffA 2 beta10Pos 0 = 137915687699480465 / 359091701538619392 ∧
    oddQuaternaryCoeffA 2 beta10Pos 1 = 648462053977087642339 / 3016370292924402892800 ∧
    oddQuaternaryCoeffA 2 beta10Pos 2 = 17125519634472990817 / 377046286615550361600 ∧
    oddQuaternaryCoeffA 2 beta10Pos 3 = 28434156344565775493 / 9049110878773208678400 ∧
    oddQuaternaryCoeffA 2 beta10Pos 4 = 19659422070653153 / 377046286615550361600 ∧
    oddQuaternaryCoeffA 2 beta10Pos 5 = 186238665573617 / 1809822175754641735680 ∧
    oddQuaternaryCoeffA 2 beta10Pos 6 = 346544687 / 80795632846189363200 ∧
    oddQuaternaryCoeffA 2 beta10Pos 7 = 1 / 9049110878773208678400 := by
  simp only [oddQuaternaryCoeffA_eq_sum, Nat.cast_ofNat, sum_Icc_neg2_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [beta10Pos_apply]

/-- Exact rational coefficients `d₁, …, d₁₄` of the relaxed quaternary scheme for `beta10Pos`. -/
theorem cor7_coeffB :
    oddQuaternaryCoeffB 2 beta10Pos (-6) = 213788633 / 4524555439386604339200 ∧
    oddQuaternaryCoeffB 2 beta10Pos (-5) = 8408857474501 / 646365062769514905600 ∧
    oddQuaternaryCoeffB 2 beta10Pos (-4) = 646332081504007 / 46168933054965350400 ∧
    oddQuaternaryCoeffB 2 beta10Pos (-3) = 989843345911370179 / 754092573231100723200 ∧
    oddQuaternaryCoeffB 2 beta10Pos (-2) = 23601083531203039271 / 904911087877320867840 ∧
    oddQuaternaryCoeffB 2 beta10Pos (-1) = 241716880028225596243 / 1508185146462201446400 ∧
    oddQuaternaryCoeffB 2 beta10Pos 0 = 136704671280724852463 / 377046286615550361600 ∧
    oddQuaternaryCoeffB 2 beta10Pos 1 = 40597867969395053203 / 125682095538516787200 ∧
    oddQuaternaryCoeffB 2 beta10Pos 2 = 24196254751816504787 / 215455020923171635200 ∧
    oddQuaternaryCoeffB 2 beta10Pos 3 = 1800718087517760407 / 129273012553902981120 ∧
    oddQuaternaryCoeffB 2 beta10Pos 4 = 1128217272575781919 / 2262277719693302169600 ∧
    oddQuaternaryCoeffB 2 beta10Pos 5 = 7348484779529681 / 2262277719693302169600 ∧
    oddQuaternaryCoeffB 2 beta10Pos 6 = 1843780220327 / 1508185146462201446400 ∧
    oddQuaternaryCoeffB 2 beta10Pos 7 = 986399 / 4524555439386604339200 := by
  simp only [oddQuaternaryCoeffB_eq_sum, Nat.cast_ofNat, sum_Icc_neg2_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [beta10Pos_apply]

/-- All 15 supported weights `c₁, …, c₁₅` of the positive quaternary scheme are positive. -/
theorem cor7_coeffA_pos :
    ∀ s ∈ Finset.Icc (-7 : ℤ) 7, 0 < oddQuaternaryCoeffA 2 beta10Pos s := by
  intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
  have h := cor7_coeffA; interval_cases s <;> norm_num [h]

/-- All 14 supported weights `d₁, …, d₁₄` of the positive quaternary scheme are positive. -/
theorem cor7_coeffB_pos :
    ∀ s ∈ Finset.Icc (-6 : ℤ) 7, 0 < oddQuaternaryCoeffB 2 beta10Pos s := by
  intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
  have h := cor7_coeffB; interval_cases s <;> norm_num [h]

/-- One step of the positive 14-point quaternary scheme equals two 10-point binary steps. -/
theorem cor7_quaternary_eq_binary_comp {M : Type*} [AddCommMonoid M] [Module ℚ M] (g : ℤ → M) :
    quaternaryOddStep 2 beta10Pos g = binaryStep 5 beta10Pos (binaryStep 5 beta10Pos g) :=
  quaternaryOddStep_eq_binaryStep_comp 2 beta10Pos g

/-- Both collapsed quaternary masks induced by `beta10Pos` sum to `1`. -/
theorem cor7_mask_sum_one :
    (∑ s ∈ Finset.Icc (-7 : ℤ) 7, oddQuaternaryCoeffA 2 beta10Pos s = 1) ∧
    (∑ s ∈ Finset.Icc (-6 : ℤ) 7, oddQuaternaryCoeffB 2 beta10Pos s = 1) := by
  simpa using oddQuaternary_mask_sum_one 2 beta10Pos (by simpa using beta10Pos_sum_one)

/-- Residual coefficient vector of the positive 10-point binary Laurent symbol (`p = 11`). -/
noncomputable def e10Pos : Fin 9 → ℝ :=
  ![1 / 46448640, 2459 / 5806080, 434167 / 11612160, 2496413 / 5806080, 4944199 / 4644864,
    2496413 / 5806080, 434167 / 11612160, 2459 / 5806080, 1 / 46448640]
/-- Unapplied defining equation for `e10Pos`. -/
theorem e10Pos_def :
    e10Pos = ![1 / 46448640, 2459 / 5806080, 434167 / 11612160, 2496413 / 5806080,
      4944199 / 4644864, 2496413 / 5806080, 434167 / 11612160, 2459 / 5806080, 1 / 46448640] := by
  rfl
/-- Entrywise evaluation of `e10Pos`. -/
@[simp] theorem e10Pos_apply (k : Fin 9) :
    e10Pos k = (![1 / 46448640, 2459 / 5806080, 434167 / 11612160, 2496413 / 5806080,
      4944199 / 4644864, 2496413 / 5806080, 434167 / 11612160, 2459 / 5806080,
      1 / 46448640] : Fin 9 → ℝ) k := by rfl

/-- Every entry of `e10Pos` is nonnegative. -/
theorem e10Pos_nonneg (k : Fin 9) : 0 ≤ e10Pos k := by fin_cases k <;> norm_num [e10Pos_apply]

/-- Exact Laurent factorization of the positive 10-point binary symbol (`p = 11`, shift `-9`). -/
theorem binaryLaurent_beta10Pos_factor :
    binaryLaurent 5 (fun k ↦ (beta10Pos k : ℝ)) =
      (LaurentPolynomial.C (1 / 2 : ℝ) * (1 + LaurentPolynomial.T 1)) ^ 11 *
        (LaurentPolynomial.T (-9) * laurentOfCoeff e10Pos) := by
  simpa using binaryLaurent_factor_of_rat 5 11 8 (by omega) beta10Pos
    ![1 / 46448640, 2459 / 5806080, 434167 / 11612160, 2496413 / 5806080, 4944199 / 4644864,
      2496413 / 5806080, 434167 / 11612160, 2459 / 5806080, 1 / 46448640] e10Pos
    (fun k ↦ by fin_cases k <;> norm_num [e10Pos_apply])
    (fun r ↦ by
      fin_cases r <;> simp only [binCoeffQ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
        Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] <;>
      norm_num [choose11_eq, beta10Pos_apply])

/-- Exact Laurent factorization of the positive 14-point quaternary symbol
(`p = 11`, shift `-28`). -/
theorem quaternaryLaurent_beta10Pos_factor :
    quaternaryLaurent 5 (fun k ↦ (beta10Pos k : ℝ)) =
      (LaurentPolynomial.C (1 / 4 : ℝ) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ 11 *
        (LaurentPolynomial.T (-28) * laurentOfCoeff (polyMulSq e10Pos)) := by
  simpa using quaternaryLaurent_factor_of_binary (d := 9) binaryLaurent_beta10Pos_factor

end TenPointPositivePair

end Papers.arxiv_2305_07115
