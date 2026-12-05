module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaïmi, "On Salem numbers which are
   exceptional units", arXiv:2309.07723, https://arxiv.org/abs/2309.07723. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.SalemTrace
public import Papers.arxiv_2309_07723.SmallOrderCriteria
public import Papers.arxiv_2309_07723.TraceConstruction

import PaperLib.Algebra.Polynomial.JoukowskyLift

/-!
# Explicit Small-Degree Salem Polynomial Families

This module formalizes the four explicit families and extremal small-degree uniqueness results for
Salem numbers `α` whose small powers `α ^ n - 1` are algebraic units, from Toufik Zaïmi's preprint
*On Salem numbers which are exceptional units* (`arXiv:2309.07723v1`,
`main.tex`, lines 411–460).

## Main declarations

* **Example (1) — Degree-`6` family `F_a` with `α ^ 2 - 1` a unit**:
  `Polynomial.examplePolyF`, `Polynomial.exampleTraceF`,
  `Polynomial.examplePolyF_eq_reciprocalLift`,
  `Real.IsSalem.three_le_half_deg_of_pow_two_sub_one_unit`,
  `Real.IsSalem.exists_examplePolyF_of_deg_six_pow_two_sub_one_unit`,
  `Real.existsUnique_isSalem_examplePolyF`, `Real.isSalem_examplePolyF_pow_two_sub_one_unit`, and
  `Real.infinite_salem_deg_six_pow_two_sub_one_unit`.
* **Example (2) — Unique degree-`6` Salem number with `α ^ 4 - 1` a unit**:
  `Real.minpoly_eq_examplePolyF_zero_of_deg_six_pow_four_sub_one_unit` and
  `Real.existsUnique_salem_deg_six_pow_four_sub_one_unit`.
* **Example (3) — Unique quartic Salem number and degree-`6` family `G_a` with `α ^ 3 - 1` a
  unit**:
  `Real.minpoly_eq_of_deg_four_pow_three_sub_one_unit`,
  `Real.existsUnique_salem_deg_four_pow_three_sub_one_unit`,
  `Polynomial.examplePolyG`, `Polynomial.exampleTraceG`,
  `Polynomial.examplePolyG_eq_reciprocalLift`, `Real.existsUnique_isSalem_examplePolyG`,
  `Real.isSalem_examplePolyG_pow_three_sub_one_unit`, and
  `Real.infinite_salem_deg_six_pow_three_sub_one_unit`.
* **Example (4) — Degree-`10` family `H_a` with `α ^ k - 1` a unit for all `1 ≤ k ≤ 4`**:
  `Polynomial.examplePolyH`, `Polynomial.exampleTraceH`,
  `Polynomial.examplePolyH_eq_reciprocalLift`, `Real.exists_threshold_examplePolyH`, and
  `Real.infinite_salem_deg_ten_forall_le_four_unit`.

## Source correspondence

* `main.tex`:
  * Lines 411–420 (Example (1)): `Polynomial.examplePolyF`, `Polynomial.exampleTraceF`,
    `Polynomial.examplePolyF_eq_reciprocalLift`,
    `Real.IsSalem.three_le_half_deg_of_pow_two_sub_one_unit`,
    `Real.IsSalem.exists_examplePolyF_of_deg_six_pow_two_sub_one_unit`,
    `Real.existsUnique_isSalem_examplePolyF`, `Real.isSalem_examplePolyF_pow_two_sub_one_unit`,
    `Real.infinite_salem_deg_six_pow_two_sub_one_unit`.
  * Lines 422–428 (Example (2)):
    `Real.minpoly_eq_examplePolyF_zero_of_deg_six_pow_four_sub_one_unit`,
    `Real.existsUnique_salem_deg_six_pow_four_sub_one_unit`.
  * Lines 430–445 (Example (3)):
    `Real.minpoly_eq_of_deg_four_pow_three_sub_one_unit`,
    `Real.existsUnique_salem_deg_four_pow_three_sub_one_unit`,
    `Polynomial.examplePolyG`, `Polynomial.exampleTraceG`,
    `Polynomial.examplePolyG_eq_reciprocalLift`, `Real.existsUnique_isSalem_examplePolyG`,
    `Real.isSalem_examplePolyG_pow_three_sub_one_unit`,
    `Real.infinite_salem_deg_six_pow_three_sub_one_unit`.
  * Lines 447–459 (Example (4)): `Polynomial.examplePolyH`, `Polynomial.exampleTraceH`,
    `Polynomial.examplePolyH_eq_reciprocalLift`, `Real.exists_threshold_examplePolyH`,
    `Real.infinite_salem_deg_ten_forall_le_four_unit`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07723

open _root_.Polynomial _root_.Real

namespace Polynomial

section ExplicitFamilies

/-- The one-parameter family of reciprocal sextics
`F_a(X) = (X^6 + 1) - a(X^5 + X) - (X^4 + X^2) - (1 - 2a)X^3`. -/
noncomputable def examplePolyF (a : ℤ) : ℤ[X] :=
  (X ^ 6 + 1) - C a * (X ^ 5 + X) - (X ^ 4 + X ^ 2) - C (1 - 2 * a) * X ^ 3

/-- Definitional expansion of `Polynomial.examplePolyF`. -/
theorem examplePolyF_def (a : ℤ) :
    examplePolyF a =
      (X ^ 6 + 1) - C a * (X ^ 5 + X) - (X ^ 4 + X ^ 2) - C (1 - 2 * a) * X ^ 3 := rfl

/-- The cubic trace polynomial `f_a(X) = (X^2 - 4)(X - a) - 1` associated to `examplePolyF a`. -/
noncomputable def exampleTraceF (a : ℤ) : ℤ[X] :=
  (X ^ 2 - 4) * (X - C a) - 1

/-- Definitional expansion of `Polynomial.exampleTraceF`. -/
theorem exampleTraceF_def (a : ℤ) :
    exampleTraceF a = (X ^ 2 - 4) * (X - C a) - 1 := rfl

/-- At `a = 0`, `examplePolyF 0` simplifies to `X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1`. -/
theorem examplePolyF_zero :
    examplePolyF 0 = X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1 := by
  rw [examplePolyF_def, show (1 - 2 * (0 : ℤ)) = 1 by decide]
  simp only [C_0, zero_mul, sub_zero, C_1]; ring

/-- Expanded form of `exampleTraceF a`. -/
theorem exampleTraceF_eq (a : ℤ) :
    exampleTraceF a = X ^ 3 - C a * X ^ 2 - C 4 * X + C (4 * a - 1) := by
  rw [exampleTraceF_def, C_sub, C_mul, C_1, C_ofNat]; ring

/-- `exampleTraceF a` is monic. -/
theorem monic_exampleTraceF (a : ℤ) : (exampleTraceF a).Monic := by
  rw [exampleTraceF_def]
  have h1 : (X ^ 2 - 4 : ℤ[X]).Monic := by
    rw [← C_ofNat]; exact monic_X_pow_sub_C (4 : ℤ) (by decide)
  have hP : ((X ^ 2 - 4) * (X - C a) : ℤ[X]).Monic := h1.mul (monic_X_sub_C a)
  have hdeg : (1 : ℤ[X]).degree < ((X ^ 2 - 4) * (X - C a)).degree := by
    rw [degree_one, degree_eq_natDegree hP.ne_zero, h1.natDegree_mul (monic_X_sub_C a),
      natDegree_X_sub_C]
    exact Nat.cast_pos.mpr (Nat.zero_lt_succ (X ^ 2 - 4 : ℤ[X]).natDegree)
  exact hP.sub_of_left hdeg

/-- `exampleTraceF a` has degree `3`. -/
theorem natDegree_exampleTraceF (a : ℤ) : (exampleTraceF a).natDegree = 3 := by
  rw [exampleTraceF_def]
  have h1 : (X ^ 2 - 4 : ℤ[X]).Monic := by
    rw [← C_ofNat]; exact monic_X_pow_sub_C (4 : ℤ) (by decide)
  have h1_deg : (X ^ 2 - 4 : ℤ[X]).natDegree = 2 := by
    rw [← C_ofNat, natDegree_X_pow_sub_C]
  have hP_deg : ((X ^ 2 - 4) * (X - C a) : ℤ[X]).natDegree = 3 := by
    rw [h1.natDegree_mul (monic_X_sub_C a), h1_deg, natDegree_X_sub_C]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hP_deg]; omega), hP_deg]

/-- Joukowsky lift identity `examplePolyF a = reciprocalLift 3 (exampleTraceF a)`. -/
theorem examplePolyF_eq_reciprocalLift (a : ℤ) :
    examplePolyF a = reciprocalLift 3 (exampleTraceF a) := by
  rw [reciprocalLift_three, exampleTraceF_eq]
  have hc3 : (X ^ 3 - C a * X ^ 2 - C 4 * X + C (4 * a - 1) : ℤ[X]).coeff 3 = 1 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc2 : (X ^ 3 - C a * X ^ 2 - C 4 * X + C (4 * a - 1) : ℤ[X]).coeff 2 = -a := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc1 : (X ^ 3 - C a * X ^ 2 - C 4 * X + C (4 * a - 1) : ℤ[X]).coeff 1 = -4 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc0 : (X ^ 3 - C a * X ^ 2 - C 4 * X + C (4 * a - 1) : ℤ[X]).coeff 0 = 4 * a - 1 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hc3, hc2, hc1, hc0, examplePolyF_def]
  simp only [C_1, C_neg, C_add, C_sub, C_mul, C_ofNat]; ring

/-- `examplePolyF a` has degree `6`. -/
theorem natDegree_examplePolyF (a : ℤ) : (examplePolyF a).natDegree = 6 := by
  rw [examplePolyF_eq_reciprocalLift, natDegree_reciprocalLift (natDegree_exampleTraceF a)]

/-- The coefficient of `X ^ 5` in `examplePolyF a` is `-a`. -/
theorem coeff_five_examplePolyF (a : ℤ) : (examplePolyF a).coeff 5 = -a := by
  rw [examplePolyF_def]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num

/-- The one-parameter family of reciprocal sextics
`G_a(X) = (X^6 + 1) - a(X^5 + X) + a(X^4 + X^2) - 3X^3`. -/
noncomputable def examplePolyG (a : ℤ) : ℤ[X] :=
  (X ^ 6 + 1) - C a * (X ^ 5 + X) + C a * (X ^ 4 + X ^ 2) - 3 * X ^ 3

/-- Definitional expansion of `Polynomial.examplePolyG`. -/
theorem examplePolyG_def (a : ℤ) :
    examplePolyG a =
      (X ^ 6 + 1) - C a * (X ^ 5 + X) + C a * (X ^ 4 + X ^ 2) - 3 * X ^ 3 := rfl

/-- The cubic trace polynomial `g_a(X) = (X - 2)(X + 1)(X - (a - 1)) - 1` associated to
`examplePolyG a`. -/
noncomputable def exampleTraceG (a : ℤ) : ℤ[X] :=
  (X - 2) * (X + 1) * (X - C (a - 1)) - 1

/-- Definitional expansion of `Polynomial.exampleTraceG`. -/
theorem exampleTraceG_def (a : ℤ) :
    exampleTraceG a = (X - 2) * (X + 1) * (X - C (a - 1)) - 1 := rfl

/-- Expanded form of `exampleTraceG a`. -/
theorem exampleTraceG_eq (a : ℤ) :
    exampleTraceG a = X ^ 3 - C a * X ^ 2 + C (a - 3) * X + C (2 * a - 3) := by
  rw [exampleTraceG_def]; simp only [C_sub, C_1, C_mul, C_ofNat]; ring

/-- `exampleTraceG a` is monic. -/
theorem monic_exampleTraceG (a : ℤ) : (exampleTraceG a).Monic := by
  rw [exampleTraceG_def]
  have h2 : (X - 2 : ℤ[X]).Monic := by rw [← C_ofNat]; exact monic_X_sub_C (2 : ℤ)
  have h1 : (X + 1 : ℤ[X]).Monic := by rw [← C_1]; exact monic_X_add_C (1 : ℤ)
  have hP : ((X - 2) * (X + 1) * (X - C (a - 1)) : ℤ[X]).Monic :=
    (h2.mul h1).mul (monic_X_sub_C (a - 1))
  have hdeg : (1 : ℤ[X]).degree < ((X - 2) * (X + 1) * (X - C (a - 1))).degree := by
    rw [degree_one, degree_eq_natDegree hP.ne_zero, (h2.mul h1).natDegree_mul (monic_X_sub_C _),
      natDegree_X_sub_C]
    exact Nat.cast_pos.mpr (Nat.zero_lt_succ ((X - 2) * (X + 1) : ℤ[X]).natDegree)
  exact hP.sub_of_left hdeg

/-- `exampleTraceG a` has degree `3`. -/
theorem natDegree_exampleTraceG (a : ℤ) : (exampleTraceG a).natDegree = 3 := by
  rw [exampleTraceG_def]
  have h2 : (X - 2 : ℤ[X]).Monic := by rw [← C_ofNat]; exact monic_X_sub_C (2 : ℤ)
  have h1 : (X + 1 : ℤ[X]).Monic := by rw [← C_1]; exact monic_X_add_C (1 : ℤ)
  have h2_deg : (X - 2 : ℤ[X]).natDegree = 1 := by rw [← C_ofNat, natDegree_X_sub_C]
  have h1_deg : (X + 1 : ℤ[X]).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
  have hP_deg : ((X - 2) * (X + 1) * (X - C (a - 1)) : ℤ[X]).natDegree = 3 := by
    rw [(h2.mul h1).natDegree_mul (monic_X_sub_C _), h2.natDegree_mul h1, h2_deg, h1_deg,
      natDegree_X_sub_C]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hP_deg]; omega), hP_deg]

/-- Joukowsky lift identity `examplePolyG a = reciprocalLift 3 (exampleTraceG a)`. -/
theorem examplePolyG_eq_reciprocalLift (a : ℤ) :
    examplePolyG a = reciprocalLift 3 (exampleTraceG a) := by
  rw [reciprocalLift_three, exampleTraceG_eq]
  have hc3 : (X ^ 3 - C a * X ^ 2 + C (a - 3) * X + C (2 * a - 3) : ℤ[X]).coeff 3 = 1 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc2 : (X ^ 3 - C a * X ^ 2 + C (a - 3) * X + C (2 * a - 3) : ℤ[X]).coeff 2 = -a := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc1 : (X ^ 3 - C a * X ^ 2 + C (a - 3) * X + C (2 * a - 3) : ℤ[X]).coeff 1 = a - 3 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc0 : (X ^ 3 - C a * X ^ 2 + C (a - 3) * X + C (2 * a - 3) : ℤ[X]).coeff 0 =
      2 * a - 3 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hc3, hc2, hc1, hc0, examplePolyG_def]
  simp only [C_1, C_neg, C_add, C_sub, C_mul, C_ofNat]; ring

/-- `examplePolyG a` has degree `6`. -/
theorem natDegree_examplePolyG (a : ℤ) : (examplePolyG a).natDegree = 6 := by
  rw [examplePolyG_eq_reciprocalLift, natDegree_reciprocalLift (natDegree_exampleTraceG a)]

/-- The coefficient of `X ^ 5` in `examplePolyG a` is `-a`. -/
theorem coeff_five_examplePolyG (a : ℤ) : (examplePolyG a).coeff 5 = -a := by
  rw [examplePolyG_def]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num

/-- The one-parameter family of degree-`10` reciprocal polynomials
`H_a(X) = (X^10 + 1) - a(X^9 + X) - a(X^8 + X^2) - (1 - a)(X^6 + X^4) - (1 - 2a)X^5`. -/
noncomputable def examplePolyH (a : ℤ) : ℤ[X] :=
  (X ^ 10 + 1) - C a * (X ^ 9 + X) - C a * (X ^ 8 + X ^ 2) -
    C (1 - a) * (X ^ 6 + X ^ 4) - C (1 - 2 * a) * X ^ 5

/-- Definitional expansion of `Polynomial.examplePolyH`. -/
theorem examplePolyH_def (a : ℤ) :
    examplePolyH a =
      (X ^ 10 + 1) - C a * (X ^ 9 + X) - C a * (X ^ 8 + X ^ 2) -
        C (1 - a) * (X ^ 6 + X ^ 4) - C (1 - 2 * a) * X ^ 5 := rfl

/-- The quintic trace polynomial `h_a(X) = X(X^2 - 4)(X + 1)(X - (a + 1)) - 1` associated to
`examplePolyH a`. -/
noncomputable def exampleTraceH (a : ℤ) : ℤ[X] :=
  X * (X ^ 2 - 4) * (X + 1) * (X - C (a + 1)) - 1

/-- Definitional expansion of `Polynomial.exampleTraceH`. -/
theorem exampleTraceH_def (a : ℤ) :
    exampleTraceH a = X * (X ^ 2 - 4) * (X + 1) * (X - C (a + 1)) - 1 := rfl

/-- Expanded form of `exampleTraceH a`. -/
theorem exampleTraceH_eq (a : ℤ) :
    exampleTraceH a =
      X ^ 5 - C a * X ^ 4 - C (a + 5) * X ^ 3 + C (4 * a) * X ^ 2 + C (4 * a + 4) * X - 1 := by
  rw [exampleTraceH_def]; simp only [C_add, C_mul, C_1, C_ofNat]; ring

/-- `exampleTraceH a` coincides with `traceConstructionEven 4 (X + 1) (a + 1)`. -/
theorem exampleTraceH_eq_traceConstructionEven (a : ℤ) :
    exampleTraceH a = traceConstructionEven 4 (X + 1) (a + 1) := by
  rw [exampleTraceH_def, traceConstructionEven_def, cyclotomicTracePoly_four]

/-- Joukowsky lift identity `examplePolyH a = reciprocalLift 5 (exampleTraceH a)`. -/
theorem examplePolyH_eq_reciprocalLift (a : ℤ) :
    examplePolyH a = reciprocalLift 5 (exampleTraceH a) := by
  rw [reciprocalLift_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [exampleTraceH_eq]
  set P : ℤ[X] :=
    X ^ 5 - C a * X ^ 4 - C (a + 5) * X ^ 3 + C (4 * a) * X ^ 2 + C (4 * a + 4) * X - 1
  have hc0 : P.coeff 0 = -1 := by
    simp only [P, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hc1 : P.coeff 1 = 4 * a + 4 := by
    simp only [P, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hc2 : P.coeff 2 = 4 * a := by
    simp only [P, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hc3 : P.coeff 3 = -(a + 5) := by
    simp only [P, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hc4 : P.coeff 4 = -a := by
    simp only [P, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hc5 : P.coeff 5 = 1 := by
    simp only [P, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  rw [hc0, hc1, hc2, hc3, hc4, hc5, examplePolyH_def]
  simp only [C_1, C_neg, C_add, C_sub, C_mul, C_ofNat]; ring

/-- `examplePolyH a` has degree `10`. -/
theorem natDegree_examplePolyH (a : ℤ) : (examplePolyH a).natDegree = 10 := by
  have h5_deg : (exampleTraceH a).natDegree = 5 := by
    rw [exampleTraceH_eq_traceConstructionEven, traceConstructionEven_def,
      cyclotomicTracePoly_four]
    have h4 : (X ^ 2 - 4 : ℤ[X]).Monic := by
      rw [← C_ofNat]; exact monic_X_pow_sub_C (4 : ℤ) (by decide)
    have h1 : (X + 1 : ℤ[X]).Monic := by rw [← C_1]; exact monic_X_add_C (1 : ℤ)
    have hF : (X * (X ^ 2 - 4) * (X + 1) : ℤ[X]).Monic := (monic_X.mul h4).mul h1
    have h4_deg : (X ^ 2 - 4 : ℤ[X]).natDegree = 2 := by rw [← C_ofNat, natDegree_X_pow_sub_C]
    have h1_deg : (X + 1 : ℤ[X]).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    have hP_deg : (X * (X ^ 2 - 4) * (X + 1) * (X - C (a + 1)) : ℤ[X]).natDegree = 5 := by
      rw [hF.natDegree_mul (monic_X_sub_C _), (monic_X.mul h4).natDegree_mul h1,
        monic_X.natDegree_mul h4, natDegree_X, h4_deg, h1_deg, natDegree_X_sub_C]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hP_deg]; omega), hP_deg]
  rw [examplePolyH_eq_reciprocalLift, natDegree_reciprocalLift h5_deg]

/-- The coefficient of `X ^ 9` in `examplePolyH a` is `-a`. -/
theorem coeff_nine_examplePolyH (a : ℤ) : (examplePolyH a).coeff 9 = -a := by
  rw [examplePolyH_def]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num

end ExplicitFamilies

end Polynomial

open Polynomial

namespace Real

section PrivateHelpers

private lemma exists_root_Ioo_of_neg_pos {Rr : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hu : Rr.eval u < 0) (hv : 0 < Rr.eval v) :
    ∃ η ∈ Set.Ioo u v, Rr.eval η = 0 := by
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc huv.le Rr.continuous.continuousOn
    ⟨hu.le, hv.le⟩
  refine ⟨η, ⟨lt_of_le_of_ne hη_mem.1 fun h ↦ ?_, lt_of_le_of_ne hη_mem.2 fun h ↦ ?_⟩, hη_eq⟩
  · subst h; dsimp at hη_eq; linarith
  · subst h; dsimp at hη_eq; linarith

private lemma exists_root_Ioo_of_pos_neg {Rr : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hu : 0 < Rr.eval u) (hv : Rr.eval v < 0) :
    ∃ η ∈ Set.Ioo u v, Rr.eval η = 0 := by
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc' huv.le Rr.continuous.continuousOn
    ⟨hv.le, hu.le⟩
  refine ⟨η, ⟨lt_of_le_of_ne hη_mem.1 fun h ↦ ?_, lt_of_le_of_ne hη_mem.2 fun h ↦ ?_⟩, hη_eq⟩
  · subst h; dsimp at hη_eq; linarith
  · subst h; dsimp at hη_eq; linarith

private lemma aeval_real_of_eval_map_eq_zero {T : ℤ[X]} {w : ℝ}
    (h : (T.map (Int.castRingHom ℝ)).eval w = 0) : aeval w T = 0 := by
  rwa [aeval_def, RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ), ← eval_map]

private lemma aeval_complex_map_real_of_aeval_real {T : ℤ[X]} {w : ℝ}
    (h : aeval w T = 0) : aeval (w : ℂ) (T.map (Int.castRingHom ℝ)) = 0 := by
  have hwC : aeval (w : ℂ) T = 0 := by
    have hcomp : algebraMap ℤ ℂ = Complex.ofRealHom.comp (algebraMap ℤ ℝ) := RingHom.ext_int _ _
    rw [aeval_def, hcomp, show (w : ℂ) = Complex.ofRealHom w from rfl, ← Polynomial.hom_eval₂,
      ← aeval_def, h, map_zero]
  rw [aeval_def, eval₂_map]
  simpa [aeval_def, RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ))
    (algebraMap ℤ ℂ)] using hwC

private lemma irreducible_map_rat_of_natDegree_two_or_three {T : ℤ[X]} (hmon : T.Monic)
    (hdeg : T.natDegree = 2 ∨ T.natDegree = 3) (hno : ∀ r : ℤ, T.eval r ≠ 0) :
    Irreducible (T.map (Int.castRingHom ℚ)) := by
  rw [← hmon.irreducible_int_iff_map_rat,
    hmon.irreducible_int_iff_of_natDegree_eq_two_or_three hdeg]
  exact fun r _ ↦ hno r

private lemma salemTracePoly_eq_of_minpoly_eq_reciprocalLift {β : ℝ} {m : ℕ}
    {T : ℤ[X]} (hT_deg : T.natDegree = m) (hmin : minpoly ℤ β = reciprocalLift m T) :
    salemTracePoly β = T := by
  have hdeg_min : (minpoly ℤ β).natDegree = 2 * m := by
    rw [hmin, natDegree_reciprocalLift hT_deg]
  rw [salemTracePoly_def, hdeg_min, Nat.mul_div_cancel_left m (by decide : 0 < 2), hmin]
  exact reciprocalTrace_reciprocalLift hT_deg.le

private lemma eq_sextic_of_selfReciprocal {P : ℤ[X]} (hmon : P.Monic) (hsr : P.IsSelfReciprocal)
    (hdeg : P.natDegree = 6) :
    P = X ^ 6 + C (P.coeff 5) * X ^ 5 + C (P.coeff 4) * X ^ 4 + C (P.coeff 3) * X ^ 3 +
      C (P.coeff 4) * X ^ 2 + C (P.coeff 5) * X + 1 := by
  have hc6 : P.coeff 6 = 1 := by rw [← hdeg, ← leadingCoeff, hmon.leadingCoeff]
  have hc0 : P.coeff 0 = 1 := hsr.coeff_zero_eq_leadingCoeff.trans hmon.leadingCoeff
  have hc1 : P.coeff 1 = P.coeff 5 := by
    have h := hsr.coeff_natDegree_sub (by omega : 1 ≤ P.natDegree); rw [hdeg] at h; exact h
  have hc2 : P.coeff 2 = P.coeff 4 := by
    have h := hsr.coeff_natDegree_sub (by omega : 2 ≤ P.natDegree); rw [hdeg] at h; exact h
  ext (_ | _ | _ | _ | _ | _ | _ | k)
  · simp only [hc0, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [hc1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [hc2, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [hc6, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num

private lemma eq_quartic_of_selfReciprocal {P : ℤ[X]} (hmon : P.Monic) (hsr : P.IsSelfReciprocal)
    (hdeg : P.natDegree = 4) :
    P = X ^ 4 + C (P.coeff 3) * X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 3) * X + 1 := by
  have hc4 : P.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hmon.leadingCoeff]
  have hc0 : P.coeff 0 = 1 := hsr.coeff_zero_eq_leadingCoeff.trans hmon.leadingCoeff
  have hc1 : P.coeff 1 = P.coeff 3 := by
    have h := hsr.coeff_natDegree_sub (by omega : 1 ≤ P.natDegree); rw [hdeg] at h; exact h
  ext (_ | _ | _ | _ | _ | k)
  · simp only [hc0, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [hc1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · simp only [hc4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num

end PrivateHelpers

section ExampleOne

/-- **Example (1) degree lower bound**: if `α` is a Salem number of degree `2 * t` and `α ^ 2 - 1`
is an algebraic unit, then `3 ≤ t`. -/
theorem IsSalem.three_le_half_deg_of_pow_two_sub_one_unit {α : ℝ} (hα : α.IsSalem)
    (hu : IsAlgebraicUnit (α ^ 2 - 1)) :
    3 ≤ (minpoly ℤ α).natDegree / 2 := by
  have ht2 : 2 ≤ (minpoly ℤ α).natDegree / 2 := by
    have := hα.four_le_natDegree_minpoly_int; omega
  have h2 := (IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace hα).mp hu
  obtain ⟨k, hk⟩ := h2.1
  omega

/-- **Example (1) characterization in degree `6`**: if `α` is a Salem number of degree `6` and
`α ^ 2 - 1` is an algebraic unit, then `minpoly ℤ α = Polynomial.examplePolyF a` for some
`a : ℤ`. -/
theorem IsSalem.exists_examplePolyF_of_deg_six_pow_two_sub_one_unit {α : ℝ} (hα : α.IsSalem)
    (hdeg : (minpoly ℤ α).natDegree = 6) (hu : IsAlgebraicUnit (α ^ 2 - 1)) :
    ∃ a : ℤ, minpoly ℤ α = Polynomial.examplePolyF a := by
  have hc := (IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_coeff hα).mp hu
  rw [hdeg] at hc
  obtain ⟨_, ha3, ha2⟩ := hc
  norm_num [Finset.Icc_self] at ha3 ha2
  have ha5 : (minpoly ℤ α).coeff 5 = (minpoly ℤ α).coeff 1 := by
    have h := hα.isSelfReciprocal_minpoly_int.coeff_natDegree_sub
      (by omega : 1 ≤ (minpoly ℤ α).natDegree)
    rw [hdeg] at h; exact h.symm
  have ha4 : (minpoly ℤ α).coeff 4 = (minpoly ℤ α).coeff 2 := by
    have h := hα.isSelfReciprocal_minpoly_int.coeff_natDegree_sub
      (by omega : 2 ≤ (minpoly ℤ α).natDegree)
    rw [hdeg] at h; exact h.symm
  set c1 := (minpoly ℤ α).coeff 1
  refine ⟨-c1, ?_⟩
  rw [eq_sextic_of_selfReciprocal (minpoly.monic hα.isIntegral)
    hα.isSelfReciprocal_minpoly_int hdeg, ha5, ha4, ha3, ha2, examplePolyF_def]
  simp only [c1, C_neg, C_sub, C_1, C_mul, C_ofNat]; ring

/-- **Example (1) existence and uniqueness for `a ≥ 0`**: for every integer `a ≥ 0`, there
exists a unique Salem number `α` whose minimal polynomial over `ℤ` is
`Polynomial.examplePolyF a`. -/
theorem existsUnique_isSalem_examplePolyF {a : ℤ} (ha : 0 ≤ a) :
    ∃! α : ℝ, α.IsSalem ∧ minpoly ℤ α = Polynomial.examplePolyF a := by
  set T : ℤ[X] := exampleTraceF a
  have hT_mon : T.Monic := monic_exampleTraceF a
  have hT_deg : T.natDegree = 3 := natDegree_exampleTraceF a
  have hT_irr : Irreducible (T.map (Int.castRingHom ℚ)) := by
    refine irreducible_map_rat_of_natDegree_two_or_three hT_mon (Or.inr hT_deg) fun r hev ↦ ?_
    simp only [T, exampleTraceF, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
      eval_one] at hev
    have hmul : (r ^ 2 - 4) * (r - a) = 1 := by linarith
    have hdvd : r ^ 2 - 4 = 1 ∨ r ^ 2 - 4 = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨r - a, hmul⟩)
    rcases hdvd with h1 | hm1
    · have : r ≤ -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
      rcases this with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith
    · have : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
      rcases this with h | rfl | rfl | rfl | h <;> nlinarith
  set Tr : ℝ[X] := T.map (Int.castRingHom ℝ)
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hev_Tr : ∀ x : ℝ, Tr.eval x = (x ^ 2 - 4) * (x - (a : ℝ)) - 1 := fun x ↦ by
    simp [Tr, T, exampleTraceF]
  have h_m2 : Tr.eval (-2) < 0 := by rw [hev_Tr]; norm_num
  have h_m1 : 0 < Tr.eval (-1) := by rw [hev_Tr]; linarith
  have h_2 : Tr.eval 2 < 0 := by rw [hev_Tr]; norm_num
  have h_a3 : 0 < Tr.eval ((a : ℝ) + 3) := by rw [hev_Tr]; nlinarith
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ := exists_root_Ioo_of_neg_pos (by norm_num : (-2 : ℝ) < -1)
    h_m2 h_m1
  obtain ⟨r₂, hr₂_mem, hr₂_root⟩ := exists_root_Ioo_of_pos_neg (by norm_num : (-1 : ℝ) < 2)
    h_m1 h_2
  obtain ⟨r₃, hr₃_mem, hr₃_root⟩ := exists_root_Ioo_of_neg_pos (by linarith : (2 : ℝ) < (a : ℝ) + 3)
    h_2 h_a3
  let s : Finset ℝ := {r₁, r₂, r₃}
  have h12 : r₁ ≠ r₂ := by linarith [hr₁_mem.2, hr₂_mem.1]
  have h13 : r₁ ≠ r₃ := by linarith [hr₁_mem.2, hr₃_mem.1]
  have h23 : r₂ ≠ r₃ := by linarith [hr₂_mem.2, hr₃_mem.1]
  have hs_card : s.card = Tr.natDegree := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
      hT_mon.natDegree_map, hT_deg]
    · simp [h23]
    · simp [h12, h13]
  obtain ⟨hTr_sp, _, hTr_all⟩ := splits_real_and_separable_of_card_roots (hT_mon.map _).ne_zero
    (fun x hx ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hs_card
  obtain ⟨α, ⟨hα, hα_T⟩, hα_uniq⟩ := existsUnique_isSalem_of_tracePoly hT_mon (by omega : 2 ≤ _)
    hT_irr hTr_sp hr₃_mem.1 (aeval_real_of_eval_map_eq_zero hr₃_root) fun w hw hroot ↦ by
      obtain ⟨u, hu_mem, hu_eq⟩ := hTr_all (w : ℂ) (aeval_complex_map_real_of_aeval_real hroot)
      have hwu : u = w := Complex.ofReal_injective hu_eq
      subst hwu
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu_mem
      rcases hu_mem with rfl | rfl | rfl
      · exact ⟨hr₁_mem.1, by linarith [hr₁_mem.2]⟩
      · exact ⟨by linarith [hr₂_mem.1], hr₂_mem.2⟩
      · exact absurd rfl hw
  refine ⟨α, ⟨hα, ?_⟩, fun β ⟨hβ, hminβ⟩ ↦ hα_uniq β ⟨hβ, ?_⟩⟩
  · rw [(hα.spec_of_salemTracePoly_eq hα_T).1, hT_deg, examplePolyF_eq_reciprocalLift]
  · exact salemTracePoly_eq_of_minpoly_eq_reciprocalLift hT_deg
      (hminβ.trans (examplePolyF_eq_reciprocalLift a))

/-- **Example (1) unit property**: if `α` is a Salem number with minimal polynomial
`Polynomial.examplePolyF a`, then `α ^ 2 - 1` is an algebraic unit. -/
theorem isSalem_examplePolyF_pow_two_sub_one_unit {a : ℤ} {α : ℝ} (hα : α.IsSalem)
    (hmin : minpoly ℤ α = Polynomial.examplePolyF a) :
    IsAlgebraicUnit (α ^ 2 - 1) := by
  have hT : salemTracePoly α = exampleTraceF a :=
    salemTracePoly_eq_of_minpoly_eq_reciprocalLift (natDegree_exampleTraceF a)
      (hmin.trans (examplePolyF_eq_reciprocalLift a))
  have h2 := (IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace hα).mpr
  rw [hT, hmin, natDegree_examplePolyF, exampleTraceF_def] at h2
  refine h2 ⟨⟨1, rfl⟩, ?_, ?_⟩ <;> simp

/-- **Example (1) infinitude**: there are infinitely many Salem numbers `α` of degree `6` for which
`α ^ 2 - 1` is an algebraic unit. -/
theorem infinite_salem_deg_six_pow_two_sub_one_unit :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 6 ∧
      IsAlgebraicUnit (α ^ 2 - 1)} := by
  classical
  let f : ℕ → ℝ := fun k ↦ (existsUnique_isSalem_examplePolyF (Int.natCast_nonneg k)).exists.choose
  have hf_spec : ∀ k : ℕ, (f k).IsSalem ∧ minpoly ℤ (f k) = examplePolyF k := fun k ↦
    (existsUnique_isSalem_examplePolyF (Int.natCast_nonneg k)).exists.choose_spec
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ hfk ↦ ?_) fun k ↦ ?_
  · have hpoly : examplePolyF (k₁ : ℤ) = examplePolyF (k₂ : ℤ) := by
      rw [← (hf_spec k₁).2, ← (hf_spec k₂).2, hfk]
    have hc5 := congrArg (fun p : ℤ[X] ↦ p.coeff 5) hpoly
    rw [coeff_five_examplePolyF, coeff_five_examplePolyF] at hc5
    omega
  · obtain ⟨hα, hmin⟩ := hf_spec k
    exact ⟨hα, by rw [hmin, natDegree_examplePolyF],
      isSalem_examplePolyF_pow_two_sub_one_unit hα hmin⟩

end ExampleOne

section ExampleTwo

/-- **Example (2) minimal polynomial**: if `α` is a Salem number of degree `6` and `α ^ 4 - 1` is
an algebraic unit, then `minpoly ℤ α = Polynomial.examplePolyF 0`. -/
theorem minpoly_eq_examplePolyF_zero_of_deg_six_pow_four_sub_one_unit {α : ℝ} (hα : α.IsSalem)
    (hdeg : (minpoly ℤ α).natDegree = 6) (hu : IsAlgebraicUnit (α ^ 4 - 1)) :
    minpoly ℤ α = Polynomial.examplePolyF 0 := by
  have hc := (IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_coeff hα).mp hu
  rw [hdeg] at hc
  rcases hc with ⟨hmod, _, _, _⟩ | ⟨_, ha3, ha2, ha1⟩
  · omega
  · norm_num [Finset.Icc_self] at ha3 ha2 ha1
    have ha5 : (minpoly ℤ α).coeff 5 = (minpoly ℤ α).coeff 1 := by
      have h := hα.isSelfReciprocal_minpoly_int.coeff_natDegree_sub
        (by omega : 1 ≤ (minpoly ℤ α).natDegree)
      rw [hdeg] at h; exact h.symm
    have ha4 : (minpoly ℤ α).coeff 4 = (minpoly ℤ α).coeff 2 := by
      have h := hα.isSelfReciprocal_minpoly_int.coeff_natDegree_sub
        (by omega : 2 ≤ (minpoly ℤ α).natDegree)
      rw [hdeg] at h; exact h.symm
    rw [eq_sextic_of_selfReciprocal (minpoly.monic hα.isIntegral)
      hα.isSelfReciprocal_minpoly_int hdeg, ha5, ha4, ha3, ha2, ha1, examplePolyF_zero]
    simp only [C_0, zero_mul, add_zero, C_neg, C_1]; ring

/-- **Example (2) uniqueness**: there exists a unique Salem number `α` of degree `6` such that
`α ^ 4 - 1` is an algebraic unit. -/
theorem existsUnique_salem_deg_six_pow_four_sub_one_unit :
    ∃! α : ℝ, α.IsSalem ∧ (minpoly ℤ α).natDegree = 6 ∧ IsAlgebraicUnit (α ^ 4 - 1) := by
  obtain ⟨α, ⟨hα, hmin⟩, _⟩ := existsUnique_isSalem_examplePolyF (le_rfl : (0 : ℤ) ≤ 0)
  have hT : salemTracePoly α = exampleTraceF 0 :=
    salemTracePoly_eq_of_minpoly_eq_reciprocalLift (natDegree_exampleTraceF 0)
      (hmin.trans (examplePolyF_eq_reciprocalLift 0))
  have hu4 : IsAlgebraicUnit (α ^ 4 - 1) := by
    have h4 := (IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_trace hα).mpr
    rw [hT, hmin, natDegree_examplePolyF, exampleTraceF_def] at h4
    refine h4 ⟨⟨1, rfl⟩, ?_, ?_, ?_⟩ <;> simp
  refine ⟨α, ⟨hα, by rw [hmin, natDegree_examplePolyF], hu4⟩, fun β ⟨hβ, hdegβ, hu4β⟩ ↦ ?_⟩
  have hminβ := minpoly_eq_examplePolyF_zero_of_deg_six_pow_four_sub_one_unit hβ hdegβ hu4β
  exact (existsUnique_isSalem_examplePolyF (le_rfl : (0 : ℤ) ≤ 0)).unique
    ⟨hβ, hminβ⟩ ⟨hα, hmin⟩

end ExampleTwo

section ExampleThree

/-- **Example (3) quartic minimal polynomial**: if `α` is a Salem number of degree `4` and
`α ^ 3 - 1` is an algebraic unit, then `minpoly ℤ α = X ^ 4 - X ^ 3 - X ^ 2 - X + 1`. -/
theorem minpoly_eq_of_deg_four_pow_three_sub_one_unit {α : ℝ} (hα : α.IsSalem)
    (hdeg : (minpoly ℤ α).natDegree = 4) (hu : IsAlgebraicUnit (α ^ 3 - 1)) :
    minpoly ℤ α = X ^ 4 - X ^ 3 - X ^ 2 - X + 1 := by
  have hc := (IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_coeff hα).mp hu
  rw [hdeg] at hc
  rcases hc with ⟨hmod, _, _⟩ | ⟨hmod, _, _⟩ | ⟨_, ha2, ha1⟩
  · omega
  · omega
  · have hIcc : Finset.Icc 1 (4 / 2 - 2) = ∅ := Finset.Icc_eq_empty (by decide)
    rw [hIcc] at ha1
    norm_num at ha2 ha1
    have ha3 : (minpoly ℤ α).coeff 3 = (minpoly ℤ α).coeff 1 := by
      have h := hα.isSelfReciprocal_minpoly_int.coeff_natDegree_sub
        (by omega : 1 ≤ (minpoly ℤ α).natDegree)
      rw [hdeg] at h; exact h.symm
    rw [eq_quartic_of_selfReciprocal (minpoly.monic hα.isIntegral)
      hα.isSelfReciprocal_minpoly_int hdeg, ha3, ha2, ha1]
    simp only [C_neg, C_1]; ring

/-- **Example (3) quartic uniqueness**: there exists a unique quartic Salem number `α` such that
`α ^ 3 - 1` is an algebraic unit. -/
theorem existsUnique_salem_deg_four_pow_three_sub_one_unit :
    ∃! α : ℝ, α.IsSalem ∧ (minpoly ℤ α).natDegree = 4 ∧ IsAlgebraicUnit (α ^ 3 - 1) := by
  set T : ℤ[X] := X ^ 2 - X - 3
  have hT_mon : T.Monic := by dsimp [T]; monicity!
  have hT_deg : T.natDegree = 2 := by dsimp [T]; compute_degree!
  have hT_lift : reciprocalLift 2 T = X ^ 4 - X ^ 3 - X ^ 2 - X + 1 := by
    rw [reciprocalLift_two]
    have hc2 : T.coeff 2 = 1 := hT_deg ▸ hT_mon.leadingCoeff
    have hc1 : T.coeff 1 = -1 := by
      simp only [T, ← C_ofNat, coeff_sub, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have hc0 : T.coeff 0 = -3 := by
      simp only [T, ← C_ofNat, coeff_sub, coeff_X_pow, coeff_X, coeff_C]; norm_num
    rw [hc2, hc1, hc0]; simp only [C_1, C_neg, C_add, C_mul, C_ofNat]; ring
  have hT_irr : Irreducible (T.map (Int.castRingHom ℚ)) := by
    refine irreducible_map_rat_of_natDegree_two_or_three hT_mon (Or.inl hT_deg) fun r hev ↦ ?_
    simp only [T, eval_sub, eval_pow, eval_X, eval_ofNat] at hev
    have : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
    rcases this with h | rfl | rfl | rfl | rfl | h <;> nlinarith
  set Tr : ℝ[X] := T.map (Int.castRingHom ℝ)
  have hev_Tr : ∀ x : ℝ, Tr.eval x = x ^ 2 - x - 3 := fun x ↦ by simp [Tr, T]
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ := exists_root_Ioo_of_pos_neg (by norm_num : (-2 : ℝ) < 0)
    (by rw [hev_Tr]; norm_num) (by rw [hev_Tr]; norm_num)
  obtain ⟨r₂, hr₂_mem, hr₂_root⟩ := exists_root_Ioo_of_neg_pos (by norm_num : (2 : ℝ) < 3)
    (by rw [hev_Tr]; norm_num) (by rw [hev_Tr]; norm_num)
  let s : Finset ℝ := {r₁, r₂}
  have h12 : r₁ ≠ r₂ := by linarith [hr₁_mem.2, hr₂_mem.1]
  have hs_card : s.card = Tr.natDegree := by
    rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton, hT_mon.natDegree_map,
      hT_deg]
  obtain ⟨hTr_sp, _, hTr_all⟩ := splits_real_and_separable_of_card_roots (hT_mon.map _).ne_zero
    (fun x hx ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) hs_card
  obtain ⟨α, ⟨hα, hα_T⟩, hα_uniq⟩ := existsUnique_isSalem_of_tracePoly hT_mon (by omega : 2 ≤ _)
    hT_irr hTr_sp hr₂_mem.1 (aeval_real_of_eval_map_eq_zero hr₂_root) fun w hw hroot ↦ by
      obtain ⟨u, hu_mem, hu_eq⟩ := hTr_all (w : ℂ) (aeval_complex_map_real_of_aeval_real hroot)
      have hwu : u = w := Complex.ofReal_injective hu_eq
      subst hwu
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact ⟨hr₁_mem.1, by linarith [hr₁_mem.2]⟩
      · exact absurd rfl hw
  have hu3 : IsAlgebraicUnit (α ^ 3 - 1) := by
    rw [IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace hα, hα_T]
    refine ⟨?_, ?_⟩ <;> simp [T]
  refine ⟨α, ⟨hα, by rw [(hα.spec_of_salemTracePoly_eq hα_T).2.2.1, hT_deg], hu3⟩, ?_⟩
  rintro β ⟨hβ, hdegβ, hu3β⟩
  have hminβ : minpoly ℤ β = reciprocalLift 2 T :=
    (minpoly_eq_of_deg_four_pow_three_sub_one_unit hβ hdegβ hu3β).trans hT_lift.symm
  exact hα_uniq β ⟨hβ, salemTracePoly_eq_of_minpoly_eq_reciprocalLift hT_deg hminβ⟩

/-- **Example (3) existence and uniqueness for `G_a` (`3 ≤ a`)**: for every integer `a ≥ 3`,
there exists a unique Salem number `α` whose minimal polynomial over `ℤ` is
`Polynomial.examplePolyG a`. -/
theorem existsUnique_isSalem_examplePolyG {a : ℤ} (ha : 3 ≤ a) :
    ∃! α : ℝ, α.IsSalem ∧ minpoly ℤ α = Polynomial.examplePolyG a := by
  set T : ℤ[X] := exampleTraceG a
  have hT_mon : T.Monic := monic_exampleTraceG a
  have hT_deg : T.natDegree = 3 := natDegree_exampleTraceG a
  have hT_irr : Irreducible (T.map (Int.castRingHom ℚ)) := by
    refine irreducible_map_rat_of_natDegree_two_or_three hT_mon (Or.inr hT_deg) fun r hev ↦ ?_
    simp only [T, exampleTraceG, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_ofNat,
      eval_one] at hev
    have hmul : (r - 2) * (r + 1) * (r - (a - 1)) = 1 := by linarith
    have hd1 : r - 2 = 1 ∨ r - 2 = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨(r + 1) * (r - (a - 1)), by linarith⟩)
    have hd2 : r + 1 = 1 ∨ r + 1 = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨(r - 2) * (r - (a - 1)), by linarith⟩)
    omega
  set Tr : ℝ[X] := T.map (Int.castRingHom ℝ)
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hev_Tr : ∀ x : ℝ, Tr.eval x = (x - 2) * (x + 1) * (x - ((a : ℝ) - 1)) - 1 := fun x ↦ by
    simp [Tr, T, exampleTraceG]
  have h_m1 : Tr.eval (-1) < 0 := by rw [hev_Tr]; norm_num
  have h_1 : 0 < Tr.eval 1 := by rw [hev_Tr]; linarith
  have h_2 : Tr.eval 2 < 0 := by rw [hev_Tr]; norm_num
  have h_am1 : Tr.eval ((a : ℝ) - 1) < 0 := by rw [hev_Tr]; norm_num
  have h_a : 0 < Tr.eval (a : ℝ) := by rw [hev_Tr]; nlinarith
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ := exists_root_Ioo_of_neg_pos (by norm_num : (-1 : ℝ) < 1)
    h_m1 h_1
  obtain ⟨r₂, hr₂_mem, hr₂_root⟩ := exists_root_Ioo_of_pos_neg (by norm_num : (1 : ℝ) < 2)
    h_1 h_2
  obtain ⟨r₃, hr₃_mem, hr₃_root⟩ := exists_root_Ioo_of_neg_pos (by linarith : (a : ℝ) - 1 < (a : ℝ))
    h_am1 h_a
  let s : Finset ℝ := {r₁, r₂, r₃}
  have h12 : r₁ ≠ r₂ := by linarith [hr₁_mem.2, hr₂_mem.1]
  have h13 : r₁ ≠ r₃ := by linarith [hr₁_mem.2, hr₃_mem.1]
  have h23 : r₂ ≠ r₃ := by linarith [hr₂_mem.2, hr₃_mem.1]
  have hs_card : s.card = Tr.natDegree := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
      hT_mon.natDegree_map, hT_deg]
    · simp [h23]
    · simp [h12, h13]
  obtain ⟨hTr_sp, _, hTr_all⟩ := splits_real_and_separable_of_card_roots (hT_mon.map _).ne_zero
    (fun x hx ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hs_card
  obtain ⟨α, ⟨hα, hα_T⟩, hα_uniq⟩ := existsUnique_isSalem_of_tracePoly hT_mon (by omega : 2 ≤ _)
    hT_irr hTr_sp (by linarith [hr₃_mem.1] : (2 : ℝ) < r₃)
    (aeval_real_of_eval_map_eq_zero hr₃_root) fun w hw hroot ↦ by
      obtain ⟨u, hu_mem, hu_eq⟩ := hTr_all (w : ℂ) (aeval_complex_map_real_of_aeval_real hroot)
      have hwu : u = w := Complex.ofReal_injective hu_eq
      subst hwu
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu_mem
      rcases hu_mem with rfl | rfl | rfl
      · exact ⟨by linarith [hr₁_mem.1], by linarith [hr₁_mem.2]⟩
      · exact ⟨by linarith [hr₂_mem.1], hr₂_mem.2⟩
      · exact absurd rfl hw
  refine ⟨α, ⟨hα, ?_⟩, fun β ⟨hβ, hminβ⟩ ↦ hα_uniq β ⟨hβ, ?_⟩⟩
  · rw [(hα.spec_of_salemTracePoly_eq hα_T).1, hT_deg, examplePolyG_eq_reciprocalLift]
  · exact salemTracePoly_eq_of_minpoly_eq_reciprocalLift hT_deg
      (hminβ.trans (examplePolyG_eq_reciprocalLift a))

/-- **Example (3) unit property**: if `α` is a Salem number with minimal polynomial
`Polynomial.examplePolyG a`, then `α ^ 3 - 1` is an algebraic unit. -/
theorem isSalem_examplePolyG_pow_three_sub_one_unit {a : ℤ} {α : ℝ} (hα : α.IsSalem)
    (hmin : minpoly ℤ α = Polynomial.examplePolyG a) :
    IsAlgebraicUnit (α ^ 3 - 1) := by
  have hT : salemTracePoly α = exampleTraceG a :=
    salemTracePoly_eq_of_minpoly_eq_reciprocalLift (natDegree_exampleTraceG a)
      (hmin.trans (examplePolyG_eq_reciprocalLift a))
  rw [IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace hα, hT, exampleTraceG_def]
  refine ⟨?_, ?_⟩ <;> simp

/-- **Example (3) infinitude**: there are infinitely many Salem numbers `α` of degree `6` for which
`α ^ 3 - 1` is an algebraic unit. -/
theorem infinite_salem_deg_six_pow_three_sub_one_unit :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 6 ∧
      IsAlgebraicUnit (α ^ 3 - 1)} := by
  classical
  let f : ℕ → ℝ := fun k ↦
    (existsUnique_isSalem_examplePolyG (by omega : (3 : ℤ) ≤ 3 + (k : ℤ))).exists.choose
  have hf_spec : ∀ k : ℕ, (f k).IsSalem ∧ minpoly ℤ (f k) = examplePolyG (3 + (k : ℤ)) := fun k ↦
    (existsUnique_isSalem_examplePolyG (by omega : (3 : ℤ) ≤ 3 + (k : ℤ))).exists.choose_spec
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ hfk ↦ ?_) fun k ↦ ?_
  · have hpoly : examplePolyG (3 + (k₁ : ℤ)) = examplePolyG (3 + (k₂ : ℤ)) := by
      rw [← (hf_spec k₁).2, ← (hf_spec k₂).2, hfk]
    have hc5 := congrArg (fun p : ℤ[X] ↦ p.coeff 5) hpoly
    rw [coeff_five_examplePolyG, coeff_five_examplePolyG] at hc5
    omega
  · obtain ⟨hα, hmin⟩ := hf_spec k
    exact ⟨hα, by rw [hmin, natDegree_examplePolyG],
      isSalem_examplePolyG_pow_three_sub_one_unit hα hmin⟩

end ExampleThree

section ExampleFour

/-- **Example (4) threshold construction**: for all sufficiently large integers `a`, there exists a
Salem number `α` of degree `10` with minimal polynomial `Polynomial.examplePolyH a` such that
`α ^ k - 1` is an algebraic unit for every `1 ≤ k ≤ 4`. -/
theorem exists_threshold_examplePolyH :
    ∃ B : ℤ, ∀ a : ℤ, B < a →
      ∃ α : ℝ, α.IsSalem ∧ minpoly ℤ α = Polynomial.examplePolyH a ∧
        (minpoly ℤ α).natDegree = 10 ∧
        ∀ k ∈ Finset.Icc 1 4, IsAlgebraicUnit (α ^ k - 1) := by
  have hD_mon : (X + 1 : ℤ[X]).Monic := by rw [← C_1]; exact monic_X_add_C (1 : ℤ)
  have hD_sep : ((X + 1 : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    simpa [sub_eq_add_neg] using separable_X_sub_C (x := (-1 : ℚ))
  have hD_deg : (X + 1 : ℤ[X]).natDegree = 5 - (4 + 4) / 2 := by compute_degree!
  have hD_roots : ∀ z : ℂ, aeval z (X + 1 : ℤ[X]) = 0 →
      z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2 := by
    intro z hz
    simp only [map_add, aeval_X, map_one] at hz
    have hzm1 : z = -1 := eq_neg_of_add_eq_zero_left hz
    subst hzm1
    simp; norm_num
  have hD_cop : IsCoprime ((X + 1 : ℤ[X]).map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly 4).map (Int.castRingHom ℚ)) := by
    rw [cyclotomicTracePoly_four, Polynomial.map_add, map_X, Polynomial.map_one]
    exact ⟨1, -1, by ring⟩
  obtain ⟨B₀, hB₀⟩ := salem_trace_construction_even (n := 4) (t := 5) (D := X + 1) (by decide)
    (by decide : Even 4) (by decide) (by decide) hD_mon hD_sep hD_deg hD_roots hD_cop
  refine ⟨B₀ - 1, fun a ha ↦ ?_⟩
  obtain ⟨hdeg5, α, hα, hα_tr, hu4⟩ := hB₀ (a + 1) (by omega)
  rw [← exampleTraceH_eq_traceConstructionEven] at hdeg5 hα_tr
  have hmin : minpoly ℤ α = examplePolyH a := by
    rw [(hα.spec_of_salemTracePoly_eq hα_tr).1, hdeg5, examplePolyH_eq_reciprocalLift]
  have hu3 : IsAlgebraicUnit (α ^ 3 - 1) := by
    rw [IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace hα, hα_tr, exampleTraceH_def]
    refine ⟨?_, ?_⟩ <;> simp
  refine ⟨α, hα, hmin, by rw [hmin, natDegree_examplePolyH], fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact hu4.pow_sub_one_of_dvd hα.isIntegral (by decide : 1 ∣ 4)
  · exact hu4.pow_sub_one_of_dvd hα.isIntegral (by decide : 2 ∣ 4)
  · exact hu3
  · exact hu4

/-- **Example (4) infinitude**: there are infinitely many Salem numbers `α` of degree `10` such
that `α ^ k - 1` is an algebraic unit for all `1 ≤ k ≤ 4`. -/
theorem infinite_salem_deg_ten_forall_le_four_unit :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 10 ∧
      ∀ k ∈ Finset.Icc 1 4, IsAlgebraicUnit (α ^ k - 1)} := by
  classical
  obtain ⟨B, hB⟩ := exists_threshold_examplePolyH
  let f : ℕ → ℝ := fun k ↦ (hB (B + 1 + (k : ℤ)) (by omega)).choose
  have hf_spec : ∀ k : ℕ, (f k).IsSalem ∧ minpoly ℤ (f k) = examplePolyH (B + 1 + (k : ℤ)) ∧
      (minpoly ℤ (f k)).natDegree = 10 ∧
      ∀ m ∈ Finset.Icc 1 4, IsAlgebraicUnit ((f k) ^ m - 1) := fun k ↦
    (hB (B + 1 + (k : ℤ)) (by omega)).choose_spec
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ hfk ↦ ?_) fun k ↦ ?_
  · have hpoly : examplePolyH (B + 1 + (k₁ : ℤ)) = examplePolyH (B + 1 + (k₂ : ℤ)) := by
      rw [← (hf_spec k₁).2.1, ← (hf_spec k₂).2.1, hfk]
    have hc9 := congrArg (fun p : ℤ[X] ↦ p.coeff 9) hpoly
    rw [coeff_nine_examplePolyH, coeff_nine_examplePolyH] at hc9
    omega
  · obtain ⟨hα, _, hdeg, hunits⟩ := hf_spec k
    exact ⟨hα, hdeg, hunits⟩

end ExampleFour

end Real

end Papers.arxiv_2309_07723
