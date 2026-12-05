module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.NumberTheory.Height.Naive

import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff

/-!
# Cantor's Height and Countability of Real Algebraic Numbers

Lean 4 formalization of Section 1 (Eqs. (1)--(3), Cantor's height, finiteness, countability, and
height-degree ordered enumeration) of Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers of
Heights 1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`).

## Main declarations

* **Cantor's coefficient sum and polynomial height** (Eqs. (2)--(3)):
  * `Papers.arxiv_2307_10645.cantorK`, `Papers.arxiv_2307_10645.cantorK_def`,
    `Papers.arxiv_2307_10645.cantorK_cast_eq_l1Norm`,
    `Papers.arxiv_2307_10645.cantorK_eq_sum_range_add_leadingCoeff`,
    `Papers.arxiv_2307_10645.cantorK_pos`,
    `Papers.arxiv_2307_10645.natAbs_coeff_le_cantorK`,
    `Papers.arxiv_2307_10645.cantorK_neg`,
    `Papers.arxiv_2307_10645.cantorK_comp_neg_X`.
  * `Papers.arxiv_2307_10645.cantorHeightPoly`,
    `Papers.arxiv_2307_10645.cantorHeightPoly_def`,
    `Papers.arxiv_2307_10645.one_le_cantorHeightPoly`,
    `Papers.arxiv_2307_10645.natDegree_le_cantorHeightPoly`,
    `Papers.arxiv_2307_10645.cantorK_le_cantorHeightPoly_add_one`,
    `Papers.arxiv_2307_10645.cantorK_le_cantorHeightPoly`,
    `Papers.arxiv_2307_10645.cantorHeightPoly_neg`,
    `Papers.arxiv_2307_10645.cantorHeightPoly_comp_neg_X`.
* **Cantor's height of a real algebraic number**:
  * `Papers.arxiv_2307_10645.cantorHeight`, `Papers.arxiv_2307_10645.cantorHeight_def`,
    `Papers.arxiv_2307_10645.cantorHeight_of_not_isAlgebraic`,
    `Papers.arxiv_2307_10645.cantorHeight_of_isAlgebraic`,
    `Papers.arxiv_2307_10645.one_le_cantorHeight_of_isAlgebraic`,
    `Papers.arxiv_2307_10645.primitiveMinpoly_neg`,
    `Papers.arxiv_2307_10645.primitiveMinpoly_comp_neg_X`,
    `Papers.arxiv_2307_10645.cantorHeight_neg`,
    `Papers.arxiv_2307_10645.cantorHeight_ratCast`,
    `Papers.arxiv_2307_10645.cantorHeight_zero`,
    `Papers.arxiv_2307_10645.cantorHeight_one`,
    `Papers.arxiv_2307_10645.cantorHeight_neg_one`,
    `Papers.arxiv_2307_10645.naiveHeight_le_cantorHeight`.
* **Level sets, counting functions, finiteness, and countability** (Section 1):
  * `Papers.arxiv_2307_10645.cantorPolySet`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet`,
    `Papers.arxiv_2307_10645.cantorRealSet`,
    `Papers.arxiv_2307_10645.phiCount`, `Papers.arxiv_2307_10645.phiTotal`.
  * `Papers.arxiv_2307_10645.finite_cantorPolySet`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_eq_biUnion_roots`,
    `Papers.arxiv_2307_10645.finite_cantorRealDegreeSet`,
    `Papers.arxiv_2307_10645.finite_cantorRealSet`.
  * `Papers.arxiv_2307_10645.phiCount_eq_zero_of_zero`,
    `Papers.arxiv_2307_10645.phiCount_eq_zero_of_lt`,
    `Papers.arxiv_2307_10645.phiTotal_eq_sum_phiCount`,
    `Papers.arxiv_2307_10645.cantorRealSet_disjoint_of_ne`,
    `Papers.arxiv_2307_10645.iUnion_cantorRealSet_eq`,
    `Papers.arxiv_2307_10645.countable_real_algebraic`,
    `Papers.arxiv_2307_10645.infinite_real_algebraic`,
    `Papers.arxiv_2307_10645.exists_cantor_height_bijection`.

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 1:

* Equation (1) (irreducible primitive defining polynomials with positive leading coefficient):
  `Papers.arxiv_2307_10645.cantorPolySet`,
  `Papers.arxiv_2307_10645.cantorRealDegreeSet_eq_biUnion_roots`.
* Equation (2) ($K = \sum_{j=0}^{k-1} |a_j| + a_k$):
  `Papers.arxiv_2307_10645.cantorK`,
  `Papers.arxiv_2307_10645.cantorK_eq_sum_range_add_leadingCoeff`,
  `Papers.arxiv_2307_10645.cantorK_cast_eq_l1Norm`.
* Equation (3) ($n = K + k - 1$, $\Phi(n, k)$, $\Phi(n)$):
  `Papers.arxiv_2307_10645.cantorHeightPoly`, `Papers.arxiv_2307_10645.cantorHeight`,
  `Papers.arxiv_2307_10645.phiCount`, `Papers.arxiv_2307_10645.phiTotal`,
  `Papers.arxiv_2307_10645.phiTotal_eq_sum_phiCount`.
* Countability and height-degree enumeration of real algebraic numbers:
  `Papers.arxiv_2307_10645.finite_cantorPolySet`,
  `Papers.arxiv_2307_10645.finite_cantorRealSet`,
  `Papers.arxiv_2307_10645.countable_real_algebraic`,
  `Papers.arxiv_2307_10645.infinite_real_algebraic`,
  `Papers.arxiv_2307_10645.exists_cantor_height_bijection`.
-/

public section

namespace Papers.arxiv_2307_10645

open Polynomial

section PolyHeight

/-- Cantor's coefficient absolute-value sum `K(P) = ∑_{j=0}^{natDegree P} |a_j|` of an integer
polynomial `P`. For `P ≠ 0` with `0 ≤ P.leadingCoeff` this equals `∑_{j=0}^{k-1} |a_j| + a_k`. -/
def cantorK (P : ℤ[X]) : ℕ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs

/-- Unfolding lemma for `cantorK`. -/
theorem cantorK_def (P : ℤ[X]) :
    cantorK P = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs := by rfl

/-- Casting `cantorK P` to `ℝ` equals the coefficient `l¹`-norm `P.l1Norm`. -/
theorem cantorK_cast_eq_l1Norm (P : ℤ[X]) : ((cantorK P : ℕ) : ℝ) = P.l1Norm := by
  rw [cantorK_def, Polynomial.l1Norm_eq_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- For an integer polynomial `P` with nonnegative leading coefficient, `cantorK P` splits as
`∑_{j=0}^{natDegree P - 1} |a_j| + P.leadingCoeff`. -/
theorem cantorK_eq_sum_range_add_leadingCoeff {P : ℤ[X]} (hlc : 0 ≤ P.leadingCoeff) :
    (cantorK P : ℤ) = (∑ j ∈ Finset.range P.natDegree, |P.coeff j|) + P.leadingCoeff := by
  rw [cantorK_def, Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum, Polynomial.coeff_natDegree,
    Int.natCast_natAbs, abs_of_nonneg hlc]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Int.natCast_natAbs (P.coeff j)

/-- A nonzero integer polynomial has strictly positive `cantorK`. -/
theorem cantorK_pos {P : ℤ[X]} (hP : P ≠ 0) : 0 < cantorK P := by
  rw [cantorK_def]
  have hlc : 0 < (P.coeff P.natDegree).natAbs := by
    rw [Polynomial.coeff_natDegree, Int.natAbs_pos]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  exact lt_of_lt_of_le hlc
    (Finset.single_le_sum (f := fun j ↦ (P.coeff j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _)))

/-- Every coefficient of `P` has absolute value at most `cantorK P`. -/
theorem natAbs_coeff_le_cantorK (P : ℤ[X]) (j : ℕ) : (P.coeff j).natAbs ≤ cantorK P := by
  by_cases hj : j ≤ P.natDegree
  · rw [cantorK_def]
    exact Finset.single_le_sum (f := fun i ↦ (P.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

@[simp]
theorem cantorK_zero : cantorK 0 = 0 := by
  simp [cantorK_def]

@[simp]
theorem cantorK_neg (P : ℤ[X]) : cantorK (-P) = cantorK P := by
  simp [cantorK_def]

private theorem coeff_comp_neg_X {R : Type*} [CommRing R] (P : R[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1) ^ j * P.coeff j := by
  induction P using Polynomial.induction_on' generalizing j with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    have hneg : (-1 : R[X]) ^ n = C ((-1 : R) ^ n) := by simp
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      mul_left_comm, hneg, ← mul_assoc, ← C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private theorem natDegree_comp_neg_X {R : Type*} [Ring R] (P : R[X]) :
    (P.comp (-X)).natDegree = P.natDegree :=
  natDegree_eq_of_degree_eq degree_comp_neg_X

@[simp]
theorem cantorK_comp_neg_X (P : ℤ[X]) : cantorK (P.comp (-X)) = cantorK P := by
  rw [cantorK_def, cantorK_def, natDegree_comp_neg_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_comp_neg_X, Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- Cantor's height of an integer polynomial `P`: `n(P) = K(P) + deg(P) - 1`. -/
def cantorHeightPoly (P : ℤ[X]) : ℕ :=
  cantorK P + P.natDegree - 1

/-- Unfolding lemma for `cantorHeightPoly`. -/
theorem cantorHeightPoly_def (P : ℤ[X]) :
    cantorHeightPoly P = cantorK P + P.natDegree - 1 := by rfl

/-- Any integer polynomial of degree at least `1` has `1 ≤ cantorHeightPoly P`. -/
theorem one_le_cantorHeightPoly {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) :
    1 ≤ cantorHeightPoly P := by
  have hP : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hk : 1 ≤ cantorK P := cantorK_pos hP
  rw [cantorHeightPoly_def]
  omega

/-- The degree of any integer polynomial is at most `cantorHeightPoly P`. -/
theorem natDegree_le_cantorHeightPoly (P : ℤ[X]) : P.natDegree ≤ cantorHeightPoly P := by
  rw [cantorHeightPoly_def]
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hk : 1 ≤ cantorK P := cantorK_pos hP
    omega

/-- For any integer polynomial `P`, `cantorK P ≤ cantorHeightPoly P + 1`. -/
theorem cantorK_le_cantorHeightPoly_add_one (P : ℤ[X]) :
    cantorK P ≤ cantorHeightPoly P + 1 := by
  rw [cantorHeightPoly_def]
  omega

/-- For any integer polynomial `P` of degree at least `1`, `cantorK P ≤ cantorHeightPoly P`. -/
theorem cantorK_le_cantorHeightPoly {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) :
    cantorK P ≤ cantorHeightPoly P := by
  rw [cantorHeightPoly_def]
  omega

@[simp]
theorem cantorHeightPoly_zero : cantorHeightPoly 0 = 0 := by
  simp [cantorHeightPoly_def]

@[simp]
theorem cantorHeightPoly_neg (P : ℤ[X]) : cantorHeightPoly (-P) = cantorHeightPoly P := by
  simp [cantorHeightPoly_def]

@[simp]
theorem cantorHeightPoly_comp_neg_X (P : ℤ[X]) :
    cantorHeightPoly (P.comp (-X)) = cantorHeightPoly P := by
  simp [cantorHeightPoly_def, natDegree_comp_neg_X]

end PolyHeight

section RealHeight

/-- Cantor's height of a real number `x`, defined as `cantorHeightPoly (primitiveMinpoly x)` when
`x` is algebraic over `ℚ` and `0` otherwise. -/
noncomputable def cantorHeight (x : ℝ) : ℕ :=
  @ite ℕ (IsAlgebraic ℚ x) (Classical.propDecidable _)
    (cantorHeightPoly (TauCeti.primitiveMinpoly x)) 0

/-- Unfolding lemma for `cantorHeight`. -/
theorem cantorHeight_def (x : ℝ) :
    cantorHeight x =
      @ite ℕ (IsAlgebraic ℚ x) (Classical.propDecidable _)
        (cantorHeightPoly (TauCeti.primitiveMinpoly x)) 0 := by
  rfl

/-- Transcendental real numbers have `cantorHeight` equal to the junk value `0`. -/
@[simp]
theorem cantorHeight_of_not_isAlgebraic {x : ℝ} (hx : ¬IsAlgebraic ℚ x) :
    cantorHeight x = 0 := by
  rw [cantorHeight_def, ite_eq_right (fun h ↦ absurd h hx)]

/-- For an algebraic real number `x`, `cantorHeight x` is the Cantor height of its primitive
minimal polynomial `TauCeti.primitiveMinpoly x`. -/
@[simp]
theorem cantorHeight_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
    cantorHeight x = cantorHeightPoly (TauCeti.primitiveMinpoly x) := by
  rw [cantorHeight_def, ite_eq_left hx]

/-- Every real algebraic number has `1 ≤ cantorHeight x`. -/
theorem one_le_cantorHeight_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
    1 ≤ cantorHeight x := by
  rw [cantorHeight_of_isAlgebraic hx]
  refine one_le_cantorHeightPoly ?_
  rw [TauCeti.natDegree_primitiveMinpoly]
  exact minpoly.natDegree_pos hx.isIntegral

/-- The primitive minimal polynomial of `-x` is `(-1) ^ deg(F_x) * F_x(-X)`. -/
theorem primitiveMinpoly_neg {F : Type*} [DivisionRing F] [CharZero F] (x : F) :
    TauCeti.primitiveMinpoly (-x) =
      (-1) ^ (TauCeti.primitiveMinpoly x).natDegree * (TauCeti.primitiveMinpoly x).comp (-X) := by
  by_cases hx : IsAlgebraic ℚ x
  · set P := TauCeti.primitiveMinpoly x
    set Q : ℤ[X] := (-1) ^ P.natDegree * P.comp (-X)
    have hP_irr : Irreducible P := TauCeti.irreducible_primitiveMinpoly hx
    have hcomp_irr : Irreducible (P.comp (-X)) := by
      rw [show P.comp (-X) = (Polynomial.algEquivAevalNegX : ℤ[X] ≃ₐ[ℤ] ℤ[X]) P from rfl]
      exact (MulEquiv.irreducible_iff _).mpr hP_irr
    have hQ_irr : Irreducible Q := by
      rcases Nat.even_or_odd P.natDegree with he | ho
      · simpa [Q, he.neg_one_pow] using hcomp_irr
      · have hass : Associated (P.comp (-X)) Q := ⟨-1, by simp [Q, ho.neg_one_pow]⟩
        exact hass.irreducible hcomp_irr
    have hQ_lc : 0 < Q.leadingCoeff := by
      have hlc : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos x
      rcases Nat.even_or_odd P.natDegree with he | ho
      · simpa [Q, he.neg_one_pow] using hlc
      · simpa [Q, ho.neg_one_pow] using hlc
    have hQ_eval : Polynomial.aeval (-x) Q = 0 := by
      have hcomp_eval : Polynomial.aeval (-x) (P.comp (-X)) = 0 := by
        rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, neg_neg]
        exact TauCeti.aeval_primitiveMinpoly hx
      simp [Q, hcomp_eval]
    exact TauCeti.primitiveMinpoly_eq_of_irreducible hQ_irr hQ_lc hQ_eval
  · have hnx : ¬IsAlgebraic ℚ (-x) := fun h ↦ hx (by simpa using h.isIntegral.neg.isAlgebraic)
    rw [TauCeti.primitiveMinpoly_of_not_isAlgebraic hnx,
      TauCeti.primitiveMinpoly_of_not_isAlgebraic hx]
    simp

/-- Evaluating `primitiveMinpoly x` at `-X` gives `(-1) ^ deg(F_x) * primitiveMinpoly (-x)`. -/
theorem primitiveMinpoly_comp_neg_X {F : Type*} [DivisionRing F] [CharZero F] (x : F) :
    (TauCeti.primitiveMinpoly x).comp (-X) =
      (-1) ^ (TauCeti.primitiveMinpoly x).natDegree * TauCeti.primitiveMinpoly (-x) := by
  rw [primitiveMinpoly_neg, ← mul_assoc, ← mul_pow]
  simp

@[simp]
theorem cantorHeight_neg (x : ℝ) : cantorHeight (-x) = cantorHeight x := by
  by_cases hx : IsAlgebraic ℚ x
  · have hnx : IsAlgebraic ℚ (-x) := hx.isIntegral.neg.isAlgebraic
    rw [cantorHeight_of_isAlgebraic hnx, cantorHeight_of_isAlgebraic hx, primitiveMinpoly_neg]
    rcases Nat.even_or_odd (TauCeti.primitiveMinpoly x).natDegree with he | ho
    · rw [he.neg_one_pow, one_mul, cantorHeightPoly_comp_neg_X]
    · rw [ho.neg_one_pow, neg_one_mul, cantorHeightPoly_neg, cantorHeightPoly_comp_neg_X]
  · have hnx : ¬IsAlgebraic ℚ (-x) := fun h ↦ hx (by simpa using h.isIntegral.neg.isAlgebraic)
    rw [cantorHeight_of_not_isAlgebraic hnx, cantorHeight_of_not_isAlgebraic hx]

/-- The Cantor height of a rational number `q` equals `|q.num| + q.den`. -/
theorem cantorHeight_ratCast (q : ℚ) : cantorHeight (q : ℝ) = q.num.natAbs + q.den := by
  have hq : IsAlgebraic ℚ (q : ℝ) := (isIntegral_algebraMap (x := q)).isAlgebraic
  rw [cantorHeight_of_isAlgebraic hq, cantorHeightPoly_def, TauCeti.primitiveMinpoly_ratCast]
  set p : ℤ[X] := C (q.den : ℤ) * X - C q.num
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have hdeg : p.natDegree = 1 := by
    rw [show p = C (q.den : ℤ) * X + C (-q.num) by simp [p, sub_eq_add_neg]]
    exact natDegree_linear hden
  have hc0 : p.coeff 0 = -q.num := by simp [p]
  have hc1 : p.coeff 1 = q.den := by
    simp only [p, coeff_sub, coeff_C_mul_X, coeff_C]
    norm_num
  rw [cantorK_def, hdeg, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1,
    Int.natAbs_neg, Int.natAbs_natCast]
  omega

@[simp]
theorem cantorHeight_zero : cantorHeight 0 = 1 := by
  simpa using cantorHeight_ratCast 0

@[simp]
theorem cantorHeight_one : cantorHeight 1 = 2 := by
  simpa using cantorHeight_ratCast 1

/-- The Cantor height of `-1` is `2`. -/
theorem cantorHeight_neg_one : cantorHeight (-1) = 2 := by
  simp

/-- For an algebraic real number `x`, TauCeti's naive height is bounded above by `cantorHeight x`.
(This requires algebraicity since transcendental reals have `naiveHeight x = 1` and
`cantorHeight x = 0`.) -/
theorem naiveHeight_le_cantorHeight {x : ℝ} (hx : IsAlgebraic ℚ x) :
    TauCeti.naiveHeight x ≤ (cantorHeight x : ℝ) := by
  rw [TauCeti.naiveHeight_def, cantorHeight_of_isAlgebraic hx]
  refine (Polynomial.supNorm_le_l1Norm _).trans ?_
  rw [← cantorK_cast_eq_l1Norm]
  exact_mod_cast cantorK_le_cantorHeightPoly <| by
    rw [TauCeti.natDegree_primitiveMinpoly]
    exact minpoly.natDegree_pos hx.isIntegral

end RealHeight

section Counting

/-- The set of primitive irreducible integer polynomials of degree `k` and Cantor height `n`
with positive leading coefficient (Eq. (1)). -/
def cantorPolySet (n k : ℕ) : Set ℤ[X] :=
  {P | P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ Irreducible P ∧
    P.natDegree = k ∧ cantorHeightPoly P = n}

/-- Unfolding lemma for `cantorPolySet`. -/
theorem cantorPolySet_def (n k : ℕ) :
    cantorPolySet n k =
      {P | P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ Irreducible P ∧
        P.natDegree = k ∧ cantorHeightPoly P = n} := by
  rfl

/-- Membership characterization for `cantorPolySet`. -/
@[simp]
theorem mem_cantorPolySet {n k : ℕ} {P : ℤ[X]} :
    P ∈ cantorPolySet n k ↔
      P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ Irreducible P ∧
        P.natDegree = k ∧ cantorHeightPoly P = n := by
  rfl

/-- The set of real algebraic numbers of Cantor height `n` and degree `k` over `ℚ`. -/
def cantorRealDegreeSet (n k : ℕ) : Set ℝ :=
  {x | IsAlgebraic ℚ x ∧ cantorHeight x = n ∧ (minpoly ℚ x).natDegree = k}

/-- Unfolding lemma for `cantorRealDegreeSet`. -/
theorem cantorRealDegreeSet_def (n k : ℕ) :
    cantorRealDegreeSet n k =
      {x | IsAlgebraic ℚ x ∧ cantorHeight x = n ∧ (minpoly ℚ x).natDegree = k} := by
  rfl

/-- Membership characterization for `cantorRealDegreeSet`. -/
@[simp]
theorem mem_cantorRealDegreeSet {n k : ℕ} {x : ℝ} :
    x ∈ cantorRealDegreeSet n k ↔
      IsAlgebraic ℚ x ∧ cantorHeight x = n ∧ (minpoly ℚ x).natDegree = k := by
  rfl

/-- The set of all real algebraic numbers of Cantor height `n`. -/
def cantorRealSet (n : ℕ) : Set ℝ :=
  {x | IsAlgebraic ℚ x ∧ cantorHeight x = n}

/-- Unfolding lemma for `cantorRealSet`. -/
theorem cantorRealSet_def (n : ℕ) :
    cantorRealSet n = {x | IsAlgebraic ℚ x ∧ cantorHeight x = n} := by
  rfl

/-- Membership characterization for `cantorRealSet`. -/
@[simp]
theorem mem_cantorRealSet {n : ℕ} {x : ℝ} :
    x ∈ cantorRealSet n ↔ IsAlgebraic ℚ x ∧ cantorHeight x = n := by
  rfl

/-- The count `Φ(n, k)` of real algebraic numbers of Cantor height `n` and degree `k`. -/
noncomputable def phiCount (n k : ℕ) : ℕ :=
  (cantorRealDegreeSet n k).ncard

/-- Unfolding lemma for `phiCount`. -/
theorem phiCount_def (n k : ℕ) : phiCount n k = (cantorRealDegreeSet n k).ncard := by rfl

/-- The total count `Φ(n)` of real algebraic numbers of Cantor height `n`. -/
noncomputable def phiTotal (n : ℕ) : ℕ :=
  (cantorRealSet n).ncard

/-- Unfolding lemma for `phiTotal`. -/
theorem phiTotal_def (n : ℕ) : phiTotal n = (cantorRealSet n).ncard := by rfl

/-- For each `(n, k)`, there are only finitely many integer polynomials in `cantorPolySet n k`. -/
theorem finite_cantorPolySet (n k : ℕ) : (cantorPolySet n k).Finite := by
  refine (TauCeti.Polynomial.finite_setOf_natDegree_le_abs_intCoeff_le k (n + 1)).subset ?_
  intro P hP
  rw [mem_cantorPolySet] at hP
  refine ⟨hP.2.2.2.1.le, fun i ↦ ?_⟩
  have hi : (P.coeff i).natAbs ≤ n + 1 :=
    (natAbs_coeff_le_cantorK P i).trans
      ((cantorK_le_cantorHeightPoly_add_one P).trans (by rw [hP.2.2.2.2]))
  rw [← Int.natCast_natAbs]
  exact_mod_cast hi

/-- The real algebraic numbers of height `n` and degree `k` are precisely the real roots of the
polynomials in `cantorPolySet n k`. -/
theorem cantorRealDegreeSet_eq_biUnion_roots (n k : ℕ) :
    cantorRealDegreeSet n k =
      ⋃ P ∈ cantorPolySet n k, ((P.map (Int.castRingHom ℝ)).roots.toFinset : Set ℝ) := by
  ext x
  simp only [mem_cantorRealDegreeSet, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset,
    mem_cantorPolySet, exists_prop]
  constructor
  · rintro ⟨hx, hxn, hxk⟩
    refine ⟨TauCeti.primitiveMinpoly x, ⟨TauCeti.isPrimitive_primitiveMinpoly x,
      TauCeti.leadingCoeff_primitiveMinpoly_pos x, TauCeti.irreducible_primitiveMinpoly hx, ?_, ?_⟩,
      ?_⟩
    · rw [TauCeti.natDegree_primitiveMinpoly, hxk]
    · rwa [← cantorHeight_of_isAlgebraic hx]
    · rw [Polynomial.mem_roots
        ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr
          (TauCeti.primitiveMinpoly_ne_zero x)),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
      exact TauCeti.aeval_primitiveMinpoly hx
  · rintro ⟨P, ⟨_, hlc, hirr, hdeg, hht⟩, hroot⟩
    have hP0 : P ≠ 0 := hirr.ne_zero
    have hmap0 : P.map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP0
    rw [Polynomial.mem_roots hmap0, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← algebraMap_int_eq, ← Polynomial.aeval_def] at hroot
    have hx : IsAlgebraic ℚ x := ⟨P.map (Int.castRingHom ℚ),
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP0,
      by rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, hroot]⟩
    have hmin : TauCeti.primitiveMinpoly x = P :=
      TauCeti.primitiveMinpoly_eq_of_irreducible hirr hlc hroot
    refine ⟨hx, ?_, ?_⟩
    · rw [cantorHeight_of_isAlgebraic hx, hmin, hht]
    · rw [← TauCeti.natDegree_primitiveMinpoly, hmin, hdeg]

/-- For each `(n, k)`, there are only finitely many real algebraic numbers of height `n` and
degree `k`. -/
theorem finite_cantorRealDegreeSet (n k : ℕ) : (cantorRealDegreeSet n k).Finite := by
  rw [cantorRealDegreeSet_eq_biUnion_roots]
  exact (finite_cantorPolySet n k).biUnion fun _ _ ↦ Finset.finite_toSet _

/-- Decomposes `cantorRealSet n` into the disjoint union of `cantorRealDegreeSet n k` over
`k ∈ Finset.Icc 1 n`. -/
theorem cantorRealSet_eq_biUnion (n : ℕ) :
    cantorRealSet n = ⋃ k ∈ Finset.Icc 1 n, cantorRealDegreeSet n k := by
  ext x
  simp only [mem_cantorRealSet, Set.mem_iUnion, Finset.mem_Icc, mem_cantorRealDegreeSet,
    exists_prop]
  constructor
  · rintro ⟨hx, hxn⟩
    refine ⟨(minpoly ℚ x).natDegree, ⟨minpoly.natDegree_pos hx.isIntegral, ?_⟩, hx, hxn, rfl⟩
    rw [← hxn, cantorHeight_of_isAlgebraic hx, ← TauCeti.natDegree_primitiveMinpoly]
    exact natDegree_le_cantorHeightPoly _
  · rintro ⟨k, _, hx, hxn, _⟩
    exact ⟨hx, hxn⟩

/-- For each Cantor height `n`, the real algebraic numbers of height `n` form a finite set. -/
theorem finite_cantorRealSet (n : ℕ) : (cantorRealSet n).Finite := by
  rw [cantorRealSet_eq_biUnion]
  exact (Finset.Icc 1 n).finite_toSet.biUnion fun k _ ↦ finite_cantorRealDegreeSet n k

/-- There are no real algebraic numbers of degree `0`, so `Φ(n, 0) = 0`. -/
@[simp]
theorem phiCount_eq_zero_of_zero (n : ℕ) : phiCount n 0 = 0 := by
  rw [phiCount_def]
  have hempty : cantorRealDegreeSet n 0 = ∅ := by
    ext x
    simp only [mem_cantorRealDegreeSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx _ hdeg
    exact (minpoly.natDegree_pos hx.isIntegral).ne' hdeg
  rw [hempty, Set.ncard_empty]

/-- There are no real algebraic numbers of height `0`, so `Φ(0, k) = 0`. -/
@[simp]
theorem phiCount_zero_left (k : ℕ) : phiCount 0 k = 0 := by
  rw [phiCount_def]
  have hempty : cantorRealDegreeSet 0 k = ∅ := by
    ext x
    simp only [mem_cantorRealDegreeSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hht _
    have hpos := one_le_cantorHeight_of_isAlgebraic hx
    omega
  rw [hempty, Set.ncard_empty]

/-- If `n < k`, there are no real algebraic numbers of height `n` and degree `k`, so
`Φ(n, k) = 0`. -/
theorem phiCount_eq_zero_of_lt {n k : ℕ} (h : n < k) : phiCount n k = 0 := by
  rw [phiCount_def]
  have hempty : cantorRealDegreeSet n k = ∅ := by
    ext x
    simp only [mem_cantorRealDegreeSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hht hdeg
    have hle : k ≤ n := by
      rw [← hdeg, ← hht, cantorHeight_of_isAlgebraic hx, ← TauCeti.natDegree_primitiveMinpoly]
      exact natDegree_le_cantorHeightPoly _
    omega
  rw [hempty, Set.ncard_empty]

@[simp]
theorem phiTotal_zero : phiTotal 0 = 0 := by
  rw [phiTotal_def]
  have hempty : cantorRealSet 0 = ∅ := by
    ext x
    simp only [mem_cantorRealSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hht
    have hpos := one_le_cantorHeight_of_isAlgebraic hx
    omega
  rw [hempty, Set.ncard_empty]

/-- The total number of real algebraic numbers of height `n` is `Φ(n) = ∑_{k=1}^n Φ(n, k)`
(Section 1). -/
theorem phiTotal_eq_sum_phiCount (n : ℕ) :
    phiTotal n = ∑ k ∈ Finset.Icc 1 n, phiCount n k := by
  classical
  rw [phiTotal_def, cantorRealSet_eq_biUnion]
  have hfin : ∀ k ∈ (Finset.Icc 1 n : Set ℕ), (cantorRealDegreeSet n k).Finite :=
    fun k _ ↦ finite_cantorRealDegreeSet n k
  have hdisj : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint (cantorRealDegreeSet n) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rw [mem_cantorRealDegreeSet] at hxi hxj
    exact hij (hxi.2.2.symm.trans hxj.2.2)
  have hEq : (⋃ k ∈ Finset.Icc 1 n, cantorRealDegreeSet n k) =
      ⋃ k ∈ (Finset.Icc 1 n : Set ℕ), cantorRealDegreeSet n k := rfl
  rw [hEq, Set.Finite.ncard_biUnion (Finset.finite_toSet (Finset.Icc 1 n)) hfin hdisj,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _)]
  simp [phiCount_def]

/-- Sets of real algebraic numbers of distinct Cantor heights are disjoint. -/
theorem cantorRealSet_disjoint_of_ne {m n : ℕ} (h : m ≠ n) :
    Disjoint (cantorRealSet m) (cantorRealSet n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rw [mem_cantorRealSet] at hxm hxn
  exact h (hxm.2.symm.trans hxn.2)

/-- The union of `cantorRealSet n` over all `n : ℕ` is the set of all real algebraic numbers. -/
theorem iUnion_cantorRealSet_eq :
    (⋃ n : ℕ, cantorRealSet n) = {x : ℝ | IsAlgebraic ℚ x} := by
  ext x
  simp only [Set.mem_iUnion, mem_cantorRealSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨cantorHeight x, hx, rfl⟩⟩

/-- **Cantor's countability theorem**: the set of real algebraic numbers is countable. -/
theorem countable_real_algebraic : {x : ℝ | IsAlgebraic ℚ x}.Countable := by
  rw [← iUnion_cantorRealSet_eq]
  exact Set.countable_iUnion fun n ↦ (finite_cantorRealSet n).countable

/-- The set of real algebraic numbers is infinite. -/
theorem infinite_real_algebraic : {x : ℝ | IsAlgebraic ℚ x}.Infinite :=
  Set.infinite_of_injective_forall_mem Nat.cast_injective fun n ↦ isAlgebraic_natCast n

/-- **Cantor's height-degree enumeration**: there is a bijection `ℕ ≃ {x : ℝ // IsAlgebraic ℚ x}`
that orders real algebraic numbers nondecreasingly by Cantor height `cantorHeight`, and by degree
`(minpoly ℚ ·).natDegree` within each height level. -/
theorem exists_cantor_height_bijection :
    ∃ f : ℕ ≃ {x : ℝ // IsAlgebraic ℚ x}, ∀ i j : ℕ, i ≤ j →
      cantorHeight (f i : ℝ) < cantorHeight (f j : ℝ) ∨
        (cantorHeight (f i : ℝ) = cantorHeight (f j : ℝ) ∧
          (minpoly ℚ (f i : ℝ)).natDegree ≤ (minpoly ℚ (f j : ℝ)).natDegree) := by
  classical
  let A := {x : ℝ // IsAlgebraic ℚ x}
  let key : A → ℕ ×ₗ ℕ ×ₗ ℝ := fun x ↦
    toLex (cantorHeight (x : ℝ), toLex ((minpoly ℚ (x : ℝ)).natDegree, (x : ℝ)))
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    have hx : (x : ℝ) = (y : ℝ) := by
      have h1 := congrArg (fun p : ℕ ×ₗ ℕ ×ₗ ℝ ↦ (ofLex (ofLex p).2).2) hxy
      simpa [key] using h1
    exact Subtype.ext hx
  let U : ℕ → Finset ℝ := fun N ↦
    (Finset.range (N + 1)).biUnion fun n ↦ (finite_cantorRealSet n).toFinset
  have hmemU : ∀ (x : A) {N : ℕ}, cantorHeight (x : ℝ) ≤ N → (x : ℝ) ∈ U N := by
    intro x N hxN
    rw [Finset.mem_biUnion]
    refine ⟨cantorHeight (x : ℝ), Finset.mem_range.mpr (Nat.lt_succ_of_le hxN), ?_⟩
    rw [Set.Finite.mem_toFinset, mem_cantorRealSet]
    exact ⟨x.2, rfl⟩
  let predFinset : A → Finset ℝ := fun x ↦
    (U (cantorHeight (x : ℝ))).filter fun y ↦
      ∃ hy : IsAlgebraic ℚ y, key ⟨y, hy⟩ < key x
  have hmem_pred : ∀ (x : A) (y : ℝ),
      y ∈ predFinset x ↔ ∃ hy : IsAlgebraic ℚ y, key ⟨y, hy⟩ < key x := by
    intro x y
    rw [Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun ⟨hy, hlt⟩ ↦ ?_⟩
    have hle : cantorHeight y ≤ cantorHeight (x : ℝ) := by
      rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
    exact ⟨hmemU ⟨y, hy⟩ hle, ⟨hy, hlt⟩⟩
  let rank : A → ℕ := fun x ↦ (predFinset x).card
  have hrank_strict : ∀ {x z : A}, key x < key z → rank x < rank z := by
    intro x z hxz
    refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hy_alg, hyx⟩ := (hmem_pred x y).mp hy
      exact (hmem_pred z y).mpr ⟨hy_alg, hyx.trans hxz⟩
    · have hzx : (x : ℝ) ∈ predFinset z := (hmem_pred z (x : ℝ)).mpr ⟨x.2, hxz⟩
      obtain ⟨_, hxx⟩ := (hmem_pred x (x : ℝ)).mp (hsub hzx)
      exact lt_irrefl _ hxx
  have hrank_inj : Function.Injective rank := by
    intro x z hxz
    rcases lt_trichotomy (key x) (key z) with hlt | heq | hgt
    · exact absurd hxz (hrank_strict hlt).ne
    · exact hkey_inj heq
    · exact absurd hxz (hrank_strict hgt).ne'
  have hrank_surj : Function.Surjective rank := by
    intro n
    have hinf : Infinite A := Set.infinite_coe_iff.mpr infinite_real_algebraic
    have hrange_inf : (Set.range rank).Infinite := Set.infinite_range_of_injective hrank_inj
    obtain ⟨m, hm_mem, hm_gt⟩ := hrange_inf.exists_gt n
    obtain ⟨z, rfl⟩ := hm_mem
    let T : Finset ℝ := (U (cantorHeight (z : ℝ))).filter fun y ↦
      ∃ hy : IsAlgebraic ℚ y, key ⟨y, hy⟩ ≤ key z ∧ n ≤ rank ⟨y, hy⟩
    have hzT : (z : ℝ) ∈ T := by
      rw [Finset.mem_filter]
      exact ⟨hmemU z le_rfl, ⟨z.2, le_rfl, hm_gt.le⟩⟩
    obtain ⟨x₀, hx₀T, hx₀_min⟩ := T.exists_min_image
      (fun y ↦ if hy : IsAlgebraic ℚ y then rank ⟨y, hy⟩ else 0) ⟨(z : ℝ), hzT⟩
    rw [Finset.mem_filter] at hx₀T
    obtain ⟨hx₀_alg, hxz, hnx₀⟩ := hx₀T.2
    let x : A := ⟨x₀, hx₀_alg⟩
    refine ⟨x, le_antisymm ?_ hnx₀⟩
    have hmaps : ∀ y ∈ predFinset x, (if hy : IsAlgebraic ℚ y then rank ⟨y, hy⟩ else 0) ∈
        Finset.range n := by
      intro y hy
      obtain ⟨hy_alg, hyx⟩ := (hmem_pred x y).mp hy
      rw [dite_eq_left hy_alg, Finset.mem_range]
      by_contra! hny
      have hyz : key ⟨y, hy_alg⟩ ≤ key z := hyx.le.trans hxz
      have hy_ht : cantorHeight y ≤ cantorHeight (z : ℝ) := by
        rcases Prod.Lex.le_iff.mp hyz with h1 | ⟨h1, _⟩
        · exact h1.le
        · exact h1.le
      have hyT : y ∈ T := by
        rw [Finset.mem_filter]
        exact ⟨hmemU ⟨y, hy_alg⟩ hy_ht, ⟨hy_alg, hyz, hny⟩⟩
      have hmin := hx₀_min y hyT
      rw [dite_eq_left hy_alg, dite_eq_left hx₀_alg] at hmin
      exact (hrank_strict hyx).not_ge hmin
    have hinj_on : Set.InjOn (fun y ↦ if hy : IsAlgebraic ℚ y then rank ⟨y, hy⟩ else 0)
        (predFinset x) := by
      intro y₁ hy₁ y₂ hy₂ heq
      obtain ⟨h1, _⟩ := (hmem_pred x y₁).mp hy₁
      obtain ⟨h2, _⟩ := (hmem_pred x y₂).mp hy₂
      dsimp only at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      exact congrArg Subtype.val (hrank_inj heq)
    calc rank x = (predFinset x).card := rfl
      _ ≤ (Finset.range n).card := Finset.card_le_card_of_injOn _ hmaps hinj_on
      _ = n := Finset.card_range n
  let e : A ≃ ℕ := Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩
  refine ⟨e.symm, fun i j hij ↦ ?_⟩
  have hkey_le : key (e.symm i) ≤ key (e.symm j) := by
    by_contra! hlt
    have hlt_rank := hrank_strict hlt
    have hi : rank (e.symm i) = i := e.apply_symm_apply i
    have hj : rank (e.symm j) = j := e.apply_symm_apply j
    omega
  rcases Prod.Lex.le_iff.mp hkey_le with hht | ⟨hht, hrest⟩
  · exact Or.inl hht
  · refine Or.inr ⟨hht, ?_⟩
    rcases Prod.Lex.le_iff.mp hrest with hdeg | ⟨hdeg, _⟩
    · exact hdeg.le
    · exact hdeg.le

end Counting

end Papers.arxiv_2307_10645
