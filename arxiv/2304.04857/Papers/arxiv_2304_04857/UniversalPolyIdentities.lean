module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2304_04857.MasterEquationsAndAdjoint

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Commutator Polynomial Evaluation and Generating Series Identities

This module provides the bivariate commutative-polynomial algebra encoding matrix commutator powers
`(adL M)^[u] B * M^v` via `polyEvalMat` and establishes the exact generating-function coefficient
identities `firstMaster_poly_identity` and `secondMaster_poly_identity` needed for the master
equations of the universal Poisson gauge model.

## Main declarations

* `Papers.«arxiv-2304.04857».adL`: The right-minus-left commutator map $X \mapsto X M - M X$.
* `Papers.«arxiv-2304.04857».polyEvalMat`: The $\mathbb{Q}$-linear evaluation sending $X_0^p X_1^q$
  to $M^p B M^q$.
* `Papers.«arxiv-2304.04857».homogSumPoly`: The symmetric homogeneous polynomial
  $\sum_{p=0}^{n-1} a^{n-1-p} b^p$.
* `Papers.«arxiv-2304.04857».firstMaster_poly_identity` and
  `Papers.«arxiv-2304.04857».secondMaster_poly_identity`: Formal power series coefficient identities
  backing the universal first and second master equations (1.12).

## Source correspondence

* Section 1, Eq. (1.12) (lines 203–210): algebraic degree-by-degree identities
  used in `UniversalModel.lean`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open scoped BigOperators Matrix Nat

section PolynomialCommutatorAlgebra

variable {d : ℕ}

/-- The commutator endomorphism $X \mapsto X M - M X$ on matrices. -/
def adL (M X : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  X * M - M * X

lemma adL_def (M X : Matrix (Fin d) (Fin d) ℝ) :
    adL M X = X * M - M * X := by
  rw [adL]

private lemma adjBasisMatrix_mul_adjMatrix_sub (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (j : Fin d) :
    adL (adjMatrix sc A) (adjBasisMatrix sc j) =
      ∑ i : Fin d, adjMatrix sc A j i • adjBasisMatrix sc i := by
  ext a b
  simp only [adL_def, Matrix.sub_apply, Matrix.mul_apply, adjBasisMatrix_apply, adjMatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ l : Fin d, sc.f j a l * ∑ t : Fin d, sc.f t l b * A t) -
        (∑ l : Fin d, (∑ t : Fin d, sc.f t a l * A t) * sc.f j l b)
      = ∑ t : Fin d, A t * ∑ l : Fin d, (sc.f j a l * sc.f t l b - sc.f t a l * sc.f j l b) :=
        by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun l t ↦ sc.f t a l * A t * sc.f j l b), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ t : Fin d, A t * ∑ i : Fin d, sc.f t j i * sc.f i a b := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        have hjac := sc.jacobi j t a b
        have hdiff :
            (∑ l : Fin d, (sc.f j a l * sc.f t l b - sc.f t a l * sc.f j l b)) -
              (∑ l : Fin d, sc.f t j l * sc.f l a b) =
            ∑ l : Fin d,
              (sc.f t l b * sc.f j a l + sc.f j l b * sc.f a t l +
                sc.f a l b * sc.f t j l) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sc.skew a t l, sc.skew a l b]
          ring
        linarith
    _ = ∑ i : Fin d, (∑ t : Fin d, sc.f t j i * A t) * sc.f i a b := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ by ring

lemma sum_adjMatrix_pow_smul_adjBasisMatrix (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (u : ℕ) (j : Fin d) :
    (∑ i : Fin d, ((adjMatrix sc A) ^ u) j i • adjBasisMatrix sc i) =
      (adL (adjMatrix sc A))^[u] (adjBasisMatrix sc j) := by
  induction u with
  | zero =>
    simp [Matrix.one_apply]
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    have hmul :
        (∑ i : Fin d, ((adjMatrix sc A) ^ (u + 1)) j i • adjBasisMatrix sc i) =
          ∑ s : Fin d, ((adjMatrix sc A) ^ u) j s •
            (∑ i : Fin d, adjMatrix sc A s i • adjBasisMatrix sc i) := by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    rw [hmul]
    simp_rw [← adjBasisMatrix_mul_adjMatrix_sub sc A]
    have had :
        (∑ s : Fin d, ((adjMatrix sc A) ^ u) j s • adL (adjMatrix sc A) (adjBasisMatrix sc s)) =
          adL (adjMatrix sc A)
            (∑ s : Fin d, ((adjMatrix sc A) ^ u) j s • adjBasisMatrix sc s) := by
      simp only [adL_def, smul_sub, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, ← Finset.sum_sub_distrib]
    rw [had, ih]

private lemma adjMatrix_mul_adjBasisMatrix_entry (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (i j a : Fin d) :
    (adjMatrix sc A * adjBasisMatrix sc i) j a =
      -(adL (adjMatrix sc A) (adjBasisMatrix sc j) i a) := by
  simp only [adL_def, Matrix.sub_apply, Matrix.mul_apply, adjMatrix_apply, adjBasisMatrix_apply]
  calc
    ∑ r : Fin d, (∑ t : Fin d, sc.f t j r * A t) * sc.f i r a
      = ∑ t : Fin d, A t * ∑ r : Fin d, sc.f t j r * sc.f i r a := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ t : Fin d, A t * ∑ r : Fin d, (sc.f t i r * sc.f j r a - sc.f j i r * sc.f t r a) :=
        by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        have hjac := sc.jacobi j t i a
        have hdiff :
            (∑ r : Fin d, sc.f t j r * sc.f i r a) -
              (∑ r : Fin d, (sc.f t i r * sc.f j r a - sc.f j i r * sc.f t r a)) =
            ∑ r : Fin d,
              (sc.f t r a * sc.f j i r + sc.f j r a * sc.f i t r +
                sc.f i r a * sc.f t j r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sc.skew i t r]
          ring
        linarith
    _ = -(∑ r : Fin d, sc.f j i r * ∑ t : Fin d, sc.f t r a * A t -
          ∑ r : Fin d, (∑ t : Fin d, sc.f t i r * A t) * sc.f j r a) := by
        conv_lhs =>
          simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun t r ↦ A t * (sc.f t i r * sc.f j r a))]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun t r ↦ A t * (sc.f j i r * sc.f t r a))]
        have h1 :
            (∑ r : Fin d, sc.f j i r * ∑ t : Fin d, sc.f t r a * A t) =
              ∑ r : Fin d, ∑ t : Fin d, A t * (sc.f j i r * sc.f t r a) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
        have h2 :
            (∑ r : Fin d, (∑ t : Fin d, sc.f t i r * A t) * sc.f j r a) =
              ∑ r : Fin d, ∑ t : Fin d, A t * (sc.f t i r * sc.f j r a) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
        rw [h1, h2]
        ring

lemma adjMatrix_pow_mul_adjBasisMatrix_mul_pow (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (u v : ℕ) (i j a : Fin d) :
    ((adjMatrix sc A) ^ u * adjBasisMatrix sc i * (adjMatrix sc A) ^ v) j a =
      -(((adL (adjMatrix sc A))^[u] (adjBasisMatrix sc j) * (adjMatrix sc A) ^ v) i a) := by
  have hleft :
      ∀ (u' : ℕ) (j' a' : Fin d),
        ((adjMatrix sc A) ^ u' * adjBasisMatrix sc i) j' a' =
          -((adL (adjMatrix sc A))^[u'] (adjBasisMatrix sc j') i a') := by
    intro u'
    induction u' with
    | zero =>
      intro j' a'
      simp only [pow_zero, Matrix.one_mul, Function.iterate_zero, id_eq, adjBasisMatrix_apply]
      rw [sc.skew i j' a']
    | succ u' _ =>
      intro j' a'
      rw [pow_succ, Matrix.mul_assoc]
      have hmul :
          ((adjMatrix sc A) ^ u' * (adjMatrix sc A * adjBasisMatrix sc i)) j' a' =
            ∑ s : Fin d,
              ((adjMatrix sc A) ^ u') j' s * (adjMatrix sc A * adjBasisMatrix sc i) s a' :=
        Matrix.mul_apply
      rw [hmul]
      simp_rw [adjMatrix_mul_adjBasisMatrix_entry sc A i _ a']
      have hsum :
          (∑ s : Fin d, ((adjMatrix sc A) ^ u') j' s *
              -(adL (adjMatrix sc A) (adjBasisMatrix sc s) i a')) =
            -((adL (adjMatrix sc A)
              (∑ s : Fin d, ((adjMatrix sc A) ^ u') j' s • adjBasisMatrix sc s)) i a') := by
        simp only [adL_def, mul_neg, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_neg_distrib]
        congr 1
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsum, sum_adjMatrix_pow_smul_adjBasisMatrix, Function.iterate_succ_apply']
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hleft u j b]
  ring

private noncomputable def matMulLeftQ (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℚ] Matrix (Fin d) (Fin d) ℝ where
  toFun X := M * X
  map_add' X Y := mul_add M X Y
  map_smul' q X := by
    change M * ((q : ℝ) • X) = (q : ℝ) • (M * X)
    exact Matrix.mul_smul M (q : ℝ) X

private noncomputable def matMulRightQ (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℚ] Matrix (Fin d) (Fin d) ℝ where
  toFun X := X * M
  map_add' X Y := add_mul X Y M
  map_smul' q X := by
    change ((q : ℝ) • X) * M = (q : ℝ) • (X * M)
    exact Matrix.smul_mul (q : ℝ) X M

/-- The $\mathbb{Q}$-linear evaluation map `MvPolynomial (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin d) (Fin d) ℝ`
sending monomials $X_0^p X_1^q$ to $M^p B M^q$. -/
noncomputable def polyEvalMat (M B : Matrix (Fin d) (Fin d) ℝ) :
    MvPolynomial (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin d) (Fin d) ℝ where
  toFun P := (AddMonoidAlgebra.coeff P).sum fun m c ↦ (c : ℝ) • (M ^ (m 0) * B * M ^ (m 1))
  map_add' P Q := by
    classical
    change (AddMonoidAlgebra.coeff (P + Q)).sum _ = _
    have hcoeff : AddMonoidAlgebra.coeff (P + Q) =
        AddMonoidAlgebra.coeff P + AddMonoidAlgebra.coeff Q := rfl
    rw [hcoeff]
    exact Finsupp.sum_add_index (fun _ ↦ by simp) (fun _ a b ↦ by simp [add_smul])
  map_smul' q P := by
    classical
    change (AddMonoidAlgebra.coeff (q • P)).sum
        (fun m c ↦ (c : ℝ) • (M ^ (m 0) * B * M ^ (m 1))) =
      (q : ℝ) • (AddMonoidAlgebra.coeff P).sum
        (fun m c ↦ (c : ℝ) • (M ^ (m 0) * B * M ^ (m 1)))
    have hcoeff : AddMonoidAlgebra.coeff (q • P) = q • AddMonoidAlgebra.coeff P := rfl
    rw [hcoeff, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [smul_smul]

private lemma polyEvalMat_monomial (M B : Matrix (Fin d) (Fin d) ℝ) (m : Fin 2 →₀ ℕ) (q : ℚ) :
    polyEvalMat M B (MvPolynomial.monomial m q) =
      (q : ℝ) • (M ^ (m 0) * B * M ^ (m 1)) := by
  change (Finsupp.single m q).sum (fun m' c ↦ (c : ℝ) • (M ^ (m' 0) * B * M ^ (m' 1))) = _
  exact Finsupp.sum_single_index (by simp)

lemma polyEvalMat_one (M B : Matrix (Fin d) (Fin d) ℝ) :
    polyEvalMat M B 1 = B := by
  change polyEvalMat M B (MvPolynomial.monomial 0 1) = B
  rw [polyEvalMat_monomial]
  simp

lemma polyEvalMat_smul_rat (M B : Matrix (Fin d) (Fin d) ℝ) (q : ℚ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) q * P) =
      (q : ℝ) • polyEvalMat M B P := by
  rw [← Algebra.smul_def, (polyEvalMat M B).map_smul, Rat.cast_smul_eq_qsmul]

private lemma polyEvalMat_X_zero_mul (M B : Matrix (Fin d) (Fin d) ℝ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B (MvPolynomial.X 0 * P) = M * polyEvalMat M B P := by
  have hl :
      (polyEvalMat M B).comp (LinearMap.mulLeft ℚ (MvPolynomial.X 0)) =
        (matMulLeftQ M).comp (polyEvalMat M B) := by
    refine MvPolynomial.linearMap_ext fun s ↦ ?_
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, matMulLeftQ, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hmul : (MvPolynomial.X (R := ℚ) 0) * MvPolynomial.monomial s q =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + s) q := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, polyEvalMat_monomial, polyEvalMat_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      zero_add, Fin.isValue, add_comm 1 (s 0)]
    rw [pow_succ', Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  exact congrArg (fun f ↦ f P) hl

private lemma polyEvalMat_X_one_mul (M B : Matrix (Fin d) (Fin d) ℝ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B (MvPolynomial.X 1 * P) = polyEvalMat M B P * M := by
  have hl :
      (polyEvalMat M B).comp (LinearMap.mulLeft ℚ (MvPolynomial.X 1)) =
        (matMulRightQ M).comp (polyEvalMat M B) := by
    refine MvPolynomial.linearMap_ext fun s ↦ ?_
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, matMulRightQ, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hmul : (MvPolynomial.X (R := ℚ) 1) * MvPolynomial.monomial s q =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1 + s) q := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, polyEvalMat_monomial, polyEvalMat_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      zero_add, Fin.isValue, add_comm 1 (s 1)]
    rw [pow_succ, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  exact congrArg (fun f ↦ f P) hl

lemma polyEvalMat_X_zero_pow_mul (M B : Matrix (Fin d) (Fin d) ℝ) (p : ℕ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B (MvPolynomial.X 0 ^ p * P) = M ^ p * polyEvalMat M B P := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, polyEvalMat_X_zero_mul, ih, pow_succ', Matrix.mul_assoc]

lemma polyEvalMat_X_one_pow_mul (M B : Matrix (Fin d) (Fin d) ℝ) (q : ℕ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B (MvPolynomial.X 1 ^ q * P) = polyEvalMat M B P * M ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_assoc, polyEvalMat_X_one_mul, ih, pow_succ, Matrix.mul_assoc]

lemma polyEvalMat_X_one_sub_X_zero_mul (M B : Matrix (Fin d) (Fin d) ℝ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B ((MvPolynomial.X 1 - MvPolynomial.X 0) * P) =
      adL M (polyEvalMat M B P) := by
  rw [sub_mul, map_sub, polyEvalMat_X_one_mul, polyEvalMat_X_zero_mul, adL_def]

lemma polyEvalMat_X_one_sub_X_zero_pow (M B : Matrix (Fin d) (Fin d) ℝ) (u : ℕ) :
    polyEvalMat M B ((MvPolynomial.X 1 - MvPolynomial.X 0) ^ u) = (adL M)^[u] B := by
  induction u with
  | zero =>
    rw [pow_zero, Function.iterate_zero, id_eq, polyEvalMat_one]
  | succ u ih =>
    rw [pow_succ', Function.iterate_succ_apply', polyEvalMat_X_one_sub_X_zero_mul, ih]

/-- Symmetric homogeneous polynomial $\sum_{p=0}^{n-1} a^{n-1-p} b^p$ satisfying
$(a - b)\,\mathrm{homogSumPoly}(a, b, n) = a^n - b^n$. -/
def homogSumPoly {R : Type*} [CommRing R] (a b : R) (n : ℕ) : R :=
  ∑ p ∈ Finset.range n, a ^ (n - 1 - p) * b ^ p

lemma homogSumPoly_def {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    homogSumPoly a b n = ∑ p ∈ Finset.range n, a ^ (n - 1 - p) * b ^ p := by
  rw [homogSumPoly]

lemma homogSumPoly_mul_sub {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a - b) * homogSumPoly a b n = a ^ n - b ^ n := by
  rcases n with _ | m
  · simp [homogSumPoly_def]
  · simp only [homogSumPoly_def, Nat.add_sub_cancel]
    have hmul :
        (a - b) * ∑ p ∈ Finset.range (m + 1), a ^ (m - p) * b ^ p =
          (∑ p ∈ Finset.range (m + 1), a ^ (m - p + 1) * b ^ p) -
            (∑ p ∈ Finset.range (m + 1), a ^ (m - p) * b ^ (p + 1)) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· - ·) ?_ ?_
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [pow_succ']
        ring
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [pow_succ']
        ring
    rw [hmul, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul]
    have hshift :
        (∑ x ∈ Finset.range m, a ^ (m - x) * b ^ (x + 1)) =
          ∑ x ∈ Finset.range m, a ^ (m - (x + 1) + 1) * b ^ (x + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxm : x < m := Finset.mem_range.mp hx
      have he : m - x = m - (x + 1) + 1 := by omega
      rw [he]
    rw [hshift]
    ring

lemma polyEvalMat_sum_pow_mul_pow (M B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (P : MvPolynomial (Fin 2) ℚ) :
    (∑ p ∈ Finset.range (m + 1), M ^ p * polyEvalMat M B P * M ^ (m - p)) =
      polyEvalMat M B (P * homogSumPoly (MvPolynomial.X 1) (MvPolynomial.X 0) (m + 1)) := by
  rw [homogSumPoly_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrw : P * (MvPolynomial.X 1 ^ (m + 1 - 1 - p) * MvPolynomial.X 0 ^ p) =
      MvPolynomial.X 1 ^ (m - p) * (MvPolynomial.X 0 ^ p * P) := by
    have hsub : m + 1 - 1 - p = m - p := by omega
    rw [hsub]
    ring
  rw [← polyEvalMat_X_zero_pow_mul M B p P, ← polyEvalMat_X_one_pow_mul M B (m - p), hrw]

end PolynomialCommutatorAlgebra

section PowerSeriesUniversalIdentities

/-- The bivariate polynomial variable $X_0 \in \mathbb{Q}[X_0, X_1]$ representing left-acting
$\mathrm{i}\hat{A}$. -/
noncomputable def polyX0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0

/-- The bivariate polynomial variable $X_1 \in \mathbb{Q}[X_0, X_1]$ representing right-acting
$\mathrm{i}\hat{A}$. -/
noncomputable def polyX1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1

/-- The commutator variable $Y = X_1 - X_0 \in \mathbb{Q}[X_0, X_1]$. -/
noncomputable def polyY : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 - MvPolynomial.X 0

lemma polyX0_def : polyX0 = MvPolynomial.X (R := ℚ) 0 := by rw [polyX0]
lemma polyX1_def : polyX1 = MvPolynomial.X (R := ℚ) 1 := by rw [polyX1]
lemma polyY_def : polyY = MvPolynomial.X (R := ℚ) 1 - MvPolynomial.X (R := ℚ) 0 := by rw [polyY]

lemma polyEvalMat_polyX0_pow_mul {d : ℕ} (M B : Matrix (Fin d) (Fin d) ℝ) (p : ℕ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B (polyX0 ^ p * P) = M ^ p * polyEvalMat M B P := by
  rw [polyX0_def, polyEvalMat_X_zero_pow_mul]

lemma polyEvalMat_polyX1_pow_mul {d : ℕ} (M B : Matrix (Fin d) (Fin d) ℝ) (q : ℕ)
    (P : MvPolynomial (Fin 2) ℚ) :
    polyEvalMat M B (polyX1 ^ q * P) = polyEvalMat M B P * M ^ q := by
  rw [polyX1_def, polyEvalMat_X_one_pow_mul]

lemma polyEvalMat_polyY_pow {d : ℕ} (M B : Matrix (Fin d) (Fin d) ℝ) (u : ℕ) :
    polyEvalMat M B (polyY ^ u) = (adL M)^[u] B := by
  rw [polyY_def, polyEvalMat_X_one_sub_X_zero_pow]

lemma polyEvalMat_sum_adL_mul_pow {d : ℕ} (M B : Matrix (Fin d) (Fin d) ℝ) (m v : ℕ) :
    (∑ p ∈ Finset.range (m + 1), (adL M)^[p] B * M ^ (m - p + v)) =
      polyEvalMat M B (homogSumPoly polyX1 polyY (m + 1) * polyX1 ^ v) := by
  simp_rw [← polyEvalMat_polyY_pow M B]
  have hstep :
      ∀ p : ℕ,
        polyEvalMat M B (polyY ^ p) * M ^ (m - p + v) =
          polyEvalMat M B (polyX1 ^ (m - p) * polyY ^ p * polyX1 ^ v) := by
    intro p
    rw [← polyEvalMat_polyX1_pow_mul M B (m - p + v)]
    congr 1
    rw [pow_add]
    ring
  simp_rw [hstep, ← map_sum]
  congr 1
  rw [homogSumPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsub : m + 1 - 1 - p = m - p := by omega
  rw [hsub]

private lemma polyX0_ne_zero : polyX0 ≠ 0 := by
  rw [polyX0_def]
  exact MvPolynomial.X_ne_zero 0

private lemma polyX1_ne_zero : polyX1 ≠ 0 := by
  rw [polyX1_def]
  exact MvPolynomial.X_ne_zero 1

private lemma polyY_ne_zero : polyY ≠ 0 := by
  rw [polyY_def]
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 1)) h
  have h10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro heq
    have hval := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
    simp at hval
  simp [MvPolynomial.coeff_X, h10.symm] at hc

private lemma polyX0_add_polyY : polyX0 + polyY = polyX1 := by
  rw [polyX0_def, polyY_def, polyX1_def]
  ring

private lemma one_sub_rescale_exp_neg_ne_zero {a : MvPolynomial (Fin 2) ℚ} (ha : a ≠ 0) :
    (1 : PowerSeries (MvPolynomial (Fin 2) ℚ)) -
      PowerSeries.rescale (-a) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_zero] at hc
  have h0 : a = 0 := by
    simpa using hc
  exact ha h0

private noncomputable def psS1 : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
      homogSumPoly polyX1 polyX0 (m + 1)

private noncomputable def psS2 : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
      homogSumPoly polyX1 polyY (m + 1)

private noncomputable def psSD : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / ((m + 2)! : ℚ)) *
      homogSumPoly polyX1 polyX0 (m + 1)

private lemma C_mul_X_mul_coeff_zero (c : MvPolynomial (Fin 2) ℚ)
    (P : PowerSeries (MvPolynomial (Fin 2) ℚ)) :
    PowerSeries.coeff 0 (PowerSeries.C c * PowerSeries.X * P) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, PowerSeries.constantCoeff_X,
    mul_zero, zero_mul]

private lemma C_mul_X_mul_coeff_succ (c : MvPolynomial (Fin 2) ℚ)
    (P : PowerSeries (MvPolynomial (Fin 2) ℚ)) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.C c * PowerSeries.X * P) =
      c * PowerSeries.coeff m P := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X]

private lemma C_polyY_mul_X_mul_psS1 :
    PowerSeries.C polyY * PowerSeries.X * psS1 =
      PowerSeries.rescale polyX1 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) -
        PowerSeries.rescale polyX0 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · simp [C_mul_X_mul_coeff_zero]
  · rw [C_mul_X_mul_coeff_succ, psS1, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, TauCeti.coeff_bernoulli'PowerSeries]
    have hsub : polyY = polyX1 - polyX0 := by rw [polyY_def, polyX1_def, polyX0_def]
    calc
      polyY * (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
          homogSumPoly polyX1 polyX0 (m + 1))
        = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
            ((polyX1 - polyX0) * homogSumPoly polyX1 polyX0 (m + 1)) := by
          rw [hsub]
          ring
      _ = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
            (polyX1 ^ (m + 1) - polyX0 ^ (m + 1)) := by
          rw [homogSumPoly_mul_sub]
      _ = polyX1 ^ (m + 1) *
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) -
            polyX0 ^ (m + 1) *
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) := by
          ring

private lemma C_polyX0_mul_X_mul_psS2 :
    PowerSeries.C polyX0 * PowerSeries.X * psS2 =
      PowerSeries.rescale polyX1 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) -
        PowerSeries.rescale polyY (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · simp [C_mul_X_mul_coeff_zero]
  · rw [C_mul_X_mul_coeff_succ, psS2, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, TauCeti.coeff_bernoulli'PowerSeries]
    have hsub : polyX0 = polyX1 - polyY := by
      rw [polyX0_def, polyY_def, polyX1_def]
      ring
    calc
      polyX0 * (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
          homogSumPoly polyX1 polyY (m + 1))
        = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
            ((polyX1 - polyY) * homogSumPoly polyX1 polyY (m + 1)) := by
          rw [hsub]
          ring
      _ = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) *
            (polyX1 ^ (m + 1) - polyY ^ (m + 1)) := by
          rw [homogSumPoly_mul_sub]
      _ = polyX1 ^ (m + 1) *
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) -
            polyY ^ (m + 1) *
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' (m + 1) / ((m + 1)! : ℚ)) := by
          ring

private noncomputable def dividedExp (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n + 1)! : ℚ))

private lemma coeff_dividedExp (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (dividedExp R) = algebraMap ℚ R (1 / ((n + 1)! : ℚ)) :=
  PowerSeries.coeff_mk n _

private lemma X_mul_dividedExp_eq_exp_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.X * dividedExp R = PowerSeries.exp R - 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_succ_X_mul, coeff_dividedExp, PowerSeries.coeff_exp]

private lemma C_polyY_mul_X_mul_psSD :
    PowerSeries.C polyY * PowerSeries.X * psSD =
      PowerSeries.rescale polyX1 (dividedExp (MvPolynomial (Fin 2) ℚ)) -
        PowerSeries.rescale polyX0 (dividedExp (MvPolynomial (Fin 2) ℚ)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · simp [C_mul_X_mul_coeff_zero]
  · rw [C_mul_X_mul_coeff_succ, psSD, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, coeff_dividedExp]
    have hsub : polyY = polyX1 - polyX0 := by rw [polyY_def, polyX1_def, polyX0_def]
    calc
      polyY * (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / ((m + 2)! : ℚ)) *
          homogSumPoly polyX1 polyX0 (m + 1))
        = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / ((m + 2)! : ℚ)) *
            ((polyX1 - polyX0) * homogSumPoly polyX1 polyX0 (m + 1)) := by
          rw [hsub]
          ring
      _ = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / ((m + 2)! : ℚ)) *
            (polyX1 ^ (m + 1) - polyX0 ^ (m + 1)) := by
          rw [homogSumPoly_mul_sub]
      _ = polyX1 ^ (m + 1) *
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / (((m + 1) + 1)! : ℚ)) -
            polyX0 ^ (m + 1) *
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / (((m + 1) + 1)! : ℚ)) := by
          ring

private lemma bernoulli_rescale_identity :
    PowerSeries.rescale polyY (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) * psS1 +
        PowerSeries.rescale polyX0 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) * psS2 =
      PowerSeries.rescale polyX1 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) := by
  let Bx := PowerSeries.rescale polyX0 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))
  let By := PowerSeries.rescale polyY (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))
  let Br := PowerSeries.rescale polyX1 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))
  let Enx := PowerSeries.rescale (-polyX0) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))
  let Eny := PowerSeries.rescale (-polyY) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))
  let Enr := PowerSeries.rescale (-polyX1) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))
  let Cx : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C polyX0
  let Cy : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C polyY
  let Cr : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C polyX1
  have hB_id :
      ∀ a : MvPolynomial (Fin 2) ℚ,
        PowerSeries.rescale a (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) *
            (1 - PowerSeries.rescale (-a) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) =
          PowerSeries.C a * PowerSeries.X := by
    intro a
    have h0 := congrArg (PowerSeries.rescale a)
      (TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg (MvPolynomial (Fin 2) ℚ))
    simpa [PowerSeries.rescale_rescale, PowerSeries.rescale_X] using h0
  have hBx : Bx * (1 - Enx) = Cx * PowerSeries.X := hB_id polyX0
  have hBy : By * (1 - Eny) = Cy * PowerSeries.X := hB_id polyY
  have hBr : Br * (1 - Enr) = Cr * PowerSeries.X := hB_id polyX1
  have hEn : Enx * Eny = Enr := by
    dsimp only [Enx, Eny, Enr]
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    have hsum : -polyX0 + -polyY = -polyX1 := by
      rw [← neg_add, polyX0_add_polyY]
    rw [hsum]
  have hCsum : Cx + Cy = Cr := by
    dsimp only [Cx, Cy, Cr]
    rw [← map_add, polyX0_add_polyY]
  have hs1 : Cy * PowerSeries.X * psS1 = Br - Bx := C_polyY_mul_X_mul_psS1
  have hs2 : Cx * PowerSeries.X * psS2 = Br - By := C_polyX0_mul_X_mul_psS2
  have hbig :
      (Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr)) *
          (By * psS1 + Bx * psS2 - Br) = 0 := by
    have ht1 :
        (Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr)) * (By * psS1) =
          Cx * Cy * PowerSeries.X ^ 3 * ((1 - Enx) * Cr - (1 - Enr) * Cx) := by
      calc
        (Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr)) * (By * psS1)
          = (Cx * PowerSeries.X) * (By * (1 - Eny)) * (1 - Enx) * (1 - Enr) *
              (Cy * PowerSeries.X * psS1) := by ring
        _ = (Cx * PowerSeries.X) * (Cy * PowerSeries.X) *
              ((1 - Enx) * (Br * (1 - Enr)) - (1 - Enr) * (Bx * (1 - Enx))) := by
            rw [hBy, hs1]; ring
        _ = Cx * Cy * PowerSeries.X ^ 3 * ((1 - Enx) * Cr - (1 - Enr) * Cx) := by
            rw [hBr, hBx]; ring
    have ht2 :
        (Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr)) * (Bx * psS2) =
          Cx * Cy * PowerSeries.X ^ 3 * ((1 - Eny) * Cr - (1 - Enr) * Cy) := by
      calc
        (Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr)) * (Bx * psS2)
          = (Cy * PowerSeries.X) * (Bx * (1 - Enx)) * (1 - Eny) * (1 - Enr) *
              (Cx * PowerSeries.X * psS2) := by ring
        _ = (Cy * PowerSeries.X) * (Cx * PowerSeries.X) *
              ((1 - Eny) * (Br * (1 - Enr)) - (1 - Enr) * (By * (1 - Eny))) := by
            rw [hBx, hs2]; ring
        _ = Cx * Cy * PowerSeries.X ^ 3 * ((1 - Eny) * Cr - (1 - Enr) * Cy) := by
            rw [hBr, hBy]; ring
    have ht3 :
        (Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr)) * Br =
          Cx * Cy * PowerSeries.X ^ 3 * ((1 - Enx) * (1 - Eny) * Cr) := by
      calc
        (Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr)) * Br
          = Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (Br * (1 - Enr)) := by ring
        _ = Cx * Cy * PowerSeries.X ^ 3 * ((1 - Enx) * (1 - Eny) * Cr) := by
            rw [hBr]; ring
    rw [mul_sub, mul_add, ht1, ht2, ht3]
    calc
      Cx * Cy * PowerSeries.X ^ 3 * ((1 - Enx) * Cr - (1 - Enr) * Cx) +
          Cx * Cy * PowerSeries.X ^ 3 * ((1 - Eny) * Cr - (1 - Enr) * Cy) -
          Cx * Cy * PowerSeries.X ^ 3 * ((1 - Enx) * (1 - Eny) * Cr)
        = Cx * Cy * PowerSeries.X ^ 3 *
            ((1 - Enr) * (Cr - (Cx + Cy)) + Cr * (Enr - Enx * Eny)) := by ring
      _ = 0 := by rw [hCsum, sub_self, mul_zero, hEn, sub_self, mul_zero, add_zero, mul_zero]
  have hCx_ne : Cx ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [Cx, PowerSeries.constantCoeff_C, map_zero] at hc
    exact polyX0_ne_zero hc
  have hCy_ne : Cy ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [Cy, PowerSeries.constantCoeff_C, map_zero] at hc
    exact polyY_ne_zero hc
  have hX_ne : (PowerSeries.X : PowerSeries (MvPolynomial (Fin 2) ℚ)) ≠ 0 :=
    PowerSeries.X_ne_zero
  have hfac_ne : Cx * Cy * PowerSeries.X ^ 2 * (1 - Enx) * (1 - Eny) * (1 - Enr) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hCx_ne hCy_ne)
      (pow_ne_zero 2 hX_ne)) (one_sub_rescale_exp_neg_ne_zero polyX0_ne_zero))
      (one_sub_rescale_exp_neg_ne_zero polyY_ne_zero))
      (one_sub_rescale_exp_neg_ne_zero polyX1_ne_zero)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hbig).resolve_left hfac_ne)

private lemma dividedExp_bernoulli_rescale_identity :
    PowerSeries.rescale polyY (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) * psSD -
        PowerSeries.rescale polyX1 (dividedExp (MvPolynomial (Fin 2) ℚ)) *
          psS2 = 0 := by
  let By := PowerSeries.rescale polyY (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))
  let Br := PowerSeries.rescale polyX1 (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))
  let Dx := PowerSeries.rescale polyX0 (dividedExp (MvPolynomial (Fin 2) ℚ))
  let Dr := PowerSeries.rescale polyX1 (dividedExp (MvPolynomial (Fin 2) ℚ))
  let Ex := PowerSeries.rescale polyX0 (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))
  let Er := PowerSeries.rescale polyX1 (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))
  let Eny := PowerSeries.rescale (-polyY) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))
  let Enr := PowerSeries.rescale (-polyX1) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))
  let Cx : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C polyX0
  let Cy : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C polyY
  let Cr : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C polyX1
  have hD_id :
      ∀ a : MvPolynomial (Fin 2) ℚ,
        PowerSeries.rescale a (dividedExp (MvPolynomial (Fin 2) ℚ)) *
            (PowerSeries.C a * PowerSeries.X) =
          PowerSeries.rescale a (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) - 1 := by
    intro a
    have h0 := congrArg (PowerSeries.rescale a)
      (X_mul_dividedExp_eq_exp_sub_one (MvPolynomial (Fin 2) ℚ))
    rw [mul_comm PowerSeries.X, map_mul, map_sub, map_one, PowerSeries.rescale_X] at h0
    exact h0
  have hB_id :
      ∀ a : MvPolynomial (Fin 2) ℚ,
        PowerSeries.rescale a (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ)) *
            (1 - PowerSeries.rescale (-a) (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) =
          PowerSeries.C a * PowerSeries.X := by
    intro a
    have h0 := congrArg (PowerSeries.rescale a)
      (TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg (MvPolynomial (Fin 2) ℚ))
    simpa [PowerSeries.rescale_rescale, PowerSeries.rescale_X] using h0
  have hDx : Dx * (Cx * PowerSeries.X) = Ex - 1 := hD_id polyX0
  have hDr : Dr * (Cr * PowerSeries.X) = Er - 1 := hD_id polyX1
  have hBy : By * (1 - Eny) = Cy * PowerSeries.X := hB_id polyY
  have hBr : Br * (1 - Enr) = Cr * PowerSeries.X := hB_id polyX1
  have hCsum : Cx + Cy = Cr := by
    dsimp only [Cx, Cy, Cr]
    rw [← map_add, polyX0_add_polyY]
  have hE1 : Enr * Er = 1 := by
    dsimp only [Enr, Er]
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero,
      RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one]
  have hE2 : Enr * Ex = Eny := by
    dsimp only [Enr, Ex, Eny]
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    have hsum : -polyX1 + polyX0 = -polyY := by
      rw [polyX0_def, polyY_def, polyX1_def]
      ring
    rw [hsum]
  have hE3 : Er * Eny = Ex := by
    dsimp only [Er, Eny, Ex]
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    have hsum : polyX1 + -polyY = polyX0 := by
      rw [polyX0_def, polyY_def, polyX1_def]
      ring
    rw [hsum]
  have hsd : Cy * PowerSeries.X * psSD = Dr - Dx := C_polyY_mul_X_mul_psSD
  have hs2 : Cx * PowerSeries.X * psS2 = Br - By := C_polyX0_mul_X_mul_psS2
  have hbig :
      (Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr)) *
          (By * psSD - Dr * psS2) = 0 := by
    have hT1 :
        (Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr)) * (By * psSD) =
          Cy * PowerSeries.X ^ 2 * (1 - Enr) * (Cx * (Er - 1) - Cr * (Ex - 1)) := by
      calc
        (Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr)) * (By * psSD)
          = (1 - Enr) * (By * (1 - Eny)) *
              ((Cx * PowerSeries.X) * (Dr * (Cr * PowerSeries.X)) -
                (Cr * PowerSeries.X) * (Dx * (Cx * PowerSeries.X))) := by
            have hlhs :
                (Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr)) * (By * psSD) =
                  (1 - Enr) * (By * (1 - Eny)) * (Cx * PowerSeries.X) * (Cr * PowerSeries.X) *
                    (Cy * PowerSeries.X * psSD) := by ring
            rw [hlhs, hsd]
            ring
        _ = (1 - Enr) * (Cy * PowerSeries.X) *
              (Cx * PowerSeries.X * (Er - 1) - Cr * PowerSeries.X * (Ex - 1)) := by
            rw [hBy, hDr, hDx]
        _ = Cy * PowerSeries.X ^ 2 * (1 - Enr) * (Cx * (Er - 1) - Cr * (Ex - 1)) := by ring
    have hT2 :
        (Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr)) * (Dr * psS2) =
          Cy * PowerSeries.X ^ 2 * (Er - 1) * (Cr * (1 - Eny) - Cy * (1 - Enr)) := by
      calc
        (Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr)) * (Dr * psS2)
          = (Cy * PowerSeries.X) * (Dr * (Cr * PowerSeries.X)) *
              ((1 - Eny) * (Br * (1 - Enr)) - (1 - Enr) * (By * (1 - Eny))) := by
            have hlhs :
                (Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr)) * (Dr * psS2) =
                  (Cy * PowerSeries.X) * (Dr * (Cr * PowerSeries.X)) * (1 - Eny) * (1 - Enr) *
                    (Cx * PowerSeries.X * psS2) := by ring
            rw [hlhs, hs2]
            ring
        _ = (Cy * PowerSeries.X) * (Er - 1) *
              ((1 - Eny) * (Cr * PowerSeries.X) - (1 - Enr) * (Cy * PowerSeries.X)) := by
            rw [hDr, hBr, hBy]
        _ = Cy * PowerSeries.X ^ 2 * (Er - 1) * (Cr * (1 - Eny) - Cy * (1 - Enr)) := by ring
    rw [mul_sub, hT1, hT2]
    calc
      Cy * PowerSeries.X ^ 2 * (1 - Enr) * (Cx * (Er - 1) - Cr * (Ex - 1)) -
          Cy * PowerSeries.X ^ 2 * (Er - 1) * (Cr * (1 - Eny) - Cy * (1 - Enr))
        = Cy * PowerSeries.X ^ 2 *
            ((Cx + Cy) * (1 - Enr) * (Er - 1) - Cr * (1 - Enr) * (Ex - 1) -
              Cr * (Er - 1) * (1 - Eny)) := by ring
      _ = Cy * PowerSeries.X ^ 2 * Cr *
            ((1 - Enr * Er) + (Enr * Ex - Eny) + (Er * Eny - Ex)) := by rw [hCsum]; ring
      _ = 0 := by rw [hE1, hE2, hE3]; ring
  have hCx_ne : Cx ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [Cx, PowerSeries.constantCoeff_C, map_zero] at hc
    exact polyX0_ne_zero hc
  have hCy_ne : Cy ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [Cy, PowerSeries.constantCoeff_C, map_zero] at hc
    exact polyY_ne_zero hc
  have hCr_ne : Cr ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [Cr, PowerSeries.constantCoeff_C, map_zero] at hc
    exact polyX1_ne_zero hc
  have hX_ne : (PowerSeries.X : PowerSeries (MvPolynomial (Fin 2) ℚ)) ≠ 0 :=
    PowerSeries.X_ne_zero
  have hfac_ne : Cx * Cy * Cr * PowerSeries.X ^ 3 * (1 - Eny) * (1 - Enr) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hCx_ne hCy_ne) hCr_ne)
      (pow_ne_zero 3 hX_ne)) (one_sub_rescale_exp_neg_ne_zero polyY_ne_zero))
      (one_sub_rescale_exp_neg_ne_zero polyX1_ne_zero)
  exact (mul_eq_zero.mp hbig).resolve_left hfac_ne

lemma firstMaster_poly_identity (M_deg : ℕ) :
    (∑ uv ∈ Finset.antidiagonal (M_deg + 1),
      if uv.2 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
      else
        algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
            (bernoulli' uv.1 / (uv.1 ! : ℚ) * (bernoulli' uv.2 / (uv.2 ! : ℚ))) *
          (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2 +
            polyX0 ^ uv.1 * homogSumPoly polyX1 polyY uv.2)) =
    algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (bernoulli' M_deg / (M_deg ! : ℚ)) *
      polyX1 ^ M_deg := by
  have hps := congrArg (PowerSeries.coeff M_deg) bernoulli_rescale_identity
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_rescale,
    TauCeti.coeff_bernoulli'PowerSeries] at hps
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦
      if v = 0 then (0 : MvPolynomial (Fin 2) ℚ)
      else
        algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
            (bernoulli' u / (u ! : ℚ) * (bernoulli' v / (v ! : ℚ))) *
          (polyY ^ u * homogSumPoly polyX1 polyX0 v +
            polyX0 ^ u * homogSumPoly polyX1 polyY v)),
    Finset.sum_range_succ]
  simp only [Nat.sub_self, ↓reduceIte, add_zero]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
      PowerSeries.coeff k (PowerSeries.rescale polyY
        (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))) * PowerSeries.coeff l psS1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
      PowerSeries.coeff k (PowerSeries.rescale polyX0
        (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))) * PowerSeries.coeff l psS2),
    ← Finset.sum_add_distrib] at hps
  refine Eq.trans ?_ (hps.trans (mul_comm _ _))
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ M_deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : M_deg + 1 - k = (M_deg - k) + 1 := by omega
  rw [hsub]
  simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_rescale,
    TauCeti.coeff_bernoulli'PowerSeries, psS1, psS2, PowerSeries.coeff_mk, map_mul]
  ring

lemma secondMaster_poly_identity (N : ℕ) :
    (∑ uv ∈ Finset.antidiagonal N,
      if uv.2 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
      else
        algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
            (bernoulli' uv.1 / (uv.1 ! : ℚ) * (1 / ((uv.2 + 1)! : ℚ))) *
          (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2)) -
    (∑ mv ∈ Finset.antidiagonal N,
      if mv.1 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
      else
        algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
            (bernoulli' mv.1 / (mv.1 ! : ℚ) * (1 / ((mv.2 + 1)! : ℚ))) *
          (homogSumPoly polyX1 polyY mv.1 * polyX1 ^ mv.2)) = 0 := by
  rcases N with _ | M_deg
  · simp
  · have hps := congrArg (PowerSeries.coeff M_deg) dividedExp_bernoulli_rescale_identity
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_zero] at hps
    have h1 :
        (∑ uv ∈ Finset.antidiagonal (M_deg + 1),
          if uv.2 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
          else
            algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (1 / ((uv.2 + 1)! : ℚ))) *
              (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2)) =
          ∑ kl ∈ Finset.antidiagonal M_deg,
            PowerSeries.coeff kl.1 (PowerSeries.rescale polyY
                (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))) *
              PowerSeries.coeff kl.2 psSD := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦
          if v = 0 then (0 : MvPolynomial (Fin 2) ℚ)
          else
            algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' u / (u ! : ℚ) * (1 / ((v + 1)! : ℚ))) *
              (polyY ^ u * homogSumPoly polyX1 polyX0 v)),
        Finset.sum_range_succ,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
          PowerSeries.coeff k (PowerSeries.rescale polyY
              (bernoulli'PowerSeries (MvPolynomial (Fin 2) ℚ))) *
            PowerSeries.coeff l psSD)]
      simp only [Nat.sub_self, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ M_deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : M_deg + 1 - k = (M_deg - k) + 1 := by omega
      rw [hsub]
      simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_rescale,
        TauCeti.coeff_bernoulli'PowerSeries, psSD, PowerSeries.coeff_mk, map_mul]
      have hfac : M_deg - k + 1 + 1 = M_deg - k + 2 := by omega
      rw [hfac]
      ring
    have h2 :
        (∑ mv ∈ Finset.antidiagonal (M_deg + 1),
          if mv.1 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
          else
            algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' mv.1 / (mv.1 ! : ℚ) * (1 / ((mv.2 + 1)! : ℚ))) *
              (homogSumPoly polyX1 polyY mv.1 * polyX1 ^ mv.2)) =
          ∑ kl ∈ Finset.antidiagonal M_deg,
            PowerSeries.coeff kl.1 (PowerSeries.rescale polyX1
                (dividedExp (MvPolynomial (Fin 2) ℚ))) *
              PowerSeries.coeff kl.2 psS2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m v ↦
          if m = 0 then (0 : MvPolynomial (Fin 2) ℚ)
          else
            algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' m / (m ! : ℚ) * (1 / ((v + 1)! : ℚ))) *
              (homogSumPoly polyX1 polyY m * polyX1 ^ v)),
        Finset.sum_range_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
          PowerSeries.coeff k (PowerSeries.rescale polyX1
              (dividedExp (MvPolynomial (Fin 2) ℚ))) *
            PowerSeries.coeff l psS2)]
      simp only [↓reduceIte, add_zero]
      have hflip :
          (∑ k ∈ Finset.range (M_deg + 1),
            PowerSeries.coeff (M_deg - k) (PowerSeries.rescale polyX1
                (dividedExp (MvPolynomial (Fin 2) ℚ))) *
              PowerSeries.coeff k psS2) =
          ∑ x ∈ Finset.range (M_deg + 1),
            PowerSeries.coeff x (PowerSeries.rescale polyX1
                (dividedExp (MvPolynomial (Fin 2) ℚ))) *
              PowerSeries.coeff (M_deg - x) psS2 := by
        have hr := Finset.sum_range_reflect
          (fun x ↦ PowerSeries.coeff x (PowerSeries.rescale polyX1
              (dividedExp (MvPolynomial (Fin 2) ℚ))) *
            PowerSeries.coeff (M_deg - x) psS2) (M_deg + 1)
        refine Eq.trans ?_ hr
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ M_deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub1 : M_deg + 1 - 1 - k = M_deg - k := by omega
        rw [hsub1, Nat.sub_sub_self hk_le]
      rw [← hflip]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ M_deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : M_deg + 1 - (k + 1) = M_deg - k := by omega
      rw [hsub]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        PowerSeries.coeff_rescale, coeff_dividedExp, psS2, PowerSeries.coeff_mk,
        map_mul]
      ring
    rw [h1, h2, hps]

end PowerSeriesUniversalIdentities

end Papers.arxiv_2304_04857
