module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Parametric
   "Non-nested" Discriminants for Multiplicities of Univariate Polynomials", arXiv:2301.00315
   (v1), https://arxiv.org/abs/2301.00315, DOI: https://doi.org/10.1007/s11425-023-2143-3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Descending Vandermonde Matrices, Polynomial Divided Differences, and Confluent Vandermonde

This module develops the determinantal and divided-difference foundations used in Section 4.1
of Hong and Yang, *Parametric "Non-nested" Discriminants for Multiplicities of Univariate
Polynomials* (`arXiv:2301.00315v1`), proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2301.00315».descVandermondeMatrix` and
  `Papers.«arxiv-2301.00315».descVandermondeDet`: the descending Vandermonde matrix with `(i, j)`
  entry $\alpha_j^{n - 1 - i}$ and its determinant
  $V(\alpha_1, \dots, \alpha_n) = \prod_{i < j} (\alpha_i - \alpha_j)$.
* `Papers.«arxiv-2301.00315».monomialDividedDiff` and
  `Papers.«arxiv-2301.00315».polyDividedDiff`: algebraic polynomial divided differences
  $P[x_1, \dots, x_k]$ defined over any commutative ring, satisfying linearity, node-permutation
  invariance, the recursive difference-quotient identity, and the Stoer–Bulirsch confluent
  derivative formula $P[r, \dots, r] = P^{(k-1)}(r) / (k-1)!$.
* `Papers.«arxiv-2301.00315».confluentVandermondeMatrix` and
  `Papers.«arxiv-2301.00315».det_confluentVandermondeMatrix`: the confluent Vandermonde matrix for
  a root multiplicity profile $\mu$ and its closed-form determinant.

## Source correspondence

* Notation 4.1 (lines 629–638): `descVandermondeMatrix`, `descVandermondeDet`,
  `descVandermondeDet_eq_prod`, `descVandermondeDet_ne_zero_iff`.
* Definition 3.1 (lines 264–298): `coefMatrix`, `detPoly`.
* Lemma 4.4, Step 4 (lines 878–897): `monomialDividedDiff`, `polyDividedDiff`,
  `polyDividedDiff_singleton`, `sub_mul_polyDividedDiff_append`, `polyDividedDiff_append_eq_div`.
* Lemma 4.4, Step 8 (lines 991–1003): `monomialDividedDiff_replicate`,
  `factorial_mul_polyDividedDiff_replicate`, `polyDividedDiff_replicate_eq_div`.
* Lemma 4.4, Steps 5–7 (lines 899–988): `poly_eval_eq_sum_newtonTransition`,
  `confluentVandermondeMatrix`, `det_confluentVandermondeMatrix`,
  `coefMatrix_mul_confluentVandermondeMatrix`,
  `coefMatrix_mul_derivConfluentVandermondeMatrix`.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2301_00315

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

/-! ### Part 1: Descending Vandermonde Matrix and Determinant -/

/-- The descending Vandermonde matrix associated to $\alpha : \mathrm{Fin}\ n \to R$,
with entry $\alpha_j^{n - 1 - i}$ at row $i$ and column $j$. -/
def descVandermondeMatrix {n : ℕ} (α : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => α j ^ (i.rev : ℕ)

/-- The descending Vandermonde determinant $V(\alpha_1, \dots, \alpha_n)$. -/
def descVandermondeDet {n : ℕ} (α : Fin n → R) : R := (descVandermondeMatrix α).det

@[simp, grind =]
theorem descVandermondeMatrix_apply {n : ℕ} (α : Fin n → R) (i j : Fin n) :
    descVandermondeMatrix α i j = α j ^ (i.rev : ℕ) := rfl

theorem descVandermondeDet_def {n : ℕ} (α : Fin n → R) :
    descVandermondeDet α = (descVandermondeMatrix α).det := rfl

/-- The descending Vandermonde matrix is obtained from the transpose of the ascending
Vandermonde matrix by reversing the row order via `Fin.revPerm`. -/
theorem descVandermondeMatrix_eq_submatrix_vandermonde_transpose {n : ℕ} (α : Fin n → R) :
    descVandermondeMatrix α = (Matrix.vandermonde α)ᵀ.submatrix Fin.revPerm id := by ext i j; rfl

/-- Reversing both rows and columns of the transposed ascending Vandermonde matrix of
$\alpha \circ \mathrm{revPerm}$ recovers `descVandermondeMatrix α`. -/
theorem descVandermondeMatrix_eq_submatrix_revPerm {n : ℕ} (α : Fin n → R) :
    descVandermondeMatrix α =
      (Matrix.vandermonde (α ∘ Fin.revPerm))ᵀ.submatrix Fin.revPerm Fin.revPerm := by
  ext i j; simp [descVandermondeMatrix]

private lemma fin_Ioi_eq_filter {n : ℕ} (i : Fin n) :
    Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext j; simp

private lemma fin_Iio_eq_filter {n : ℕ} (i : Fin n) :
    Finset.Iio i = Finset.univ.filter (fun j => j < i) := by ext j; simp

/-- Closed-form product formula for the descending Vandermonde determinant:
$V(\alpha_1, \dots, \alpha_n) = \prod_{i < j} (\alpha_i - \alpha_j)$. -/
theorem descVandermondeDet_eq_prod {n : ℕ} (α : Fin n → R) :
    descVandermondeDet α = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
  rw [descVandermondeDet_def, descVandermondeMatrix_eq_submatrix_revPerm,
    Matrix.det_submatrix_equiv_self Fin.revPerm, Matrix.det_transpose, Matrix.det_vandermonde]
  simp_rw [fin_Ioi_eq_filter, Finset.prod_filter, Function.comp_apply, Fin.revPerm_apply]
  rw [← Equiv.prod_comp Fin.revPerm]
  conv_lhs => arg 2; ext i; rw [← Equiv.prod_comp Fin.revPerm]
  simp_rw [Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_rev]; rw [Finset.prod_comm]

/-- Over an integral domain, the descending Vandermonde determinant is nonzero if and only if
the nodes $\alpha_i$ are pairwise distinct. -/
theorem descVandermondeDet_ne_zero_iff [IsDomain R] {n : ℕ} {α : Fin n → R} :
    descVandermondeDet α ≠ 0 ↔ Function.Injective α := by
  rw [descVandermondeDet_def, descVandermondeMatrix_eq_submatrix_revPerm,
    Matrix.det_submatrix_equiv_self Fin.revPerm, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]
  exact Fin.revPerm.injective_comp α

/-! ### Part 2: Algebraic Polynomial Divided Differences and Stoer–Bulirsch Formula -/

/-- Divided difference of the monomial $X^d$ on a list of nodes in $R$, defined recursively
by complete homogeneous symmetric sums over any commutative ring. -/
def monomialDividedDiff : ℕ → List R → R
  | _, [] => 0
  | d, [x] => x ^ d
  | d, x :: y :: xs => ∑ k ∈ Finset.range d, x ^ k * monomialDividedDiff (d - 1 - k) (y :: xs)

@[simp, grind =]
theorem monomialDividedDiff_nil (d : ℕ) : monomialDividedDiff d ([] : List R) = 0 := rfl

@[simp, grind =]
theorem monomialDividedDiff_singleton (d : ℕ) (x : R) : monomialDividedDiff d [x] = x ^ d := rfl

@[simp, grind =]
theorem monomialDividedDiff_cons_cons (d : ℕ) (x y : R) (xs : List R) :
    monomialDividedDiff d (x :: y :: xs) =
      ∑ k ∈ Finset.range d, x ^ k * monomialDividedDiff (d - 1 - k) (y :: xs) := rfl

theorem monomialDividedDiff_zero_cons_cons (x y : R) (xs : List R) :
    monomialDividedDiff 0 (x :: y :: xs) = 0 := by simp

/-- Fundamental degree-stepping recurrence for `monomialDividedDiff`:
$(X^{d+1})[x, ys] = (X^d)[ys] + x \cdot (X^d)[x, ys]$. -/
theorem monomialDividedDiff_succ_cons (d : ℕ) (x : R) (ys : List R) :
    monomialDividedDiff (d + 1) (x :: ys) =
      monomialDividedDiff d ys + x * monomialDividedDiff d (x :: ys) := by
  cases ys with
  | nil => simp [pow_succ']
  | cons y xs =>
    rw [monomialDividedDiff_cons_cons, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, add_comm,
      monomialDividedDiff_cons_cons, Finset.mul_sum]
    refine congrArg (monomialDividedDiff d (y :: xs) + ·) (Finset.sum_congr rfl fun k _ => ?_)
    have hsub : d - (k + 1) = d - 1 - k := by omega
    rw [hsub, pow_succ', mul_assoc]

/-- Ring homomorphisms commute with `monomialDividedDiff`. -/
theorem map_monomialDividedDiff (φ : R →+* S) (d : ℕ) (xs : List R) :
    φ (monomialDividedDiff d xs) = monomialDividedDiff d (xs.map φ) := by
  induction d generalizing xs with
  | zero => rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp
  | succ d ih =>
    rcases xs with _ | ⟨x, ys⟩; · simp
    simp only [List.map_cons, monomialDividedDiff_succ_cons, map_add, map_mul, ih]

/-- On two nodes $[a, b]$, $(b - a) \cdot (X^d)[a, b] = b^d - a^d$. -/
theorem sub_mul_monomialDividedDiff_pair (d : ℕ) (a b : R) :
    (b - a) * monomialDividedDiff d [a, b] = b ^ d - a ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [monomialDividedDiff_succ_cons, mul_add, monomialDividedDiff_singleton, ← mul_assoc,
      mul_comm (b - a) a, mul_assoc, ih]; ring

/-- Recursive difference-quotient relation at the head of the node list:
$(b - a) \cdot (X^d)[a, b, xs] = (X^d)[b, xs] - (X^d)[a, xs]$. -/
theorem sub_mul_monomialDividedDiff_cons_cons (d : ℕ) (a b : R) (xs : List R) :
    (b - a) * monomialDividedDiff d (a :: b :: xs) =
      monomialDividedDiff d (b :: xs) - monomialDividedDiff d (a :: xs) := by
  induction d with
  | zero => cases xs <;> simp
  | succ d ih =>
    rw [monomialDividedDiff_succ_cons, monomialDividedDiff_succ_cons (d := d) (x := b),
      monomialDividedDiff_succ_cons (d := d) (x := a), mul_add, ← mul_assoc,
      mul_comm (b - a) a, mul_assoc, ih]; ring

/-- Symmetry of `monomialDividedDiff` under swapping the first two nodes. -/
theorem monomialDividedDiff_swap (d : ℕ) (a b : R) (xs : List R) :
    monomialDividedDiff d (a :: b :: xs) = monomialDividedDiff d (b :: a :: xs) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hdiff := sub_mul_monomialDividedDiff_cons_cons d a b xs
    rw [monomialDividedDiff_succ_cons, monomialDividedDiff_succ_cons, ← ih]
    calc
      monomialDividedDiff d (b :: xs) + a * monomialDividedDiff d (a :: b :: xs)
          = monomialDividedDiff d (a :: xs) +
              (monomialDividedDiff d (b :: xs) - monomialDividedDiff d (a :: xs)) +
              a * monomialDividedDiff d (a :: b :: xs) := by ring
      _ = monomialDividedDiff d (a :: xs) + (b - a) * monomialDividedDiff d (a :: b :: xs) +
              a * monomialDividedDiff d (a :: b :: xs) := by rw [← hdiff]
      _ = monomialDividedDiff d (a :: xs) + b * monomialDividedDiff d (a :: b :: xs) := by ring

/-- Invariance of `monomialDividedDiff` under arbitrary permutations of the node list. -/
theorem monomialDividedDiff_perm {xs ys : List R} (h : xs.Perm ys) (d : ℕ) :
    monomialDividedDiff d xs = monomialDividedDiff d ys := by
  induction h generalizing d with
  | nil => rfl
  | @cons x l₁ l₂ h₁₂ ih =>
    induction d with
    | zero =>
      rcases l₁ with _ | ⟨y₁, t₁⟩; · rw [List.Perm.nil_eq h₁₂]
      rcases l₂ with _ | ⟨y₂, t₂⟩; · have hlen := h₁₂.length_eq; simp at hlen
      simp
    | succ d ihd => rw [monomialDividedDiff_succ_cons, monomialDividedDiff_succ_cons, ih d, ihd]
  | swap x y l => exact monomialDividedDiff_swap d y x l
  | trans _ _ ih₁ ih₂ => exact (ih₁ d).trans (ih₂ d)

/-- Recursive difference-quotient relation at the tail of the node list:
$(b - a) \cdot (X^d)[xs, a, b] = (X^d)[xs, b] - (X^d)[xs, a]$. -/
theorem sub_mul_monomialDividedDiff_append (d : ℕ) (xs : List R) (a b : R) :
    (b - a) * monomialDividedDiff d (xs ++ [a, b]) =
      monomialDividedDiff d (xs ++ [b]) - monomialDividedDiff d (xs ++ [a]) := by
  rw [monomialDividedDiff_perm List.perm_append_comm,
    monomialDividedDiff_perm (List.perm_append_comm : (xs ++ [b]).Perm _),
    monomialDividedDiff_perm (List.perm_append_comm : (xs ++ [a]).Perm _)]
  exact sub_mul_monomialDividedDiff_cons_cons d a b xs

/-- The divided difference of $X^d$ vanishes whenever the number of nodes exceeds $d + 1$. -/
theorem monomialDividedDiff_eq_zero_of_lt {d : ℕ} {xs : List R} (h : d + 1 < xs.length) :
    monomialDividedDiff d xs = 0 := by
  induction d generalizing xs with
  | zero =>
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩; · rfl
    · simp at h
    · simp
  | succ d ih =>
    rcases xs with _ | ⟨x, ys⟩; · rfl
    rw [monomialDividedDiff_succ_cons]
    have hys : d + 1 < ys.length := by simp only [List.length_cons] at h; omega
    have hxys : d + 1 < (x :: ys).length := by simp only [List.length_cons]; omega
    rw [ih hys, ih hxys, mul_zero, add_zero]

/-- On $k + 1$ coincident nodes equal to $r$, $(X^d)[r, \dots, r] = \binom{d}{k} r^{d - k}$. -/
theorem monomialDividedDiff_replicate (d k : ℕ) (r : R) :
    monomialDividedDiff d (List.replicate (k + 1) r) = (d.choose k : R) * r ^ (d - k) := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => change monomialDividedDiff 0 (r :: r :: List.replicate k r) = _; simp
  | succ d ih =>
    cases k with
    | zero => simp
    | succ k =>
      change monomialDividedDiff (d + 1) (r :: List.replicate (k + 1) r) = _
      rw [monomialDividedDiff_succ_cons, ← List.replicate_succ, ih k, ih (k + 1),
        Nat.succ_sub_succ]
      by_cases hkd : k ≤ d
      · rcases eq_or_lt_of_le hkd with rfl | hlt; · simp
        have hpow : r ^ (d - k) = r * r ^ (d - (k + 1)) := by rw [← pow_succ']; congr 1; omega
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, hpow]; ring
      · have hk1 : d < k := Nat.lt_of_not_ge hkd
        have hk2 : d < k + 1 := Nat.lt_succ_of_lt hk1
        have hk3 : d + 1 < k + 1 := Nat.add_lt_add_right hk1 1
        simp [Nat.choose_eq_zero_of_lt hk1, Nat.choose_eq_zero_of_lt hk2,
          Nat.choose_eq_zero_of_lt hk3]

/-- Algebraic divided difference $P[x_1, \dots, x_k]$ of a polynomial $P \in R[X]$ on `xs`. -/
def polyDividedDiff (P : R[X]) (xs : List R) : R := P.sum fun d c => c * monomialDividedDiff d xs

theorem polyDividedDiff_def (P : R[X]) (xs : List R) :
    polyDividedDiff P xs = P.sum fun d c => c * monomialDividedDiff d xs := rfl

@[simp, grind =]
theorem polyDividedDiff_zero (xs : List R) : polyDividedDiff (0 : R[X]) xs = 0 := by
  simp [polyDividedDiff]

@[simp, grind =]
theorem polyDividedDiff_nil (P : R[X]) : polyDividedDiff P [] = 0 := by
  simp [polyDividedDiff, Polynomial.sum_def]

@[simp]
theorem polyDividedDiff_add (P Q : R[X]) (xs : List R) :
    polyDividedDiff (P + Q) xs = polyDividedDiff P xs + polyDividedDiff Q xs :=
  Polynomial.sum_add_index P Q _ (fun _ => by simp) (fun _ _ _ => add_mul _ _ _)

@[simp]
theorem polyDividedDiff_monomial (d : ℕ) (c : R) (xs : List R) :
    polyDividedDiff (Polynomial.monomial d c) xs = c * monomialDividedDiff d xs :=
  Polynomial.sum_monomial_index c _ (by simp)

@[simp]
theorem polyDividedDiff_C_mul (c : R) (P : R[X]) (xs : List R) :
    polyDividedDiff (Polynomial.C c * P) xs = c * polyDividedDiff P xs := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, polyDividedDiff_add, polyDividedDiff_add, ihp, ihq, mul_add]
  | monomial d a =>
    rw [Polynomial.C_mul_monomial, polyDividedDiff_monomial, polyDividedDiff_monomial, mul_assoc]

@[simp]
theorem polyDividedDiff_C (c : R) (xs : List R) :
    polyDividedDiff (Polynomial.C c) xs = c * monomialDividedDiff 0 xs := by
  rw [← Polynomial.monomial_zero_left, polyDividedDiff_monomial]

@[simp]
theorem polyDividedDiff_X_pow (d : ℕ) (xs : List R) :
    polyDividedDiff (X ^ d : R[X]) xs = monomialDividedDiff d xs := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, polyDividedDiff_monomial, one_mul]

@[simp]
theorem polyDividedDiff_X (xs : List R) :
    polyDividedDiff (X : R[X]) xs = monomialDividedDiff 1 xs := by
  simpa using polyDividedDiff_X_pow 1 xs

@[simp]
theorem polyDividedDiff_neg (P : R[X]) (xs : List R) :
    polyDividedDiff (-P) xs = -polyDividedDiff P xs := by
  rw [← neg_one_mul, ← Polynomial.C_1, ← Polynomial.C_neg, polyDividedDiff_C_mul]; ring

@[simp]
theorem polyDividedDiff_sub (P Q : R[X]) (xs : List R) :
    polyDividedDiff (P - Q) xs = polyDividedDiff P xs - polyDividedDiff Q xs := by
  rw [sub_eq_add_neg, polyDividedDiff_add, polyDividedDiff_neg, ← sub_eq_add_neg]

/-- Expansion of `polyDividedDiff P xs` over `Finset.range N` whenever `P.natDegree < N`. -/
theorem polyDividedDiff_eq_sum_range (P : R[X]) (xs : List R) {N : ℕ} (hP : P.natDegree < N) :
    polyDividedDiff P xs = ∑ d ∈ Finset.range N, P.coeff d * monomialDividedDiff d xs :=
  Polynomial.sum_over_range' P (f := fun d c => c * monomialDividedDiff d xs)
    (fun _ => zero_mul _) N hP

/-- On a single node $[x]$, the divided difference $P[x]$ is the evaluation $P(x)$. -/
@[simp, grind =]
theorem polyDividedDiff_singleton (P : R[X]) (x : R) : polyDividedDiff P [x] = P.eval x := by
  simp [polyDividedDiff, Polynomial.eval_eq_sum]

/-- Invariance of `polyDividedDiff` under arbitrary permutations of the node list. -/
theorem polyDividedDiff_perm (P : R[X]) {xs ys : List R} (h : xs.Perm ys) :
    polyDividedDiff P xs = polyDividedDiff P ys := by
  simp only [polyDividedDiff, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun d _ => by rw [monomialDividedDiff_perm h]

/-- Recursive difference-quotient relation for polynomial divided differences at the head of the
node list: $(b - a) \cdot P[a, b, xs] = P[b, xs] - P[a, xs]$. -/
theorem sub_mul_polyDividedDiff_cons_cons (P : R[X]) (a b : R) (xs : List R) :
    (b - a) * polyDividedDiff P (a :: b :: xs) =
      polyDividedDiff P (b :: xs) - polyDividedDiff P (a :: xs) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [polyDividedDiff_add, mul_add]; rw [ihp, ihq]; ring
  | monomial d c =>
    simp only [polyDividedDiff_monomial]
    calc
      (b - a) * (c * monomialDividedDiff d (a :: b :: xs))
          = c * ((b - a) * monomialDividedDiff d (a :: b :: xs)) := by ring
      _ = c * (monomialDividedDiff d (b :: xs) - monomialDividedDiff d (a :: xs)) := by
          rw [sub_mul_monomialDividedDiff_cons_cons]
      _ = c * monomialDividedDiff d (b :: xs) - c * monomialDividedDiff d (a :: xs) := by ring

/-- Recursive difference-quotient relation at the tail of the node list:
$(b - a) \cdot P[xs, a, b] = P[xs, b] - P[xs, a]$. -/
theorem sub_mul_polyDividedDiff_append (P : R[X]) (xs : List R) (a b : R) :
    (b - a) * polyDividedDiff P (xs ++ [a, b]) =
      polyDividedDiff P (xs ++ [b]) - polyDividedDiff P (xs ++ [a]) := by
  rw [polyDividedDiff_perm P List.perm_append_comm,
    polyDividedDiff_perm P (List.perm_append_comm : (xs ++ [b]).Perm _),
    polyDividedDiff_perm P (List.perm_append_comm : (xs ++ [a]).Perm _)]
  exact sub_mul_polyDividedDiff_cons_cons P a b xs

/-- Over a field, when $b \ne a$, $P[xs, a, b] = (P[xs, b] - P[xs, a]) / (b - a)$. -/
theorem polyDividedDiff_append_eq_div (P : K[X]) (xs : List K) {a b : K} (hab : b ≠ a) :
    polyDividedDiff P (xs ++ [a, b]) =
      (polyDividedDiff P (xs ++ [b]) - polyDividedDiff P (xs ++ [a])) / (b - a) := by
  rw [eq_div_iff (sub_ne_zero.mpr hab), mul_comm, sub_mul_polyDividedDiff_append]

private lemma iterate_derivative_add (k : ℕ) (p q : R[X]) :
    (Polynomial.derivative^[k] (p + q)) =
      (Polynomial.derivative^[k] p) + (Polynomial.derivative^[k] q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma iterate_derivative_C_mul (k : ℕ) (c : R) (p : R[X]) :
    (Polynomial.derivative^[k] (Polynomial.C c * p)) =
      Polynomial.C c * (Polynomial.derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
      Function.iterate_succ_apply']

/-- The $k$-th iterated derivative of $X^d$ equals $k! \binom{d}{k} X^{d - k}$. -/
theorem iterate_derivative_X_pow_eq (d k : ℕ) :
    (Polynomial.derivative^[k] (X ^ d : R[X])) =
      Polynomial.C ((k.factorial : R) * (d.choose k : R)) * X ^ (d - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hnat : k.factorial * d.choose k * (d - k) = (k + 1).factorial * d.choose (k + 1) := by
      rw [mul_assoc, ← Nat.choose_succ_right_eq d k, Nat.factorial_succ]; ring
    have hcast : ((k.factorial : R) * (d.choose k : R)) * ((d - k : ℕ) : R) =
        (((k + 1).factorial : R) * (d.choose (k + 1) : R)) := by
      have h1 := congrArg (Nat.cast : ℕ → R) hnat; push_cast at h1; exact h1
    rw [← mul_assoc, ← Polynomial.C_mul, hcast, Nat.sub_sub]

/-- Evaluating the $k$-th iterated derivative of $X^d$ at $r$ gives $k! \binom{d}{k} r^{d - k}$. -/
theorem eval_iterate_derivative_X_pow (d k : ℕ) (r : R) :
    (Polynomial.derivative^[k] (X ^ d : R[X])).eval r =
      (k.factorial : R) * ((d.choose k : R) * r ^ (d - k)) := by
  rw [iterate_derivative_X_pow_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_assoc]

/-- Stoer–Bulirsch confluent divided-difference identity over any commutative ring:
$k! \cdot P[\underbrace{r, \dots, r}_{k + 1}] = P^{(k)}(r)$. -/
theorem factorial_mul_polyDividedDiff_replicate (P : R[X]) (k : ℕ) (r : R) :
    (k.factorial : R) * polyDividedDiff P (List.replicate (k + 1) r) =
      (Polynomial.derivative^[k] P).eval r := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [polyDividedDiff_add, mul_add, ihp, ihq, iterate_derivative_add, Polynomial.eval_add]
  | monomial d c =>
    rw [polyDividedDiff_monomial, monomialDividedDiff_replicate,
      ← Polynomial.C_mul_X_pow_eq_monomial, iterate_derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, eval_iterate_derivative_X_pow]; ring

/-- Stoer–Bulirsch confluent divided-difference formula over a field of characteristic zero:
$P[\underbrace{r, \dots, r}_{k + 1}] = P^{(k)}(r) / k!$. -/
theorem polyDividedDiff_replicate_eq_div [CharZero K] (P : K[X]) (k : ℕ) (r : K) :
    polyDividedDiff P (List.replicate (k + 1) r) =
      (Polynomial.derivative^[k] P).eval r / (k.factorial : K) := by
  have hfact : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hfact, mul_comm, factorial_mul_polyDividedDiff_replicate]

/-! ### Part 3: Newton Divided-Difference Column Factorization & Confluent Vandermonde -/

/-- Upper-triangular Newton transition matrix for $\beta : \mathrm{Fin}\ \mu \to R$, with entry
$\prod_{p < k} (\beta_q - \beta_p)$ for $k \le q$ and $0$ for $k > q$. -/
def newtonTransitionMatrix {μ : ℕ} (β : Fin μ → R) : Matrix (Fin μ) (Fin μ) R :=
  Matrix.of fun k q => if k ≤ q then ∏ p ∈ Finset.Iio k, (β q - β p) else 0

@[simp, grind =]
theorem newtonTransitionMatrix_apply {μ : ℕ} (β : Fin μ → R) (k q : Fin μ) :
    newtonTransitionMatrix β k q = if k ≤ q then ∏ p ∈ Finset.Iio k, (β q - β p) else 0 := rfl

theorem newtonTransitionMatrix_isUpperTriangular {μ : ℕ} (β : Fin μ → R) :
    (newtonTransitionMatrix β).IsUpperTriangular :=
  fun _ _ hqk => ite_eq_right (not_le_of_gt hqk)

theorem det_newtonTransitionMatrix {μ : ℕ} (β : Fin μ → R) :
    (newtonTransitionMatrix β).det = ∏ q : Fin μ, ∏ p ∈ Finset.Iio q, (β q - β p) := by
  rw [Matrix.det_of_isUpperTriangular (newtonTransitionMatrix_isUpperTriangular β)]
  exact Finset.prod_congr rfl fun q _ => by simp [newtonTransitionMatrix]

private lemma newton_telescope_aux {μ : ℕ} (β : Fin μ → R) (P : R[X]) (q : Fin μ) :
    ∀ m ≤ q.1,
      (∑ k ∈ Finset.range m,
          (∏ p ∈ Finset.range k, (β q - if h : p < μ then β ⟨p, h⟩ else 0)) *
            polyDividedDiff P ((List.ofFn β).take (k + 1))) +
        (∏ p ∈ Finset.range m, (β q - if h : p < μ then β ⟨p, h⟩ else 0)) *
          polyDividedDiff P ((List.ofFn β).take m ++ [β q]) = P.eval (β q) := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ q.1 := Nat.le_of_succ_le hm
    have hm_lt : m < μ := Nat.lt_of_le_of_lt hm_le q.2
    rw [← ih hm_le, Finset.sum_range_succ, Finset.prod_range_succ]
    have htake : (List.ofFn β).take (m + 1) = (List.ofFn β).take m ++ [β ⟨m, hm_lt⟩] := by
      have hlen : m < (List.ofFn β).length := by simp [hm_lt]
      rw [← List.take_concat_get' (List.ofFn β) m hlen, List.getElem_ofFn]
    have hstep : (β q - β ⟨m, hm_lt⟩) *
        polyDividedDiff P ((List.ofFn β).take (m + 1) ++ [β q]) =
        polyDividedDiff P ((List.ofFn β).take m ++ [β q]) -
          polyDividedDiff P ((List.ofFn β).take (m + 1)) := by
      rw [htake, List.append_assoc]
      exact sub_mul_polyDividedDiff_append P ((List.ofFn β).take m) (β ⟨m, hm_lt⟩) (β q)
    rw [dite_eq_left hm_lt]
    set S := ∑ k ∈ Finset.range m,
      (∏ p ∈ Finset.range k, (β q - if h : p < μ then β ⟨p, h⟩ else 0)) *
        polyDividedDiff P ((List.ofFn β).take (k + 1))
    set B := ∏ p ∈ Finset.range m, (β q - if h : p < μ then β ⟨p, h⟩ else 0)
    calc
      S + B * polyDividedDiff P ((List.ofFn β).take (m + 1)) +
          B * (β q - β ⟨m, hm_lt⟩) * polyDividedDiff P ((List.ofFn β).take (m + 1) ++ [β q])
          = S + B * (polyDividedDiff P ((List.ofFn β).take (m + 1)) +
              (β q - β ⟨m, hm_lt⟩) *
                polyDividedDiff P ((List.ofFn β).take (m + 1) ++ [β q])) := by ring
      _ = S + B * polyDividedDiff P ((List.ofFn β).take m ++ [β q]) := by rw [hstep, add_sub_cancel]

/-- Newton's divided-difference interpolation identity for $\beta : \mathrm{Fin}\ \mu \to R$:
$P(\beta_q) = \sum_{k \le q} \left(\prod_{p < k} (\beta_q - \beta_p)\right)
P[\beta_0, \dots, \beta_k]$. -/
theorem poly_eval_eq_sum_newtonTransition {μ : ℕ} (β : Fin μ → R) (P : R[X]) (q : Fin μ) :
    P.eval (β q) =
      ∑ k : Fin μ,
        polyDividedDiff P ((List.ofFn β).take (k.1 + 1)) * newtonTransitionMatrix β k q := by
  have haux := newton_telescope_aux β P q q.1 (le_refl q.1)
  have htake_q : (List.ofFn β).take q.1 ++ [β q] = (List.ofFn β).take (q.1 + 1) := by
    have hlen : q.1 < (List.ofFn β).length := by simp [q.2]
    rw [← List.take_concat_get' (List.ofFn β) q.1 hlen, List.getElem_ofFn]
  rw [htake_q, ← Finset.sum_range_succ] at haux; rw [← haux]
  have hfilter :
      (∑ k : Fin μ,
          polyDividedDiff P ((List.ofFn β).take (k.1 + 1)) * newtonTransitionMatrix β k q) =
        ∑ k ∈ Finset.Iic q, (∏ p ∈ Finset.Iio k, (β q - β p)) *
          polyDividedDiff P ((List.ofFn β).take (k.1 + 1)) := by
    have hIic : Finset.Iic q = Finset.univ.filter (fun k : Fin μ => k ≤ q) := by ext k; simp
    rw [hIic, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [newtonTransitionMatrix_apply]; split_ifs <;> ring
  rw [hfilter]
  refine (Finset.sum_bij (fun (k : Fin μ) _ => k.1) ?_ ?_ ?_ ?_).symm
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hk)))
  · intro _ _ _ _ h12; exact Fin.ext h12
  · intro j hj
    have hj_le : j ≤ q.1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact ⟨⟨j, Nat.lt_of_le_of_lt hj_le q.2⟩, Finset.mem_Iic.mpr hj_le, rfl⟩
  · intro k _
    refine congrArg (· * polyDividedDiff P ((List.ofFn β).take (k.1 + 1))) ?_
    refine Finset.prod_bij (fun (p : Fin μ) _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hp))
    · intro _ _ _ _ h12; exact Fin.ext h12
    · intro j hj; have hj_lt : j < k.1 := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_trans hj_lt k.2⟩, Finset.mem_Iio.mpr hj_lt, rfl⟩
    · intro p _; rw [dite_eq_left p.2]

/-! ### Block Indexing Equivalence `(Σ i : Fin m, Fin (μ i)) ≃ Fin (∑ i, μ i)` -/

private lemma blockOffset_add_lt {m : ℕ} (μ : Fin m → ℕ) (p : Σ i : Fin m, Fin (μ i)) :
    (∑ j ∈ Finset.Iio p.1, μ j) + p.2.1 < ∑ j : Fin m, μ j := by
  have hsum := Finset.sum_le_sum_of_subset (f := μ) (Finset.subset_univ (insert p.1 (Iio p.1)))
  rw [Finset.sum_insert Finset.notMem_Iio_self, add_comm (μ p.1)] at hsum
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _) hsum

private lemma blockOffset_add_lt_of_fst_lt {m : ℕ} (μ : Fin m → ℕ)
    {p q : Σ i : Fin m, Fin (μ i)} (h : p.1 < q.1) :
    (∑ j ∈ Finset.Iio p.1, μ j) + p.2.1 < (∑ j ∈ Finset.Iio q.1, μ j) + q.2.1 := by
  have hsub : insert p.1 (Finset.Iio p.1) ⊆ Finset.Iio q.1 := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_Iio.mpr h
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hj) h)
  have hsum := Finset.sum_le_sum_of_subset (f := μ) hsub
  rw [Finset.sum_insert Finset.notMem_Iio_self, add_comm (μ p.1)] at hsum
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _) (le_trans hsum (Nat.le_add_right _ _))

/-- Canonical order-preserving map from `(Σ i : Fin m, Fin (μ i))` to `Fin (∑ i, μ i)`. -/
def blockFinToFun {m : ℕ} (μ : Fin m → ℕ) (p : Σ i : Fin m, Fin (μ i)) : Fin (∑ i : Fin m, μ i) :=
  ⟨(∑ j ∈ Finset.Iio p.1, μ j) + p.2.1, by exact blockOffset_add_lt μ p⟩

theorem blockFinToFun_lt_iff {m : ℕ} (μ : Fin m → ℕ) (p q : Σ i : Fin m, Fin (μ i)) :
    blockFinToFun μ p < blockFinToFun μ q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) := by
  rcases p with ⟨i, p₂⟩; rcases q with ⟨j, q₂⟩
  refine ⟨fun h => ?_, ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Or.inl hlt
    · change (∑ k ∈ Finset.Iio i, μ k) + p₂.1 < (∑ k ∈ Finset.Iio i, μ k) + q₂.1 at h
      exact Or.inr ⟨rfl, Nat.lt_of_add_lt_add_left h⟩
    · exact False.elim (lt_asymm h (blockOffset_add_lt_of_fst_lt μ hgt))
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact blockOffset_add_lt_of_fst_lt μ hlt
    · dsimp at heq; subst heq; exact Nat.add_lt_add_left hlt _

private lemma blockFinToFun_bijective {m : ℕ} (μ : Fin m → ℕ) :
    Function.Bijective (blockFinToFun μ) := by
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun p q hpq => ?_, by simp⟩
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact False.elim ((ne_of_lt (blockOffset_add_lt_of_fst_lt μ hlt)) (congrArg Fin.val hpq))
  · rcases p with ⟨i, p₂⟩; rcases q with ⟨j, q₂⟩
    dsimp at heq; subst heq; have hval := congrArg Fin.val hpq; dsimp [blockFinToFun] at hval
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
  · exact False.elim ((ne_of_gt (blockOffset_add_lt_of_fst_lt μ hgt)) (congrArg Fin.val hpq))

/-- Canonical order-preserving equivalence `(Σ i : Fin m, Fin (μ i)) ≃ Fin (∑ i, μ i)`. -/
noncomputable def blockFinEquiv {m : ℕ} (μ : Fin m → ℕ) :
    (Σ i : Fin m, Fin (μ i)) ≃ Fin (∑ i : Fin m, μ i) :=
  Equiv.ofBijective (blockFinToFun μ) (by exact blockFinToFun_bijective μ)

theorem blockFinEquiv_apply {m : ℕ} (μ : Fin m → ℕ) (p : Σ i : Fin m, Fin (μ i)) :
    blockFinEquiv μ p = blockFinToFun μ p := rfl

@[simp]
theorem val_blockFinEquiv {m : ℕ} (μ : Fin m → ℕ) (p : Σ i : Fin m, Fin (μ i)) :
    (blockFinEquiv μ p : ℕ) = (∑ j ∈ Finset.Iio p.1, μ j) + p.2.1 := rfl

theorem blockFinEquiv_lt_iff {m : ℕ} (μ : Fin m → ℕ) (p q : Σ i : Fin m, Fin (μ i)) :
    blockFinEquiv μ p < blockFinEquiv μ q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) := blockFinToFun_lt_iff μ p q

/-! ### Block Divided-Difference Vandermonde Matrix and Confluent Vandermonde Determinant -/

/-- Divided-difference Vandermonde matrix on $m$ node blocks
$\alpha : (\Sigma i : \mathrm{Fin}\ m, \mathrm{Fin}\ (\mu_i)) \to R$, whose column
$\langle i, p \rangle$ consists of the divided differences of $X^{N - 1 - d}$ on
$[\alpha_{i, 0}, \dots, \alpha_{i, p}]$. -/
def blockDividedDiffVandermonde {m : ℕ} (μ : Fin m → ℕ) (α : (Σ i : Fin m, Fin (μ i)) → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Σ i : Fin m, Fin (μ i)) R :=
  Matrix.of fun d p =>
    monomialDividedDiff (d.rev : ℕ)
      ((List.ofFn (fun s : Fin (μ p.1) => α ⟨p.1, s⟩)).take (p.2.1 + 1))

/-- Square divided-difference Vandermonde matrix indexed by `Fin (∑ i, μ i)`. -/
noncomputable def dividedDiffVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ)
    (α : (Σ i : Fin m, Fin (μ i)) → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Fin (∑ i : Fin m, μ i)) R :=
  (blockDividedDiffVandermonde μ α).submatrix id (blockFinEquiv μ).symm

/-- Block-diagonal Newton transition matrix across all $m$ clusters. -/
def blockNewtonTransition {m : ℕ} (μ : Fin m → ℕ) (α : (Σ i : Fin m, Fin (μ i)) → R) :
    Matrix (Σ i : Fin m, Fin (μ i)) (Σ i : Fin m, Fin (μ i)) R :=
  Matrix.blockDiagonal' fun i => newtonTransitionMatrix (fun s : Fin (μ i) => α ⟨i, s⟩)

/-- Square Newton transition matrix on `Fin (∑ i, μ i)` reindexed via `blockFinEquiv μ`. -/
noncomputable def blockNewtonTransitionMatrix {m : ℕ} (μ : Fin m → ℕ)
    (α : (Σ i : Fin m, Fin (μ i)) → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Fin (∑ i : Fin m, μ i)) R :=
  (blockNewtonTransition μ α).submatrix (blockFinEquiv μ).symm (blockFinEquiv μ).symm

theorem blockNewtonTransitionMatrix_isUpperTriangular {m : ℕ} (μ : Fin m → ℕ)
    (α : (Σ i : Fin m, Fin (μ i)) → R) :
    (blockNewtonTransitionMatrix μ α).IsUpperTriangular := by
  intro a b hba
  obtain ⟨⟨i₁, p₁⟩, rfl⟩ := (blockFinEquiv μ).surjective a
  obtain ⟨⟨i₂, p₂⟩, rfl⟩ := (blockFinEquiv μ).surjective b
  simp only [blockNewtonTransitionMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    blockNewtonTransition]
  change blockFinEquiv μ ⟨i₂, p₂⟩ < blockFinEquiv μ ⟨i₁, p₁⟩ at hba
  rw [blockFinEquiv_lt_iff] at hba
  rcases hba with hlt | ⟨heq, hlt⟩
  · exact Matrix.blockDiagonal'_apply_ne
      (fun i => newtonTransitionMatrix (fun s : Fin (μ i) => α ⟨i, s⟩)) p₁ p₂ (ne_of_gt hlt)
  · dsimp at heq; subst heq; rw [Matrix.blockDiagonal'_apply_eq]
    exact newtonTransitionMatrix_isUpperTriangular _ hlt

theorem det_blockNewtonTransitionMatrix {m : ℕ} (μ : Fin m → ℕ)
    (α : (Σ i : Fin m, Fin (μ i)) → R) :
    (blockNewtonTransitionMatrix μ α).det =
      ∏ i : Fin m, ∏ q : Fin (μ i), ∏ p ∈ Finset.Iio q, (α ⟨i, q⟩ - α ⟨i, p⟩) := by
  rw [Matrix.det_of_isUpperTriangular (blockNewtonTransitionMatrix_isUpperTriangular μ α),
    ← Equiv.prod_comp (blockFinEquiv μ)]
  simp only [blockNewtonTransitionMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    blockNewtonTransition, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
  rw [Matrix.blockDiagonal'_apply_eq]; simp [newtonTransitionMatrix]

/-- Multiplying the block divided-difference Vandermonde matrix by the block-diagonal Newton
transition matrix recovers the descending Vandermonde matrix on the flattened node tuple. -/
theorem descVandermondeMatrix_eq_dividedDiff_mul_newton {m : ℕ} (μ : Fin m → ℕ)
    (α : (Σ i : Fin m, Fin (μ i)) → R) :
    descVandermondeMatrix (α ∘ (blockFinEquiv μ).symm) =
      dividedDiffVandermondeMatrix μ α * blockNewtonTransitionMatrix μ α := by
  ext d b; obtain ⟨⟨i₀, q⟩, rfl⟩ := (blockFinEquiv μ).surjective b
  simp only [descVandermondeMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Matrix.mul_apply]
  rw [← Equiv.sum_comp (blockFinEquiv μ)]
  have hsum :
      (∑ p : Σ i : Fin m, Fin (μ i),
          dividedDiffVandermondeMatrix μ α d (blockFinEquiv μ p) *
            blockNewtonTransitionMatrix μ α (blockFinEquiv μ p) (blockFinEquiv μ ⟨i₀, q⟩)) =
        ∑ p : Σ i : Fin m, Fin (μ i),
          blockDividedDiffVandermonde μ α d p * blockNewtonTransition μ α p ⟨i₀, q⟩ :=
    Finset.sum_congr rfl fun p _ => by
      simp [dividedDiffVandermondeMatrix, blockNewtonTransitionMatrix]
  rw [hsum, Fintype.sum_sigma]; symm; rw [Finset.sum_eq_single i₀]
  · have hnewton := poly_eval_eq_sum_newtonTransition (fun s : Fin (μ i₀) => α ⟨i₀, s⟩)
      (X ^ (d.rev : ℕ) : R[X]) q
    simp only [Polynomial.eval_pow, Polynomial.eval_X, polyDividedDiff_X_pow] at hnewton
    rw [hnewton]
    exact Finset.sum_congr rfl fun p _ => by
      simp [blockDividedDiffVandermonde, blockNewtonTransition]
  · intro j _ hji; refine Finset.sum_eq_zero fun p _ => ?_
    simp only [blockNewtonTransition]
    rw [Matrix.blockDiagonal'_apply_ne
      (fun i => newtonTransitionMatrix (fun s : Fin (μ i) => α ⟨i, s⟩)) p q hji, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i₀))

private lemma within_block_prod_sign {k : ℕ} (β : Fin k → R) :
    (∏ p : Fin k, ∏ q ∈ Finset.Ioi p, (β p - β q)) =
      (-1 : R) ^ (k * (k - 1) / 2) * ∏ q : Fin k, ∏ p ∈ Finset.Iio q, (β q - β p) := by
  have hswap : (∏ p : Fin k, ∏ q ∈ Finset.Ioi p, (β p - β q)) =
      ∏ q : Fin k, ∏ p ∈ Finset.Iio q, (β p - β q) := by
    simp_rw [fin_Ioi_eq_filter, fin_Iio_eq_filter, Finset.prod_filter]; exact Finset.prod_comm
  rw [hswap]
  have hneg : ∀ q : Fin k, (∏ p ∈ Finset.Iio q, (β p - β q)) =
      (-1 : R) ^ q.1 * ∏ p ∈ Finset.Iio q, (β q - β p) := fun q => by
    have h1 : (∏ p ∈ Finset.Iio q, (β p - β q)) =
        ∏ p ∈ Finset.Iio q, ((-1 : R) * (β q - β p)) :=
      Finset.prod_congr rfl fun p _ => by ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  simp_rw [hneg, Finset.prod_mul_distrib]; refine congrArg (· * _) ?_
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i) k, Finset.sum_range_id]

private lemma descVandermondeDet_block_split {m : ℕ} (μ : Fin m → ℕ)
    (α : (Σ i : Fin m, Fin (μ i)) → R) :
    descVandermondeDet (α ∘ (blockFinEquiv μ).symm) =
      ((∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          ∏ p : Fin (μ i), ∏ q : Fin (μ j), (α ⟨i, p⟩ - α ⟨j, q⟩)) *
        (blockNewtonTransitionMatrix μ α).det := by
  rw [descVandermondeDet_eq_prod, det_blockNewtonTransitionMatrix]
  simp_rw [fin_Ioi_eq_filter (n := ∑ i, μ i), Finset.prod_filter]
  rw [← Equiv.prod_comp (blockFinEquiv μ)]
  conv_lhs => arg 2; ext p; rw [← Equiv.prod_comp (blockFinEquiv μ)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, blockFinEquiv_lt_iff]
  simp_rw [Fintype.prod_sigma]; conv_lhs => arg 2; ext i; rw [Finset.prod_comm]
  have hrow : ∀ i : Fin m,
      (∏ j : Fin m, ∏ p : Fin (μ i), ∏ q : Fin (μ j),
          if i < j ∨ i = j ∧ p.1 < q.1 then α ⟨i, p⟩ - α ⟨j, q⟩ else 1) =
        (∏ p : Fin (μ i), ∏ q ∈ Finset.Ioi p, (α ⟨i, p⟩ - α ⟨i, q⟩)) *
          ∏ j ∈ Finset.Ioi i, ∏ p : Fin (μ i), ∏ q : Fin (μ j), (α ⟨i, p⟩ - α ⟨j, q⟩) := by
    intro i; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [fin_Ioi_eq_filter, Finset.prod_filter]
      exact Finset.prod_congr rfl fun q _ => by simp [Fin.val_fin_lt]
    · symm
      have hIoi_eq :
          (∏ j ∈ Finset.Ioi i, ∏ p : Fin (μ i), ∏ q : Fin (μ j), (α ⟨i, p⟩ - α ⟨j, q⟩)) =
            ∏ j ∈ Finset.Ioi i, ∏ p : Fin (μ i), ∏ q : Fin (μ j),
              if i < j ∨ i = j ∧ p.1 < q.1 then α ⟨i, p⟩ - α ⟨j, q⟩ else 1 :=
        Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun _ _ =>
          Finset.prod_congr rfl fun _ _ => (ite_eq_left (Or.inl (Finset.mem_Ioi.mp hj))).symm
      rw [hIoi_eq]; refine Finset.prod_subset (fun j hj => ?_) (fun j hj hnot => ?_)
      · exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_Ioi.mp hj), Finset.mem_univ j⟩
      · have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hnotlt : ¬(i < j) := fun h => hnot (Finset.mem_Ioi.mpr h)
        refine Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => ?_
        exact ite_eq_right fun h => h.elim hnotlt fun h2 => hjne h2.1.symm
  simp_rw [hrow, within_block_prod_sign, Finset.prod_mul_distrib]; ring

/-- Universal determinant formula for the block divided-difference Vandermonde matrix over any
commutative ring. -/
theorem det_dividedDiffVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ)
    (α : (Σ i : Fin m, Fin (μ i)) → R) :
    (dividedDiffVandermondeMatrix μ α).det =
      (∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          ∏ p : Fin (μ i), ∏ q : Fin (μ j), (α ⟨i, p⟩ - α ⟨j, q⟩) := by
  let P := MvPolynomial (Σ i : Fin m, Fin (μ i)) ℤ
  let Xv : (Σ i : Fin m, Fin (μ i)) → P := MvPolynomial.X
  have hrel : (dividedDiffVandermondeMatrix μ Xv).det *
      (blockNewtonTransitionMatrix μ Xv).det =
      ((∏ i : Fin m, (-1 : P) ^ (μ i * (μ i - 1) / 2)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          ∏ p : Fin (μ i), ∏ q : Fin (μ j), (Xv ⟨i, p⟩ - Xv ⟨j, q⟩)) *
        (blockNewtonTransitionMatrix μ Xv).det := by
    rw [← Matrix.det_mul, ← descVandermondeMatrix_eq_dividedDiff_mul_newton,
      ← descVandermondeDet_def, descVandermondeDet_block_split]
  have hU_ne : (blockNewtonTransitionMatrix μ Xv).det ≠ 0 := by
    rw [det_blockNewtonTransitionMatrix, Finset.prod_ne_zero_iff]
    intro i _; rw [Finset.prod_ne_zero_iff]; intro q _; rw [Finset.prod_ne_zero_iff]; intro p hp
    have hpq : (⟨i, q⟩ : Σ i : Fin m, Fin (μ i)) ≠ ⟨i, p⟩ := fun h =>
      (ne_of_lt (Finset.mem_Iio.mp hp)) (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
    exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hpq)
  have hdetP := mul_right_cancel₀ hU_ne hrel
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) α
  have hφX : ∀ x : Σ i : Fin m, Fin (μ i), φ (Xv x) = α x :=
    fun x => MvPolynomial.eval₂Hom_X' (Int.castRingHom R) α x
  have hmap : φ.mapMatrix (dividedDiffVandermondeMatrix μ Xv) =
      dividedDiffVandermondeMatrix μ α := by
    ext d b; obtain ⟨⟨i, p⟩, rfl⟩ := (blockFinEquiv μ).surjective b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, dividedDiffVandermondeMatrix,
      Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, blockDividedDiffVandermonde,
      Matrix.of_apply, map_monomialDividedDiff]
    rw [List.map_take, List.map_ofFn]
    have hcomp : ((φ ∘ fun s : Fin (μ i) => Xv ⟨i, s⟩)) = fun s : Fin (μ i) => α ⟨i, s⟩ := by
      ext s; exact hφX ⟨i, s⟩
    rw [hcomp]
  have hφ := congrArg φ hdetP
  rw [RingHom.map_det, hmap] at hφ; rw [hφ]; simp [hφX]

/-- Confluent Vandermonde matrix with columns indexed by `(Σ i : Fin m, Fin (μ i))`, where
row $d$ and column $\langle j, \ell \rangle$ has entry
$(X^{N - 1 - d})[\underbrace{r_j, \dots, r_j}_{\ell + 1}]$. -/
def confluentVandermondeBlockMatrix {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Σ i : Fin m, Fin (μ i)) R :=
  Matrix.of fun i p => monomialDividedDiff (i.rev : ℕ) (List.replicate (p.2.1 + 1) (r p.1))

/-- Square confluent Vandermonde matrix indexed by `Fin (∑ i : Fin m, μ i)`. -/
noncomputable def confluentVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Fin (∑ i : Fin m, μ i)) R :=
  (confluentVandermondeBlockMatrix μ r).submatrix id (blockFinEquiv μ).symm

@[simp, grind =]
theorem confluentVandermondeBlockMatrix_apply {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R)
    (i : Fin (∑ i : Fin m, μ i)) (p : Σ i : Fin m, Fin (μ i)) :
    confluentVandermondeBlockMatrix μ r i p =
      monomialDividedDiff (i.rev : ℕ) (List.replicate (p.2.1 + 1) (r p.1)) := rfl

theorem confluentVandermondeBlockMatrix_apply_eq_choose {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R)
    (i : Fin (∑ i : Fin m, μ i)) (p : Σ i : Fin m, Fin (μ i)) :
    confluentVandermondeBlockMatrix μ r i p =
      ((i.rev : ℕ).choose p.2.1 : R) * (r p.1) ^ ((i.rev : ℕ) - p.2.1) :=
  monomialDividedDiff_replicate (i.rev : ℕ) p.2.1 (r p.1)

@[simp]
theorem confluentVandermondeMatrix_apply_blockFinEquiv {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R)
    (i : Fin (∑ i : Fin m, μ i)) (p : Σ i : Fin m, Fin (μ i)) :
    confluentVandermondeMatrix μ r i (blockFinEquiv μ p) =
      monomialDividedDiff (i.rev : ℕ) (List.replicate (p.2.1 + 1) (r p.1)) := by
  simp [confluentVandermondeMatrix]

theorem confluentVandermondeMatrix_eq_dividedDiffVandermondeMatrix {m : ℕ}
    (μ : Fin m → ℕ) (r : Fin m → R) :
    confluentVandermondeMatrix μ r = dividedDiffVandermondeMatrix μ (fun p => r p.1) := by
  ext d b; obtain ⟨⟨i, p⟩, rfl⟩ := (blockFinEquiv μ).surjective b
  simp only [confluentVandermondeMatrix, dividedDiffVandermondeMatrix, Matrix.submatrix_apply,
    id_eq, Equiv.symm_apply_apply, confluentVandermondeBlockMatrix, blockDividedDiffVandermonde,
    Matrix.of_apply, List.ofFn_const, List.take_replicate,
    Nat.min_eq_left (Nat.succ_le_of_lt p.2)]

/-- Confluent Vandermonde Determinant Theorem:
$\det(\mathrm{confluentVandermondeMatrix}\ \mu\ r) =
\left(\prod_{i} (-1)^{\mu_i(\mu_i - 1)/2}\right) \prod_{i < j} (r_i - r_j)^{\mu_i \mu_j}$. -/
theorem det_confluentVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R) :
    (confluentVandermondeMatrix μ r).det =
      (∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j) := by
  rw [confluentVandermondeMatrix_eq_dividedDiffVandermondeMatrix,
    det_dividedDiffVandermondeMatrix]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
  simp [Finset.prod_const, ← pow_mul, mul_comm]

/-- Derivative-scaled confluent Vandermonde matrix with columns indexed by
`(Σ i : Fin m, Fin (μ i))` and entry $(X^{N - 1 - d})^{(\ell)}(r_j)$. -/
noncomputable def derivConfluentVandermondeBlockMatrix {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Σ i : Fin m, Fin (μ i)) R :=
  Matrix.of fun i p => (Polynomial.derivative^[p.2.1] (X ^ (i.rev : ℕ) : R[X])).eval (r p.1)

/-- Square derivative-scaled confluent Vandermonde matrix indexed by `Fin (∑ i : Fin m, μ i)`. -/
noncomputable def derivConfluentVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R) :
    Matrix (Fin (∑ i : Fin m, μ i)) (Fin (∑ i : Fin m, μ i)) R :=
  (derivConfluentVandermondeBlockMatrix μ r).submatrix id (blockFinEquiv μ).symm

@[simp, grind =]
theorem derivConfluentVandermondeBlockMatrix_apply {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R)
    (i : Fin (∑ i : Fin m, μ i)) (p : Σ i : Fin m, Fin (μ i)) :
    derivConfluentVandermondeBlockMatrix μ r i p =
      (Polynomial.derivative^[p.2.1] (X ^ (i.rev : ℕ) : R[X])).eval (r p.1) := rfl

theorem derivConfluentVandermondeBlockMatrix_apply_eq_factorial_mul {m : ℕ}
    (μ : Fin m → ℕ) (r : Fin m → R)
    (i : Fin (∑ i : Fin m, μ i)) (p : Σ i : Fin m, Fin (μ i)) :
    derivConfluentVandermondeBlockMatrix μ r i p =
      (p.2.1.factorial : R) * confluentVandermondeBlockMatrix μ r i p := by
  rw [derivConfluentVandermondeBlockMatrix_apply, confluentVandermondeBlockMatrix_apply,
    eval_iterate_derivative_X_pow, monomialDividedDiff_replicate]

/-- Determinant of the derivative-scaled confluent Vandermonde matrix. -/
theorem det_derivConfluentVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ) (r : Fin m → R) :
    (derivConfluentVandermondeMatrix μ r).det =
      (∏ i : Fin m, ∏ ℓ : Fin (μ i), (ℓ.1.factorial : R)) *
        ((∏ i : Fin m, (-1 : R) ^ (μ i * (μ i - 1) / 2)) *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ i * μ j)) := by
  have hcol : derivConfluentVandermondeMatrix μ r =
      Matrix.of fun i b =>
        (((blockFinEquiv μ).symm b).2.1.factorial : R) * confluentVandermondeMatrix μ r i b := by
    ext i b; simp only [derivConfluentVandermondeMatrix, confluentVandermondeMatrix,
      Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      derivConfluentVandermondeBlockMatrix_apply_eq_factorial_mul]
  rw [hcol, Matrix.det_mul_row, det_confluentVandermondeMatrix, ← Equiv.prod_comp (blockFinEquiv μ)]
  have hprod :
      (∏ p : Σ i : Fin m, Fin (μ i),
          (((blockFinEquiv μ).symm (blockFinEquiv μ p)).2.1.factorial : R)) =
        ∏ p : Σ i : Fin m, Fin (μ i), (p.2.1.factorial : R) :=
    Finset.prod_congr rfl fun p _ =>
      congrArg (fun q : Σ i : Fin m, Fin (μ i) => (q.2.1.factorial : R))
        ((blockFinEquiv μ).symm_apply_apply p)
  rw [hprod, Fintype.prod_sigma]

/-! ### Coefficient Matrix Factorization of Evaluation and Divided-Difference Matrices -/

/-- The $n \times n$ coefficient matrix $C(G)$ of a vector of $n$ polynomials
$G : \mathrm{Fin}\ n \to R[X]$ of degree $\le n - 1$, with $(i, j)$ entry equal to the
coefficient of $X^{n - 1 - j}$ in $G_i$. -/
def coefMatrix {n : ℕ} (G : Fin n → R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (G i).coeff (j.rev : ℕ)

/-- The determinant polynomial $\mathrm{dp}(G) = \det C(G)$ of $G : \mathrm{Fin}\ n \to R[X]$. -/
def detPoly {n : ℕ} (G : Fin n → R[X]) : R := (coefMatrix G).det

@[simp, grind =]
theorem coefMatrix_apply {n : ℕ} (G : Fin n → R[X]) (i j : Fin n) :
    coefMatrix G i j = (G i).coeff (j.rev : ℕ) := rfl

theorem detPoly_def {n : ℕ} (G : Fin n → R[X]) : detPoly G = (coefMatrix G).det := rfl

private lemma sum_rev_coeff_mul {n : ℕ} (P : R[X]) (f : ℕ → R) :
    (∑ j : Fin n, P.coeff (j.rev : ℕ) * f (j.rev : ℕ)) =
      ∑ d ∈ Finset.range n, P.coeff d * f d := by
  rw [← Equiv.sum_comp Fin.revPerm]; simp only [Fin.revPerm_apply, Fin.rev_rev]
  exact Fin.sum_univ_eq_sum_range (fun d => P.coeff d * f d) n

/-- Multiplying `coefMatrix G` by `descVandermondeMatrix α` yields the polynomial evaluation
matrix $(G_i(\alpha_j))_{i, j}$. -/
theorem coefMatrix_mul_descVandermondeMatrix {n : ℕ} (G : Fin n → R[X])
    (hG : ∀ i, (G i).natDegree < n) (α : Fin n → R) :
    coefMatrix G * descVandermondeMatrix α = Matrix.of fun i j => (G i).eval (α j) := by
  ext i j
  simp only [Matrix.mul_apply, coefMatrix_apply, descVandermondeMatrix_apply, Matrix.of_apply]
  rw [sum_rev_coeff_mul (G i) (fun d => α j ^ d)]
  change (∑ d ∈ Finset.range n, (G i).coeff d * monomialDividedDiff d [α j]) = (G i).eval (α j)
  rw [← polyDividedDiff_eq_sum_range (G i) [α j] (hG i), polyDividedDiff_singleton]

/-- Multiplying `coefMatrix G` by `confluentVandermondeBlockMatrix μ r` yields the matrix of
confluent divided differences $G_i[\underbrace{r_j, \dots, r_j}_{\ell + 1}]$. -/
theorem coefMatrix_mul_confluentVandermondeBlockMatrix {m : ℕ} (μ : Fin m → ℕ)
    (G : Fin (∑ i : Fin m, μ i) → R[X])
    (hG : ∀ i, (G i).natDegree < ∑ j : Fin m, μ j) (r : Fin m → R) :
    coefMatrix G * confluentVandermondeBlockMatrix μ r =
      Matrix.of fun i p => polyDividedDiff (G i) (List.replicate (p.2.1 + 1) (r p.1)) := by
  ext i p
  simp only [Matrix.mul_apply, coefMatrix_apply, confluentVandermondeBlockMatrix_apply,
    Matrix.of_apply]
  rw [sum_rev_coeff_mul (G i) (fun d => monomialDividedDiff d (List.replicate (p.2.1 + 1) (r p.1))),
    ← polyDividedDiff_eq_sum_range (G i) _ (hG i)]

private lemma mul_submatrix_id_right {I J L : Type*} [Fintype J]
    (A : Matrix I J R) (B : Matrix J L R) {M : Type*} (f : M → L) :
    A * B.submatrix id f = (A * B).submatrix id f := by ext i j; simp [Matrix.mul_apply]

/-- Multiplying `coefMatrix G` by the square `confluentVandermondeMatrix μ r` yields the
reindexed matrix of confluent divided differences. -/
theorem coefMatrix_mul_confluentVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ)
    (G : Fin (∑ i : Fin m, μ i) → R[X])
    (hG : ∀ i, (G i).natDegree < ∑ j : Fin m, μ j) (r : Fin m → R) :
    coefMatrix G * confluentVandermondeMatrix μ r =
      (Matrix.of fun i (p : Σ j : Fin m, Fin (μ j)) =>
        polyDividedDiff (G i) (List.replicate (p.2.1 + 1) (r p.1))).submatrix
          id (blockFinEquiv μ).symm := by
  rw [confluentVandermondeMatrix, mul_submatrix_id_right,
    coefMatrix_mul_confluentVandermondeBlockMatrix μ G hG r]

/-- Multiplying `coefMatrix G` by `derivConfluentVandermondeBlockMatrix μ r` yields the matrix
of iterated derivatives $(G_i^{(\ell)}(r_j))_{i, \langle j, \ell \rangle}$. -/
theorem coefMatrix_mul_derivConfluentVandermondeBlockMatrix {m : ℕ} (μ : Fin m → ℕ)
    (G : Fin (∑ i : Fin m, μ i) → R[X])
    (hG : ∀ i, (G i).natDegree < ∑ j : Fin m, μ j) (r : Fin m → R) :
    coefMatrix G * derivConfluentVandermondeBlockMatrix μ r =
      Matrix.of fun i p => (Polynomial.derivative^[p.2.1] (G i)).eval (r p.1) := by
  ext i p
  have h1 := congrFun (congrFun (coefMatrix_mul_confluentVandermondeBlockMatrix μ G hG r) i) p
  simp only [Matrix.mul_apply, coefMatrix_apply, confluentVandermondeBlockMatrix_apply,
    Matrix.of_apply] at h1
  simp only [Matrix.mul_apply, coefMatrix_apply,
    derivConfluentVandermondeBlockMatrix_apply_eq_factorial_mul,
    confluentVandermondeBlockMatrix_apply, Matrix.of_apply]
  rw [← factorial_mul_polyDividedDiff_replicate (G i) p.2.1 (r p.1), ← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Multiplying `coefMatrix G` by the square `derivConfluentVandermondeMatrix μ r` yields the
reindexed matrix of iterated derivatives. -/
theorem coefMatrix_mul_derivConfluentVandermondeMatrix {m : ℕ} (μ : Fin m → ℕ)
    (G : Fin (∑ i : Fin m, μ i) → R[X])
    (hG : ∀ i, (G i).natDegree < ∑ j : Fin m, μ j) (r : Fin m → R) :
    coefMatrix G * derivConfluentVandermondeMatrix μ r =
      (Matrix.of fun i (p : Σ j : Fin m, Fin (μ j)) =>
        (Polynomial.derivative^[p.2.1] (G i)).eval (r p.1)).submatrix
          id (blockFinEquiv μ).symm := by
  rw [derivConfluentVandermondeMatrix, mul_submatrix_id_right,
    coefMatrix_mul_derivConfluentVandermondeBlockMatrix μ G hG r]

end Papers.arxiv_2301_00315
