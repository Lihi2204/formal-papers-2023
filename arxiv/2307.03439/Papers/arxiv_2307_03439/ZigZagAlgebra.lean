module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Zig-zag-matrix algebras
   and solvable quasi-Hermitian quantum models", arXiv:2307.03439 (v1),
   https://arxiv.org/abs/2307.03439, DOI: https://doi.org/10.1088/1751-8121/ace8d5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03439.Defs
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Algebraic, Spectral, and Inversion Properties of Zig-Zag Matrices

This module formalizes the algebraic, spectral, and inversion properties of finite-dimensional
($M \times M$) and infinite-dimensional ($M = \infty$, indexed by `ℕ`) zig-zag matrices (ZZM) and
transposed zig-zag matrices (TZZM) from Miloslav Znojil, *"Zig-zag-matrix algebras and solvable
quasi-Hermitian quantum models"* (`arXiv:2307.03439v1`, Section 2 and Appendix A):

1. **Determinant, secular determinant, characteristic polynomial, and spectrum**: Leibniz-expansion
   rigidity for `zigZagMatrix a c`, yielding `(zigZagMatrix a c).det = ∏ i, a i`, the secular
   determinant `(zigZagMatrix a c - E • 1).det = ∏ i, (a i - E)`, the characteristic polynomial
   `(zigZagMatrix a c).charpoly = ∏ i, (X - C (a i))`,
   `spectrum K (zigZagMatrix a c) = Set.range a`, the eigenvector criterion
   `(∃ v ≠ 0, zigZagMatrix a c *ᵥ v = μ • v) ↔ μ ∈ Set.range a`, and TZZM
   and infinite-dimensional (`Matrix.ColFinite ℕ K` and `Matrix.RcfMatrix ℕ K`) counterparts.
2. **Product closure & natural powers**: Closed-form off-diagonal multiplication laws
   `zigZagMulOffDiag`, `transZigZagMulOffDiag`, `infZigZagMulOffDiag`, and
   `infTransZigZagMulOffDiag`, closure of ZZM and TZZM under multiplication and powers $A^n$, and
   explicit power formulas via homogeneous geometric sums $\sum_{r=0}^{n-1} a_k^r a_{k+1}^{n-1-r}$.
3. **Inversion, units, and fraction-free conjugation identities**: Explicit ZZM inverses
   `zigZagInv`, `infZigZagInvRcfMatrix`, and `infZigZagInvColFinite` with diagonal $a_j^{-1}$ and
   off-diagonal $-c_k / (a_k a_{k+1})$, invertibility criteria `IsUnit A ↔ ∀ j, a j ≠ 0`, closure of
   inverse powers, and the conjugation identities
   $H^{(ZZM)}(\vec{a}, \vec{0}) [H^{(ZZM)}(\vec{a}, \vec{c})]^{-1} H^{(ZZM)}(\vec{a}, \vec{0})
   = H^{(ZZM)}(\vec{a}, -\vec{c})$ and its squared fraction-free counterpart.

## Main declarations

* Determinant, characteristic polynomial, and spectrum: `det_zigZagMatrix`,
  `det_transZigZagMatrix`, `det_zigZagMatrix_sub_scalar`, `det_transZigZagMatrix_sub_scalar`,
  `charpoly_zigZagMatrix`, `charpoly_transZigZagMatrix`, `spectrum_zigZagMatrix`,
  `spectrum_transZigZagMatrix`, `exists_eigenvector_zigZagMatrix_iff`,
  `exists_eigenvector_transZigZagMatrix_iff`, `spectrum_infZigZagColFinite`,
  `spectrum_infTransZigZagColFinite`, `spectrum_infZigZagRcfMatrix`,
  `spectrum_infTransZigZagRcfMatrix`.
* Product closure and natural powers: `zigZagMulOffDiag`, `transZigZagMulOffDiag`,
  `zigZagMatrix_mul`, `isZigZagMatrix_mul`, `transZigZagMatrix_mul`, `isTransZigZagMatrix_mul`,
  `infZigZagMulOffDiag`, `infTransZigZagMulOffDiag`, `infZigZagRcfMatrix_mul`,
  `isInfZigZagRcfMatrix_mul`, `infTransZigZagRcfMatrix_mul`, `infZigZagColFinite_mul`,
  `isInfZigZagColFinite_mul`, `infTransZigZagColFinite_mul`, `isZigZagMatrix_pow`,
  `isTransZigZagMatrix_pow`, `zigZagMatrix_pow`, `transZigZagMatrix_pow`,
  `infZigZagRcfMatrix_pow`, `isInfZigZagRcfMatrix_pow`, `infTransZigZagRcfMatrix_pow`,
  `infZigZagColFinite_pow`, `isInfZigZagColFinite_pow`, `infTransZigZagColFinite_pow`.
* Inversion, units, and conjugation identities: `zigZagInv`, `zigZagMatrix_mul_zigZagInv`,
  `zigZagInv_mul_zigZagMatrix`, `isUnit_zigZagMatrix_iff`, `isUnit_zigZagMatrix_commRing_iff`,
  `zigZagMatrix_inv`, `isZigZagMatrix_inv`, `isZigZagMatrix_inv_pow`, `zigZagMatrix_pow_inv`,
  `infZigZagInvRcfMatrix`, `infZigZagInvColFinite`, `infZigZagRcfMatrix_mul_inv`,
  `infZigZagInv_mul_rcfMatrix`, `infZigZagColFinite_mul_inv`, `infZigZagInv_mul_colFinite`,
  `isUnit_infZigZagColFinite_iff`, `isUnit_infZigZagRcfMatrix_iff`,
  `isInfZigZagColFinite_inv_pow`, `zigZagMatrix_diag_mul_inv_mul_diag`,
  `zigZagMatrix_diag_sq_mul_inv_sq_mul_diag_sq`,
  `zigZagMatrix_diag_sq_mul_inv_pow_two_mul_diag_sq`, `infZigZagRcfMatrix_diag_mul_inv_mul_diag`,
  `infZigZagColFinite_diag_mul_inv_mul_diag`, `infZigZagRcfMatrix_diag_sq_mul_inv_sq_mul_diag_sq`,
  `infZigZagColFinite_diag_sq_mul_inv_sq_mul_diag_sq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.03439v1`), Section 2 and
Appendix A (`\section*{Appendix A. Zig-zag matrices}`):
* Lemma 5 (`\label{lemmajedna}`, Appendix A and Section 2): `det_zigZagMatrix`,
  `det_transZigZagMatrix`, `det_zigZagMatrix_sub_scalar`, `charpoly_zigZagMatrix`,
  `spectrum_zigZagMatrix`, `exists_eigenvector_zigZagMatrix_iff`, `spectrum_infZigZagColFinite`,
  `spectrum_infTransZigZagColFinite`.
* Lemma 6 (`\label{lemmadve}`, Appendix A, Eqs. (24)–(27)): `zigZagMulOffDiag`,
  `transZigZagMulOffDiag`, `zigZagMatrix_mul`, `transZigZagMatrix_mul`, `infZigZagMulOffDiag`,
  `infZigZagRcfMatrix_mul`, `infZigZagColFinite_mul`.
* Corollary 7 (Appendix A, positive integer powers): `isZigZagMatrix_pow`, `zigZagMatrix_pow`,
  `transZigZagMatrix_pow`, `infZigZagRcfMatrix_pow`, `infZigZagColFinite_pow`,
  `isInfZigZagColFinite_pow`.
* Lemma 8 (Appendix A, Eq. (28), negative integer powers): `zigZagInv`,
  `zigZagMatrix_mul_zigZagInv`, `zigZagInv_mul_zigZagMatrix`, `isUnit_zigZagMatrix_iff`,
  `zigZagMatrix_inv`, `isZigZagMatrix_inv_pow`, `infZigZagInvRcfMatrix`,
  `infZigZagInvColFinite`, `isUnit_infZigZagColFinite_iff`, `isInfZigZagColFinite_inv_pow`.
* Eqs. (29)–(30) (`\label{indefzz}`, Appendix A): `zigZagMatrix_diag_mul_inv_mul_diag`,
  `zigZagMatrix_diag_sq_mul_inv_sq_mul_diag_sq`, `infZigZagColFinite_diag_mul_inv_mul_diag`,
  `infZigZagColFinite_diag_sq_mul_inv_sq_mul_diag_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_03439

open scoped Matrix Polynomial

/-! ### 1. Determinant, secular determinant, characteristic polynomial, and finite spectrum -/

section FiniteDeterminantAndSpectrum

variable {M : ℕ}

private lemma zigZagMatrix_odd_even_of_ne {R : Type*} [Zero R]
    (a : Fin M → R) (c : Fin (M - 1) → R) {r i : Fin M}
    (h : zigZagMatrix a c r i ≠ 0) (hri : r ≠ i) : Odd r.val ∧ Even i.val := by
  have hr : Odd r.val := by
    rcases Nat.even_or_odd r.val with hev | hodd
    · exact False.elim (h (zigZagMatrix_of_even_row a c hev hri))
    · exact hodd
  have hadj : r.val + 1 = i.val ∨ i.val + 1 = r.val := by
    by_contra hnot
    push Not at hnot
    exact h (zigZagMatrix_eq_zero_of_not_adj a c hri hnot.2 hnot.1)
  exact ⟨hr, by grind⟩

/-- Subtracting a scalar multiple `E • 1` from `zigZagMatrix a c` subtracts `E` from the
diagonal parameters. -/
theorem zigZagMatrix_sub_scalar {R : Type*} [Ring R]
    (a : Fin M → R) (c : Fin (M - 1) → R) (E : R) :
    zigZagMatrix a c - E • (1 : Matrix (Fin M) (Fin M) R) =
      zigZagMatrix (fun i ↦ a i - E) c := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, zigZagMatrix_apply, zigZagMatrix_apply]
  split_ifs <;> simp

/-- Subtracting a scalar multiple `E • 1` from `transZigZagMatrix a c` subtracts `E` from the
diagonal parameters. -/
theorem transZigZagMatrix_sub_scalar {R : Type*} [Ring R]
    (a : Fin M → R) (c : Fin (M - 1) → R) (E : R) :
    transZigZagMatrix a c - E • (1 : Matrix (Fin M) (Fin M) R) =
      transZigZagMatrix (fun i ↦ a i - E) c := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, transZigZagMatrix_apply,
    transZigZagMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hij, zigZagMatrix_apply, zigZagMatrix_apply, ite_eq_right hji,
      ite_eq_right hji]
    split_ifs <;> simp

/-- The determinant of an $M \times M$ zig-zag matrix equals the product of its diagonal entries. -/
theorem det_zigZagMatrix {R : Type*} [CommRing R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (zigZagMatrix a c).det = ∏ i : Fin M, a i := by
  rw [Matrix.det_apply']
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · rintro σ - hσ1
    obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hσ1)
    by_contra hnz
    have hprod : (∏ j : Fin M, zigZagMatrix a c (σ j) j) ≠ 0 :=
      right_ne_zero_of_mul hnz
    have hall : ∀ j : Fin M, zigZagMatrix a c (σ j) j ≠ 0 :=
      fun j hj ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hodd : Odd (σ i).val := (zigZagMatrix_odd_even_of_ne a c (hall i) hi).1
    have hσi : σ (σ i) ≠ σ i := fun h ↦ hi (σ.injective h)
    have hev : Even (σ i).val := (zigZagMatrix_odd_even_of_ne a c (hall (σ i)) hσi).2
    grind
  · intro h1; exact False.elim (h1 (Finset.mem_univ 1))
  · simp

/-- The determinant of an $M \times M$ transposed zig-zag matrix equals the product of its diagonal
entries. -/
theorem det_transZigZagMatrix {R : Type*} [CommRing R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (transZigZagMatrix a c).det = ∏ i : Fin M, a i := by
  rw [transZigZagMatrix_def, Matrix.det_transpose, det_zigZagMatrix]

/-- Secular determinant formula for an $M \times M$ zig-zag matrix:
$\det(H^{(ZZM)}(\vec{a}, \vec{c}) - E I) = \prod_{i=1}^M (a_i - E)$. -/
theorem det_zigZagMatrix_sub_scalar {R : Type*} [CommRing R]
    (a : Fin M → R) (c : Fin (M - 1) → R) (E : R) :
    (zigZagMatrix a c - E • (1 : Matrix (Fin M) (Fin M) R)).det = ∏ i : Fin M, (a i - E) := by
  rw [zigZagMatrix_sub_scalar, det_zigZagMatrix]

/-- Secular determinant formula for an $M \times M$ transposed zig-zag matrix:
$\det(H^{(TZZM)}(\vec{a}, \vec{c}) - E I) = \prod_{i=1}^M (a_i - E)$. -/
theorem det_transZigZagMatrix_sub_scalar {R : Type*} [CommRing R]
    (a : Fin M → R) (c : Fin (M - 1) → R) (E : R) :
    (transZigZagMatrix a c - E • (1 : Matrix (Fin M) (Fin M) R)).det = ∏ i : Fin M, (a i - E) := by
  rw [transZigZagMatrix_sub_scalar, det_transZigZagMatrix]

/-- The characteristic polynomial of an $M \times M$ zig-zag matrix splits into linear factors
determined by its diagonal entries. -/
theorem charpoly_zigZagMatrix {R : Type*} [CommRing R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (zigZagMatrix a c).charpoly = ∏ i : Fin M, (Polynomial.X - Polynomial.C (a i)) := by
  have hchar : Matrix.charmatrix (zigZagMatrix a c) =
      zigZagMatrix (fun i ↦ Polynomial.X - Polynomial.C (a i)) (-(Polynomial.C ∘ c)) := by
    ext i j
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, zigZagMatrix_apply, zigZagMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, zero_sub, Pi.neg_apply, Function.comp_apply]
      split_ifs <;> simp
  rw [Matrix.charpoly, hchar, det_zigZagMatrix]

/-- The characteristic polynomial of an $M \times M$ transposed zig-zag matrix splits into linear
factors determined by its diagonal entries. -/
theorem charpoly_transZigZagMatrix {R : Type*} [CommRing R]
    (a : Fin M → R) (c : Fin (M - 1) → R) :
    (transZigZagMatrix a c).charpoly = ∏ i : Fin M, (Polynomial.X - Polynomial.C (a i)) := by
  rw [transZigZagMatrix_def, Matrix.charpoly_transpose, charpoly_zigZagMatrix]

/-- Over any field `K`, the spectrum of an $M \times M$ zig-zag matrix coincides with the range of
its diagonal parameter family `a`. -/
theorem spectrum_zigZagMatrix {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K) :
    spectrum K (zigZagMatrix a c) = Set.range a := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_zigZagMatrix, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Over any field `K`, the spectrum of an $M \times M$ transposed zig-zag matrix coincides with the
range of its diagonal parameter family `a`. -/
theorem spectrum_transZigZagMatrix {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K) :
    spectrum K (transZigZagMatrix a c) = Set.range a := by
  rw [transZigZagMatrix_def, Matrix.spectrum_transpose, spectrum_zigZagMatrix]

/-- Over any field `K`, `μ` admits a nonzero eigenvector for `zigZagMatrix a c` if and only if
`μ ∈ Set.range a`. -/
theorem exists_eigenvector_zigZagMatrix_iff {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (μ : K) :
    (∃ v ≠ 0, zigZagMatrix a c *ᵥ v = μ • v) ↔ μ ∈ Set.range a := by
  have heq : ∀ v : Fin M → K,
      (zigZagMatrix a c *ᵥ v = μ • v) ↔
        (zigZagMatrix a c - μ • (1 : Matrix (Fin M) (Fin M) K)) *ᵥ v = 0 := by
    intro v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  simp_rw [heq]
  rw [Matrix.exists_mulVec_eq_zero_iff, det_zigZagMatrix_sub_scalar, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Over any field `K`, `μ` admits a nonzero eigenvector for `transZigZagMatrix a c` if and only if
`μ ∈ Set.range a`. -/
theorem exists_eigenvector_transZigZagMatrix_iff {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (μ : K) :
    (∃ v ≠ 0, transZigZagMatrix a c *ᵥ v = μ • v) ↔ μ ∈ Set.range a := by
  have heq : ∀ v : Fin M → K,
      (transZigZagMatrix a c *ᵥ v = μ • v) ↔
        (transZigZagMatrix a c - μ • (1 : Matrix (Fin M) (Fin M) K)) *ᵥ v = 0 := by
    intro v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  simp_rw [heq]
  rw [Matrix.exists_mulVec_eq_zero_iff, det_transZigZagMatrix_sub_scalar, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

end FiniteDeterminantAndSpectrum

/-! ### 2. Matrix product closure for finite and infinite ZZM and TZZM -/

section ProductClosure

section FiniteProduct

variable {M : ℕ} {R : Type*} [Semiring R]

/-- Off-diagonal parameter family for the product of two $M \times M$ zig-zag matrices:
$v_k = c_k b_k + a_{k+1} d_k$ for 0-based even $k$ and $v_k = a_k d_k + c_k b_{k+1}$ for 0-based
odd $k$. -/
def zigZagMulOffDiag (a b : Fin M → R) (c d : Fin (M - 1) → R) : Fin (M - 1) → R :=
  fun k ↦
    if Even k.val then c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k
    else a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩

/-- Defining formula for `zigZagMulOffDiag`. -/
theorem zigZagMulOffDiag_def (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    zigZagMulOffDiag a b c d =
      fun k ↦
        if Even k.val then c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k
        else a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩ := rfl

/-- Entrywise evaluation of `zigZagMulOffDiag`. -/
@[simp, grind =]
theorem zigZagMulOffDiag_apply (a b : Fin M → R) (c d : Fin (M - 1) → R) (k : Fin (M - 1)) :
    zigZagMulOffDiag a b c d k =
      if Even k.val then c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k
      else a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩ := rfl

/-- Off-diagonal parameter family for the product of two $M \times M$ transposed zig-zag
matrices. -/
def transZigZagMulOffDiag (a b : Fin M → R) (c d : Fin (M - 1) → R) : Fin (M - 1) → R :=
  fun k ↦
    if Even k.val then a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩
    else c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k

/-- Defining formula for `transZigZagMulOffDiag`. -/
theorem transZigZagMulOffDiag_def (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    transZigZagMulOffDiag a b c d =
      fun k ↦
        if Even k.val then a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩
        else c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k := rfl

/-- Entrywise evaluation of `transZigZagMulOffDiag`. -/
@[simp, grind =]
theorem transZigZagMulOffDiag_apply (a b : Fin M → R) (c d : Fin (M - 1) → R) (k : Fin (M - 1)) :
    transZigZagMulOffDiag a b c d k =
      if Even k.val then a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩
      else c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k := rfl

private lemma zigZagMatrix_mul_term_eq_zero (a b : Fin M → R) (c d : Fin (M - 1) → R)
    {i j m : Fin M} (hi : Odd i.val) (hmi : m ≠ i) (hmj : m ≠ j) :
    zigZagMatrix a c i m * zigZagMatrix b d m j = 0 := by
  by_cases hadj : m.val + 1 = i.val ∨ i.val + 1 = m.val
  · have hm : Even m.val := by grind
    rw [zigZagMatrix_of_even_row b d hm hmj, mul_zero]
  · push Not at hadj
    rw [zigZagMatrix_eq_zero_of_not_adj a c (Ne.symm hmi) hadj.1 hadj.2, zero_mul]

private lemma transZigZagMatrix_mul_term_eq_zero (a b : Fin M → R) (c d : Fin (M - 1) → R)
    {i j m : Fin M} (hi : Even i.val) (hmi : m ≠ i) (hmj : m ≠ j) :
    transZigZagMatrix a c i m * transZigZagMatrix b d m j = 0 := by
  by_cases hadj : m.val + 1 = i.val ∨ i.val + 1 = m.val
  · have hm : Odd m.val := by grind
    rw [transZigZagMatrix_of_odd_row b d hm hmj, mul_zero]
  · push Not at hadj
    have ha0 : transZigZagMatrix a c i m = 0 := by
      rw [transZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
    rw [ha0, zero_mul]

/-- Closed-form matrix product of two $M \times M$ zig-zag matrices. -/
theorem zigZagMatrix_mul (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    zigZagMatrix a c * zigZagMatrix b d =
      zigZagMatrix (fun j ↦ a j * b j) (zigZagMulOffDiag a b c d) := by
  ext i j
  rw [Matrix.mul_apply]
  rcases Nat.even_or_odd i.val with hi | hi
  · rw [Finset.sum_eq_single i]
    · rw [zigZagMatrix_diag,
        zigZagMatrix_apply (fun l ↦ a l * b l) (zigZagMulOffDiag a b c d) i j]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, zigZagMatrix_of_even_row b d hi hij, mul_zero]
        have hodd : ¬Odd i.val := Nat.not_odd_iff_even.mpr hi
        simp [hodd]
    · intro m _ hmi
      rw [zigZagMatrix_of_even_row a c hi (Ne.symm hmi), zero_mul]
    · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
  · by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi
        exact zigZagMatrix_mul_term_eq_zero a b c d hi hmi hmi
      · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
    · have hsub_sum :
          (∑ m : Fin M, zigZagMatrix a c i m * zigZagMatrix b d m j) =
            ∑ m ∈ ({i, j} : Finset (Fin M)), zigZagMatrix a c i m * zigZagMatrix b d m j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        exact zigZagMatrix_mul_term_eq_zero a b c d hi hm.1 hm.2
      rw [hsub_sum, Finset.sum_pair hij, zigZagMatrix_diag, zigZagMatrix_diag,
        zigZagMatrix_apply (fun l ↦ a l * b l) (zigZagMulOffDiag a b c d) i j,
        ite_eq_right hij]
      by_cases hsub : j.val + 1 = i.val
      · rw [dite_eq_left ⟨hi, hsub⟩, zigZagMatrix_subdiag_of_odd a c hi hsub,
          zigZagMatrix_subdiag_of_odd b d hi hsub, zigZagMulOffDiag_apply]
        have hj_ev : Even j.val := by grind
        simp only [hj_ev, ↓reduceIte]
        have hidx : (⟨j.val + 1, by omega⟩ : Fin M) = i := Fin.ext hsub
        rw [hidx, add_comm]
      · rw [dite_eq_right (fun h ↦ hsub h.2)]
        by_cases hsup : i.val + 1 = j.val
        · rw [dite_eq_left ⟨hi, hsup⟩, zigZagMatrix_supdiag_of_odd a c hi hsup,
            zigZagMatrix_supdiag_of_odd b d hi hsup, zigZagMulOffDiag_apply]
          have hi_not_ev : ¬Even i.val := Nat.not_even_iff_odd.mpr hi
          simp only [hi_not_ev, ↓reduceIte]
          have hidx : (⟨i.val + 1, by omega⟩ : Fin M) = j := Fin.ext hsup
          rw [hidx]
        · rw [dite_eq_right (fun h ↦ hsup h.2),
            zigZagMatrix_eq_zero_of_not_adj a c hij hsub hsup,
            zigZagMatrix_eq_zero_of_not_adj b d hij hsub hsup, mul_zero, zero_mul, add_zero]

/-- The product of two $M \times M$ zig-zag matrices is a zig-zag matrix. -/
theorem isZigZagMatrix_mul {A B : Matrix (Fin M) (Fin M) R}
    (hA : IsZigZagMatrix A) (hB : IsZigZagMatrix B) : IsZigZagMatrix (A * B) := by
  rcases hA with ⟨a, c, rfl⟩
  rcases hB with ⟨b, d, rfl⟩
  exact ⟨fun j ↦ a j * b j, zigZagMulOffDiag a b c d, zigZagMatrix_mul a b c d⟩

/-- Closed-form matrix product of two $M \times M$ transposed zig-zag matrices. -/
theorem transZigZagMatrix_mul (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    transZigZagMatrix a c * transZigZagMatrix b d =
      transZigZagMatrix (fun j ↦ a j * b j) (transZigZagMulOffDiag a b c d) := by
  ext i j
  rw [Matrix.mul_apply]
  rcases Nat.even_or_odd i.val with hi | hi
  · by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi
        exact transZigZagMatrix_mul_term_eq_zero a b c d hi hmi hmi
      · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
    · have hsub_sum :
          (∑ m : Fin M, transZigZagMatrix a c i m * transZigZagMatrix b d m j) =
            ∑ m ∈ ({i, j} : Finset (Fin M)),
              transZigZagMatrix a c i m * transZigZagMatrix b d m j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        exact transZigZagMatrix_mul_term_eq_zero a b c d hi hm.1 hm.2
      rw [hsub_sum, Finset.sum_pair hij, transZigZagMatrix_diag, transZigZagMatrix_diag,
        transZigZagMatrix_apply_ite (fun l ↦ a l * b l) (transZigZagMulOffDiag a b c d) i j,
        ite_eq_right hij]
      by_cases hsup : i.val + 1 = j.val
      · rw [dite_eq_left ⟨hi, hsup⟩, transZigZagMatrix_supdiag_of_even a c hi hsup,
          transZigZagMatrix_supdiag_of_even b d hi hsup, transZigZagMulOffDiag_apply]
        simp only [hi, ↓reduceIte]
        have hidx : (⟨i.val + 1, by omega⟩ : Fin M) = j := Fin.ext hsup
        rw [hidx]
      · rw [dite_eq_right (fun h ↦ hsup h.2)]
        by_cases hsub : j.val + 1 = i.val
        · rw [dite_eq_left ⟨hi, hsub⟩, transZigZagMatrix_subdiag_of_even a c hi hsub,
            transZigZagMatrix_subdiag_of_even b d hi hsub, transZigZagMulOffDiag_apply]
          have hj_not_ev : ¬Even j.val := by grind
          simp only [hj_not_ev, ↓reduceIte]
          have hidx : (⟨j.val + 1, by omega⟩ : Fin M) = i := Fin.ext hsub
          rw [hidx, add_comm]
        · rw [dite_eq_right (fun h ↦ hsub h.2)]
          have ha0 : transZigZagMatrix a c i j = 0 := by
            rw [transZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
          have hb0 : transZigZagMatrix b d i j = 0 := by
            rw [transZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
          rw [ha0, hb0, mul_zero, zero_mul, add_zero]
  · rw [Finset.sum_eq_single i]
    · rw [transZigZagMatrix_diag,
        transZigZagMatrix_apply_ite (fun l ↦ a l * b l) (transZigZagMulOffDiag a b c d) i j]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, transZigZagMatrix_of_odd_row b d hi hij, mul_zero]
        have hnot_ev : ¬Even i.val := Nat.not_even_iff_odd.mpr hi
        simp [hnot_ev]
    · intro m _ hmi
      rw [transZigZagMatrix_of_odd_row a c hi (Ne.symm hmi), zero_mul]
    · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))

/-- The product of two $M \times M$ transposed zig-zag matrices is a transposed zig-zag matrix. -/
theorem isTransZigZagMatrix_mul {A B : Matrix (Fin M) (Fin M) R}
    (hA : IsTransZigZagMatrix A) (hB : IsTransZigZagMatrix B) : IsTransZigZagMatrix (A * B) := by
  rcases hA with ⟨a, c, rfl⟩
  rcases hB with ⟨b, d, rfl⟩
  exact ⟨fun j ↦ a j * b j, transZigZagMulOffDiag a b c d, transZigZagMatrix_mul a b c d⟩

end FiniteProduct

section InfiniteProduct

variable {R : Type*}

/-- Off-diagonal parameter sequence for the product of two infinite zig-zag matrices:
$v_k = c_k b_k + a_{k+1} d_k$ for 0-based even $k$ and $v_k = a_k d_k + c_k b_{k+1}$ for 0-based
odd $k$. -/
def infZigZagMulOffDiag [Semiring R] (a b c d : ℕ → R) : ℕ → R :=
  fun k ↦
    if Even k then c k * b k + a (k + 1) * d k
    else a k * d k + c k * b (k + 1)

/-- Defining formula for `infZigZagMulOffDiag`. -/
theorem infZigZagMulOffDiag_def [Semiring R] (a b c d : ℕ → R) :
    infZigZagMulOffDiag a b c d =
      fun k ↦
        if Even k then c k * b k + a (k + 1) * d k
        else a k * d k + c k * b (k + 1) := rfl

/-- Entrywise evaluation of `infZigZagMulOffDiag`. -/
@[simp, grind =]
theorem infZigZagMulOffDiag_apply [Semiring R] (a b c d : ℕ → R) (k : ℕ) :
    infZigZagMulOffDiag a b c d k =
      if Even k then c k * b k + a (k + 1) * d k
      else a k * d k + c k * b (k + 1) := rfl

/-- Off-diagonal parameter sequence for the product of two infinite transposed zig-zag
matrices. -/
def infTransZigZagMulOffDiag [Semiring R] (a b c d : ℕ → R) : ℕ → R :=
  fun k ↦
    if Even k then a k * d k + c k * b (k + 1)
    else c k * b k + a (k + 1) * d k

/-- Defining formula for `infTransZigZagMulOffDiag`. -/
theorem infTransZigZagMulOffDiag_def [Semiring R] (a b c d : ℕ → R) :
    infTransZigZagMulOffDiag a b c d =
      fun k ↦
        if Even k then a k * d k + c k * b (k + 1)
        else c k * b k + a (k + 1) * d k := rfl

/-- Entrywise evaluation of `infTransZigZagMulOffDiag`. -/
@[simp, grind =]
theorem infTransZigZagMulOffDiag_apply [Semiring R] (a b c d : ℕ → R) (k : ℕ) :
    infTransZigZagMulOffDiag a b c d k =
      if Even k then a k * d k + c k * b (k + 1)
      else c k * b k + a (k + 1) * d k := rfl

private lemma infZigZagMatrix_mul_term_eq_zero [Semiring R] (a b c d : ℕ → R)
    {i j m : ℕ} (hi : Odd i) (hmi : m ≠ i) (hmj : m ≠ j) :
    infZigZagMatrix a c i m * infZigZagMatrix b d m j = 0 := by
  by_cases hadj : m + 1 = i ∨ i + 1 = m
  · have hm : Even m := by grind
    rw [infZigZagMatrix_of_even_row b d hm hmj, mul_zero]
  · push Not at hadj
    rw [infZigZagMatrix_eq_zero_of_not_adj a c (Ne.symm hmi) hadj.1 hadj.2, zero_mul]

private lemma infTransZigZagMatrix_mul_term_eq_zero [Semiring R] (a b c d : ℕ → R)
    {i j m : ℕ} (hi : Even i) (hmi : m ≠ i) (hmj : m ≠ j) :
    infTransZigZagMatrix a c i m * infTransZigZagMatrix b d m j = 0 := by
  by_cases hadj : m + 1 = i ∨ i + 1 = m
  · have hm : Odd m := by grind
    rw [infTransZigZagMatrix_of_odd_row b d hm hmj, mul_zero]
  · push Not at hadj
    have ha0 : infTransZigZagMatrix a c i m = 0 := by
      rw [infTransZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
    rw [ha0, zero_mul]

/-- Closed-form product of two infinite zig-zag matrices in `Matrix.RcfMatrix ℕ R`. -/
theorem infZigZagRcfMatrix_mul [Semiring R] (a b c d : ℕ → R) :
    infZigZagRcfMatrix a c * infZigZagRcfMatrix b d =
      infZigZagRcfMatrix (fun n ↦ a n * b n) (infZigZagMulOffDiag a b c d) := by
  ext i j
  rw [infZigZagRcfMatrix_entry]
  rcases Nat.even_or_odd i with hi | hi
  · rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
      rw [Finset.mem_singleton]
      by_contra hzi
      exact hz (by rw [infZigZagRcfMatrix_entry, infZigZagMatrix_of_even_row a c hi (Ne.symm hzi),
        zero_mul])]
    rw [Finset.sum_singleton, infZigZagRcfMatrix_entry, infZigZagRcfMatrix_entry,
      infZigZagMatrix_diag,
      infZigZagMatrix_apply (fun n ↦ a n * b n) (infZigZagMulOffDiag a b c d) i j]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, infZigZagMatrix_of_even_row b d hi hij, mul_zero]
      have hodd : ¬Odd i := Nat.not_odd_iff_even.mpr hi
      simp [hodd]
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
        rw [Finset.mem_singleton]
        by_contra hzi
        exact hz (infZigZagMatrix_mul_term_eq_zero a b c d hi hzi hzi)]
      simp
    · rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i, j}) fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact hz (infZigZagMatrix_mul_term_eq_zero a b c d hi hnot.1 hnot.2)]
      rw [Finset.sum_pair hij, infZigZagRcfMatrix_entry, infZigZagRcfMatrix_entry,
        infZigZagMatrix_diag, infZigZagMatrix_diag,
        infZigZagMatrix_apply (fun n ↦ a n * b n) (infZigZagMulOffDiag a b c d) i j,
        ite_eq_right hij]
      by_cases hsub : j + 1 = i
      · rw [ite_eq_left ⟨hi, hsub⟩, infZigZagMatrix_subdiag_of_odd a c hi hsub,
          infZigZagMatrix_subdiag_of_odd b d hi hsub, infZigZagMulOffDiag_apply]
        have hj_ev : Even j := by grind
        simp only [hj_ev, ↓reduceIte, hsub, add_comm]
      · rw [ite_eq_right (fun h ↦ hsub h.2)]
        by_cases hsup : i + 1 = j
        · rw [ite_eq_left ⟨hi, hsup⟩, infZigZagMatrix_supdiag_of_odd a c hi hsup,
            infZigZagMatrix_supdiag_of_odd b d hi hsup, infZigZagMulOffDiag_apply]
          have hi_not_ev : ¬Even i := Nat.not_even_iff_odd.mpr hi
          simp only [hi_not_ev, ↓reduceIte, hsup]
        · rw [ite_eq_right (fun h ↦ hsup h.2),
            infZigZagMatrix_eq_zero_of_not_adj a c hij hsub hsup,
            infZigZagMatrix_eq_zero_of_not_adj b d hij hsub hsup, mul_zero, zero_mul, add_zero]

/-- The product of two infinite zig-zag matrices in `Matrix.RcfMatrix ℕ R` is an infinite zig-zag
matrix. -/
theorem isInfZigZagRcfMatrix_mul [Semiring R] {A B : Matrix.RcfMatrix ℕ R}
    (hA : IsInfZigZagRcfMatrix A) (hB : IsInfZigZagRcfMatrix B) :
    IsInfZigZagRcfMatrix (A * B) := by
  rcases hA with ⟨a, c, rfl⟩
  rcases hB with ⟨b, d, rfl⟩
  exact ⟨fun n ↦ a n * b n, infZigZagMulOffDiag a b c d, infZigZagRcfMatrix_mul a b c d⟩

/-- Closed-form product of two infinite transposed zig-zag matrices in `Matrix.RcfMatrix ℕ R`. -/
theorem infTransZigZagRcfMatrix_mul [Semiring R] (a b c d : ℕ → R) :
    infTransZigZagRcfMatrix a c * infTransZigZagRcfMatrix b d =
      infTransZigZagRcfMatrix (fun n ↦ a n * b n) (infTransZigZagMulOffDiag a b c d) := by
  ext i j
  rw [infTransZigZagRcfMatrix_entry]
  rcases Nat.even_or_odd i with hi | hi
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
        rw [Finset.mem_singleton]
        by_contra hzi
        exact hz (infTransZigZagMatrix_mul_term_eq_zero a b c d hi hzi hzi)]
      simp
    · rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i, j}) fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact hz (infTransZigZagMatrix_mul_term_eq_zero a b c d hi hnot.1 hnot.2)]
      rw [Finset.sum_pair hij, infTransZigZagRcfMatrix_entry, infTransZigZagRcfMatrix_entry,
        infTransZigZagMatrix_diag, infTransZigZagMatrix_diag,
        infTransZigZagMatrix_apply_ite (fun n ↦ a n * b n) (infTransZigZagMulOffDiag a b c d) i j,
        ite_eq_right hij]
      by_cases hsup : i + 1 = j
      · rw [ite_eq_left ⟨hi, hsup⟩, infTransZigZagMatrix_supdiag_of_even a c hi hsup,
          infTransZigZagMatrix_supdiag_of_even b d hi hsup, infTransZigZagMulOffDiag_apply]
        simp only [hi, ↓reduceIte, hsup]
      · rw [ite_eq_right (fun h ↦ hsup h.2)]
        by_cases hsub : j + 1 = i
        · rw [ite_eq_left ⟨hi, hsub⟩, infTransZigZagMatrix_subdiag_of_even a c hi hsub,
            infTransZigZagMatrix_subdiag_of_even b d hi hsub, infTransZigZagMulOffDiag_apply]
          have hj_not_ev : ¬Even j := by grind
          simp only [hj_not_ev, ↓reduceIte, hsub, add_comm]
        · rw [ite_eq_right (fun h ↦ hsub h.2)]
          have ha0 : infTransZigZagMatrix a c i j = 0 := by
            rw [infTransZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
          have hb0 : infTransZigZagMatrix b d i j = 0 := by
            rw [infTransZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
          rw [ha0, hb0, mul_zero, zero_mul, add_zero]
  · rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
      rw [Finset.mem_singleton]
      by_contra hzi
      exact hz (by rw [infTransZigZagRcfMatrix_entry,
        infTransZigZagMatrix_of_odd_row a c hi (Ne.symm hzi), zero_mul])]
    rw [Finset.sum_singleton, infTransZigZagRcfMatrix_entry, infTransZigZagRcfMatrix_entry,
      infTransZigZagMatrix_diag,
      infTransZigZagMatrix_apply_ite (fun n ↦ a n * b n) (infTransZigZagMulOffDiag a b c d) i j]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, infTransZigZagMatrix_of_odd_row b d hi hij, mul_zero]
      have hnot_ev : ¬Even i := Nat.not_even_iff_odd.mpr hi
      simp [hnot_ev]

private noncomputable def rcfToColFinite [Ring R] :
    Matrix.RcfMatrix ℕ R →+* Matrix.ColFinite ℕ R where
  toFun M := Matrix.ColFinite.ofMatrix (Matrix.of M.entry) fun y ↦ M.finite_col y
  map_one' := by
    classical
    ext i j
    change (1 : Matrix.RcfMatrix ℕ R).entry i j = (1 : Matrix.ColFinite ℕ R) i j
    rw [Matrix.RcfMatrix.entry_one]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Matrix.ColFinite.one_apply_ne h]
  map_mul' M N := by
    ext i j
    change (M * N).entry i j =
      (Matrix.ColFinite.ofMatrix (Matrix.of M.entry) (fun y ↦ M.finite_col y) *
        Matrix.ColFinite.ofMatrix (Matrix.of N.entry) (fun y ↦ N.finite_col y)) i j
    rw [Matrix.RcfMatrix.entry_mul_eq_finsum, Matrix.ColFinite.mul_apply]
    rfl
  map_zero' := by ext i j; rfl
  map_add' M N := by ext i j; rfl

@[simp]
private lemma rcfToColFinite_infZigZag [Ring R] (a c : ℕ → R) :
    rcfToColFinite (infZigZagRcfMatrix a c) = infZigZagColFinite a c := by
  ext i j; rfl

@[simp]
private lemma rcfToColFinite_infTransZigZag [Ring R] (a c : ℕ → R) :
    rcfToColFinite (infTransZigZagRcfMatrix a c) = infTransZigZagColFinite a c := by
  ext i j; rfl

/-- Closed-form product of two infinite zig-zag matrices in `Matrix.ColFinite ℕ R`. -/
theorem infZigZagColFinite_mul [Ring R] (a b c d : ℕ → R) :
    infZigZagColFinite a c * infZigZagColFinite b d =
      infZigZagColFinite (fun n ↦ a n * b n) (infZigZagMulOffDiag a b c d) := by
  have h := congrArg rcfToColFinite (infZigZagRcfMatrix_mul a b c d)
  simpa only [map_mul, rcfToColFinite_infZigZag] using h

/-- The product of two infinite zig-zag matrices in `Matrix.ColFinite ℕ R` is an infinite zig-zag
matrix. -/
theorem isInfZigZagColFinite_mul [Ring R] {A B : Matrix.ColFinite ℕ R}
    (hA : IsInfZigZagColFinite A) (hB : IsInfZigZagColFinite B) :
    IsInfZigZagColFinite (A * B) := by
  rcases hA with ⟨a, c, rfl⟩
  rcases hB with ⟨b, d, rfl⟩
  exact ⟨fun n ↦ a n * b n, infZigZagMulOffDiag a b c d, infZigZagColFinite_mul a b c d⟩

/-- Closed-form product of two infinite transposed zig-zag matrices in `Matrix.ColFinite ℕ R`. -/
theorem infTransZigZagColFinite_mul [Ring R] (a b c d : ℕ → R) :
    infTransZigZagColFinite a c * infTransZigZagColFinite b d =
      infTransZigZagColFinite (fun n ↦ a n * b n) (infTransZigZagMulOffDiag a b c d) := by
  have h := congrArg rcfToColFinite (infTransZigZagRcfMatrix_mul a b c d)
  simpa only [map_mul, rcfToColFinite_infTransZigZag] using h

end InfiniteProduct

end ProductClosure

/-! ### 3. Natural and positive integer powers -/

section Powers

private def geomSum {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) : R :=
  ∑ r ∈ Finset.range n, x ^ r * y ^ (n - 1 - r)

private lemma geomSum_zero {R : Type*} [CommSemiring R] (x y : R) :
    geomSum x y 0 = 0 := by
  simp [geomSum]

private lemma geomSum_succ_right {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    geomSum x y (n + 1) = y * geomSum x y n + x ^ n := by
  simp only [geomSum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r < n := Finset.mem_range.mp hr
  have hexp : n - r = (n - 1 - r) + 1 := by omega
  rw [hexp, pow_succ' y (n - 1 - r)]
  ring

private lemma geomSum_succ_left {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    geomSum x y (n + 1) = x * geomSum x y n + y ^ n := by
  simp only [geomSum, Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp : n - (r + 1) = n - 1 - r := by omega
  rw [hexp, pow_succ' x r]
  ring

section FinitePowers

variable {M : ℕ}

/-- Every natural power of an $M \times M$ zig-zag matrix retains the zig-zag matrix property. -/
theorem isZigZagMatrix_pow {R : Type*} [Semiring R] (a : Fin M → R) (c : Fin (M - 1) → R)
    (n : ℕ) : IsZigZagMatrix ((zigZagMatrix a c) ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    rw [pow_succ']
    exact isZigZagMatrix_mul (isZigZagMatrix_zigZagMatrix a c) ih

/-- Every natural power of an $M \times M$ transposed zig-zag matrix retains the transposed
zig-zag matrix property. -/
theorem isTransZigZagMatrix_pow {R : Type*} [Semiring R] (a : Fin M → R) (c : Fin (M - 1) → R)
    (n : ℕ) : IsTransZigZagMatrix ((transZigZagMatrix a c) ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    rw [pow_succ']
    exact isTransZigZagMatrix_mul (isTransZigZagMatrix_transZigZagMatrix a c) ih

/-- Closed-form formula for the $n$-th power of an $M \times M$ zig-zag matrix over a commutative
semiring. -/
theorem zigZagMatrix_pow {R : Type*} [CommSemiring R] (a : Fin M → R) (c : Fin (M - 1) → R)
    (n : ℕ) :
    (zigZagMatrix a c) ^ n =
      zigZagMatrix (fun j ↦ a j ^ n)
        (fun k ↦ c k * ∑ r ∈ Finset.range n,
          a ⟨k.val, by omega⟩ ^ r * a ⟨k.val + 1, by omega⟩ ^ (n - 1 - r)) := by
  change (zigZagMatrix a c) ^ n =
    zigZagMatrix (fun j ↦ a j ^ n)
      (fun k ↦ c k * geomSum (a ⟨k.val, by omega⟩) (a ⟨k.val + 1, by omega⟩) n)
  induction n with
  | zero =>
    simp only [pow_zero, geomSum_zero, mul_zero]
    exact zigZagMatrix_one_zero.symm
  | succ n ih =>
    rw [pow_succ', ih, zigZagMatrix_mul, zigZagMatrix_eq_iff]
    refine ⟨funext fun j ↦ (pow_succ' (a j) n).symm, funext fun k ↦ ?_⟩
    rw [zigZagMulOffDiag_apply]
    split_ifs with hk
    · rw [geomSum_succ_right]; ring
    · rw [geomSum_succ_left]; ring

/-- Closed-form formula for the $n$-th power of an $M \times M$ transposed zig-zag matrix over a
commutative semiring. -/
theorem transZigZagMatrix_pow {R : Type*} [CommSemiring R] (a : Fin M → R) (c : Fin (M - 1) → R)
    (n : ℕ) :
    (transZigZagMatrix a c) ^ n =
      transZigZagMatrix (fun j ↦ a j ^ n)
        (fun k ↦ c k * ∑ r ∈ Finset.range n,
          a ⟨k.val, by omega⟩ ^ r * a ⟨k.val + 1, by omega⟩ ^ (n - 1 - r)) := by
  change (transZigZagMatrix a c) ^ n =
    transZigZagMatrix (fun j ↦ a j ^ n)
      (fun k ↦ c k * geomSum (a ⟨k.val, by omega⟩) (a ⟨k.val + 1, by omega⟩) n)
  induction n with
  | zero =>
    simp only [pow_zero, geomSum_zero, mul_zero]
    exact transZigZagMatrix_one_zero.symm
  | succ n ih =>
    rw [pow_succ', ih, transZigZagMatrix_mul, transZigZagMatrix_eq_iff]
    refine ⟨funext fun j ↦ (pow_succ' (a j) n).symm, funext fun k ↦ ?_⟩
    rw [transZigZagMulOffDiag_apply]
    split_ifs with hk
    · rw [geomSum_succ_left]; ring
    · rw [geomSum_succ_right]; ring

end FinitePowers

section InfinitePowers

/-- Every natural power of `infZigZagRcfMatrix a c` retains the infinite zig-zag matrix
property. -/
theorem isInfZigZagRcfMatrix_pow {R : Type*} [Semiring R] (a c : ℕ → R) (n : ℕ) :
    IsInfZigZagRcfMatrix ((infZigZagRcfMatrix a c) ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    rw [pow_succ']
    exact isInfZigZagRcfMatrix_mul (isInfZigZagRcfMatrix_infZigZagRcfMatrix a c) ih

/-- Closed-form formula for the $n$-th power of `infZigZagRcfMatrix a c` over a commutative
semiring. -/
theorem infZigZagRcfMatrix_pow {R : Type*} [CommSemiring R] (a c : ℕ → R) (n : ℕ) :
    (infZigZagRcfMatrix a c) ^ n =
      infZigZagRcfMatrix (fun j ↦ a j ^ n)
        (fun k ↦ c k * ∑ r ∈ Finset.range n, a k ^ r * a (k + 1) ^ (n - 1 - r)) := by
  change (infZigZagRcfMatrix a c) ^ n =
    infZigZagRcfMatrix (fun j ↦ a j ^ n) (fun k ↦ c k * geomSum (a k) (a (k + 1)) n)
  induction n with
  | zero =>
    simp only [pow_zero, geomSum_zero, mul_zero]
    exact infZigZagRcfMatrix_one_zero.symm
  | succ n ih =>
    rw [pow_succ', ih, infZigZagRcfMatrix_mul]
    congr 1
    · funext j; exact (pow_succ' (a j) n).symm
    · funext k
      rw [infZigZagMulOffDiag_apply]
      split_ifs with hk
      · rw [geomSum_succ_right]; ring
      · rw [geomSum_succ_left]; ring

/-- Closed-form formula for the $n$-th power of `infTransZigZagRcfMatrix a c` over a commutative
semiring. -/
theorem infTransZigZagRcfMatrix_pow {R : Type*} [CommSemiring R] (a c : ℕ → R) (n : ℕ) :
    (infTransZigZagRcfMatrix a c) ^ n =
      infTransZigZagRcfMatrix (fun j ↦ a j ^ n)
        (fun k ↦ c k * ∑ r ∈ Finset.range n, a k ^ r * a (k + 1) ^ (n - 1 - r)) := by
  change (infTransZigZagRcfMatrix a c) ^ n =
    infTransZigZagRcfMatrix (fun j ↦ a j ^ n) (fun k ↦ c k * geomSum (a k) (a (k + 1)) n)
  induction n with
  | zero =>
    classical
    ext i j
    rw [pow_zero, Matrix.RcfMatrix.entry_one, infTransZigZagRcfMatrix_entry,
      infTransZigZagMatrix_apply_ite]
    simp [geomSum_zero]
  | succ n ih =>
    rw [pow_succ', ih, infTransZigZagRcfMatrix_mul]
    congr 1
    · funext j; exact (pow_succ' (a j) n).symm
    · funext k
      rw [infTransZigZagMulOffDiag_apply]
      split_ifs with hk
      · rw [geomSum_succ_left]; ring
      · rw [geomSum_succ_right]; ring

/-- Every natural power of `infZigZagColFinite a c` retains the infinite zig-zag matrix
property. -/
theorem isInfZigZagColFinite_pow {R : Type*} [Ring R] (a c : ℕ → R) (n : ℕ) :
    IsInfZigZagColFinite ((infZigZagColFinite a c) ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    rw [pow_succ']
    exact isInfZigZagColFinite_mul (isInfZigZagColFinite_infZigZagColFinite a c) ih

/-- Closed-form formula for the $n$-th power of `infZigZagColFinite a c` over a commutative
ring. -/
theorem infZigZagColFinite_pow {R : Type*} [CommRing R] (a c : ℕ → R) (n : ℕ) :
    (infZigZagColFinite a c) ^ n =
      infZigZagColFinite (fun j ↦ a j ^ n)
        (fun k ↦ c k * ∑ r ∈ Finset.range n, a k ^ r * a (k + 1) ^ (n - 1 - r)) := by
  have h := congrArg rcfToColFinite (infZigZagRcfMatrix_pow a c n)
  simpa only [map_pow, rcfToColFinite_infZigZag] using h

/-- Closed-form formula for the $n$-th power of `infTransZigZagColFinite a c` over a commutative
ring. -/
theorem infTransZigZagColFinite_pow {R : Type*} [CommRing R] (a c : ℕ → R) (n : ℕ) :
    (infTransZigZagColFinite a c) ^ n =
      infTransZigZagColFinite (fun j ↦ a j ^ n)
        (fun k ↦ c k * ∑ r ∈ Finset.range n, a k ^ r * a (k + 1) ^ (n - 1 - r)) := by
  have h := congrArg rcfToColFinite (infTransZigZagRcfMatrix_pow a c n)
  simpa only [map_pow, rcfToColFinite_infTransZigZag] using h

end InfinitePowers

end Powers

/-! ### 4. Inverse, negative integer powers, and infinite-dimensional spectrum -/

section InverseAndInfiniteSpectrum

section FiniteInverse

variable {M : ℕ}

/-- Explicit zig-zag matrix inverse $H^{(ZZM)}(\vec{a}^{-1}, \vec{d})$ with
$d_k = -c_k / (a_k a_{k+1})$. -/
def zigZagInv {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K) :
    Matrix (Fin M) (Fin M) K :=
  zigZagMatrix (fun j ↦ (a j)⁻¹)
    (fun k ↦ -c k / (a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩))

/-- Defining formula for `zigZagInv`. -/
theorem zigZagInv_def {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K) :
    zigZagInv a c =
      zigZagMatrix (fun j ↦ (a j)⁻¹)
        (fun k ↦ -c k / (a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩)) := rfl

/-- Entrywise evaluation of `zigZagInv`. -/
@[simp, grind =]
theorem zigZagInv_apply {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K)
    (i j : Fin M) :
    zigZagInv a c i j =
      zigZagMatrix (fun l ↦ (a l)⁻¹)
        (fun k ↦ -c k / (a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩)) i j := rfl

/-- Right-inverse identity `zigZagMatrix a c * zigZagInv a c = 1` when all diagonal entries
`a j` are nonzero. -/
theorem zigZagMatrix_mul_zigZagInv {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (ha : ∀ j, a j ≠ 0) :
    zigZagMatrix a c * zigZagInv a c = 1 := by
  rw [zigZagInv_def, zigZagMatrix_mul, ← zigZagMatrix_one_zero, zigZagMatrix_eq_iff]
  refine ⟨funext fun j ↦ mul_inv_cancel₀ (ha j), funext fun k ↦ ?_⟩
  have hk0 : a ⟨k.val, by omega⟩ ≠ 0 := ha _
  have hk1 : a ⟨k.val + 1, by omega⟩ ≠ 0 := ha _
  rw [zigZagMulOffDiag_apply, Pi.zero_apply]
  split_ifs <;> · field_simp; ring

/-- Left-inverse identity `zigZagInv a c * zigZagMatrix a c = 1` when all diagonal entries
`a j` are nonzero. -/
theorem zigZagInv_mul_zigZagMatrix {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (ha : ∀ j, a j ≠ 0) :
    zigZagInv a c * zigZagMatrix a c = 1 := by
  rw [zigZagInv_def, zigZagMatrix_mul, ← zigZagMatrix_one_zero, zigZagMatrix_eq_iff]
  refine ⟨funext fun j ↦ inv_mul_cancel₀ (ha j), funext fun k ↦ ?_⟩
  have hk0 : a ⟨k.val, by omega⟩ ≠ 0 := ha _
  have hk1 : a ⟨k.val + 1, by omega⟩ ≠ 0 := ha _
  rw [zigZagMulOffDiag_apply, Pi.zero_apply]
  split_ifs <;> · field_simp; ring

/-- Over a commutative ring `R`, `zigZagMatrix a c` is a unit if and only if every diagonal
parameter `a j` is a unit in `R`. -/
theorem isUnit_zigZagMatrix_commRing_iff {R : Type*} [CommRing R]
    (a : Fin M → R) (c : Fin (M - 1) → R) :
    IsUnit (zigZagMatrix a c) ↔ ∀ j, IsUnit (a j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_zigZagMatrix, IsUnit.prod_univ_iff]

/-- Over a field `K`, `zigZagMatrix a c` is a unit if and only if every diagonal parameter `a j`
is nonzero. -/
theorem isUnit_zigZagMatrix_iff {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K) :
    IsUnit (zigZagMatrix a c) ↔ ∀ j, a j ≠ 0 := by
  rw [isUnit_zigZagMatrix_commRing_iff]
  simp [isUnit_iff_ne_zero]

/-- Explicit inverse formula `(zigZagMatrix a c)⁻¹ = zigZagInv a c` when `∀ j, a j ≠ 0`. -/
theorem zigZagMatrix_inv {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (ha : ∀ j, a j ≠ 0) :
    (zigZagMatrix a c)⁻¹ = zigZagInv a c := by
  have hdet : IsUnit (zigZagMatrix a c).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_zigZagMatrix_iff a c).mpr ha)
  calc
    (zigZagMatrix a c)⁻¹ = (zigZagMatrix a c)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (zigZagMatrix a c)⁻¹ * (zigZagMatrix a c * zigZagInv a c) := by
      rw [zigZagMatrix_mul_zigZagInv a c ha]
    _ = (zigZagMatrix a c)⁻¹ * zigZagMatrix a c * zigZagInv a c := (Matrix.mul_assoc _ _ _).symm
    _ = zigZagInv a c := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- The matrix inverse `(zigZagMatrix a c)⁻¹` retains the zig-zag matrix property (including in
the singular case where the totalized inverse is `0`). -/
theorem isZigZagMatrix_inv {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K) :
    IsZigZagMatrix (zigZagMatrix a c)⁻¹ := by
  by_cases ha : ∀ j, a j ≠ 0
  · rw [zigZagMatrix_inv a c ha]; exact isZigZagMatrix_zigZagMatrix _ _
  · have hdet : ¬IsUnit (zigZagMatrix a c).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_zigZagMatrix_iff]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]
    exact ⟨0, 0, zigZagMatrix_zero.symm⟩

/-- Every natural power of `(zigZagMatrix a c)⁻¹` retains the zig-zag matrix property. -/
theorem isZigZagMatrix_inv_pow {K : Type*} [Field K] (a : Fin M → K) (c : Fin (M - 1) → K)
    (n : ℕ) : IsZigZagMatrix ((zigZagMatrix a c)⁻¹ ^ n) := by
  rcases isZigZagMatrix_inv a c with ⟨b, d, hbd⟩
  rw [hbd]
  exact isZigZagMatrix_pow b d n

/-- When `∀ j, a j ≠ 0`, inversion commutes with natural powers:
`((zigZagMatrix a c) ^ n)⁻¹ = (zigZagMatrix a c)⁻¹ ^ n`. -/
theorem zigZagMatrix_pow_inv {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    ((zigZagMatrix a c) ^ n)⁻¹ = (zigZagMatrix a c)⁻¹ ^ n := by
  let u : (Matrix (Fin M) (Fin M) K)ˣ :=
    ⟨zigZagMatrix a c, zigZagInv a c, zigZagMatrix_mul_zigZagInv a c ha,
      zigZagInv_mul_zigZagMatrix a c ha⟩
  have hu : (u : Matrix (Fin M) (Fin M) K) = zigZagMatrix a c := rfl
  have hu_inv : (↑u⁻¹ : Matrix (Fin M) (Fin M) K) = (zigZagMatrix a c)⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  have hun : (↑(u ^ n) : Matrix (Fin M) (Fin M) K) = (zigZagMatrix a c) ^ n := by
    rw [Units.val_pow_eq_pow_val, hu]
  calc
    ((zigZagMatrix a c) ^ n)⁻¹ = (↑(u ^ n) : Matrix (Fin M) (Fin M) K)⁻¹ := by rw [hun]
    _ = (↑((u ^ n)⁻¹) : Matrix (Fin M) (Fin M) K) := (Matrix.coe_units_inv (u ^ n)).symm
    _ = (↑(u⁻¹ ^ n) : Matrix (Fin M) (Fin M) K) := by rw [inv_pow]
    _ = (zigZagMatrix a c)⁻¹ ^ n := by rw [Units.val_pow_eq_pow_val, hu_inv]

end FiniteInverse

section InfiniteInverseAndSpectrum

/-- Explicit inverse infinite zig-zag matrix $H^{(ZZM)}(\vec{a}^{-1}, \vec{d})$ with
$d_k = -c_k / (a_k a_{k+1})$ in `Matrix.RcfMatrix ℕ K`. -/
def infZigZagInvRcfMatrix {K : Type*} [Field K] (a c : ℕ → K) : Matrix.RcfMatrix ℕ K :=
  infZigZagRcfMatrix (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1)))

/-- Defining formula for `infZigZagInvRcfMatrix`. -/
theorem infZigZagInvRcfMatrix_def {K : Type*} [Field K] (a c : ℕ → K) :
    infZigZagInvRcfMatrix a c =
      infZigZagRcfMatrix (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1))) := rfl

/-- Entrywise evaluation of `infZigZagInvRcfMatrix`. -/
@[simp, grind =]
theorem infZigZagInvRcfMatrix_entry {K : Type*} [Field K] (a c : ℕ → K) :
    (infZigZagInvRcfMatrix a c).entry =
      infZigZagMatrix (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1))) := rfl

/-- Explicit inverse infinite zig-zag matrix in `Matrix.ColFinite ℕ K`. -/
def infZigZagInvColFinite {K : Type*} [Field K] (a c : ℕ → K) : Matrix.ColFinite ℕ K :=
  infZigZagColFinite (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1)))

/-- Defining formula for `infZigZagInvColFinite`. -/
theorem infZigZagInvColFinite_def {K : Type*} [Field K] (a c : ℕ → K) :
    infZigZagInvColFinite a c =
      infZigZagColFinite (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1))) := rfl

/-- Entrywise evaluation of `infZigZagInvColFinite`. -/
@[simp, grind =]
theorem infZigZagInvColFinite_apply {K : Type*} [Field K] (a c : ℕ → K) (i j : ℕ) :
    infZigZagInvColFinite a c i j =
      infZigZagMatrix (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1))) i j := rfl

/-- Explicit inverse infinite transposed zig-zag matrix in `Matrix.RcfMatrix ℕ K`. -/
def infTransZigZagInvRcfMatrix {K : Type*} [Field K] (a c : ℕ → K) : Matrix.RcfMatrix ℕ K :=
  infTransZigZagRcfMatrix (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1)))

/-- Explicit inverse infinite transposed zig-zag matrix in `Matrix.ColFinite ℕ K`. -/
def infTransZigZagInvColFinite {K : Type*} [Field K] (a c : ℕ → K) : Matrix.ColFinite ℕ K :=
  infTransZigZagColFinite (fun n ↦ (a n)⁻¹) (fun k ↦ -c k / (a k * a (k + 1)))

@[simp]
private lemma rcfToColFinite_infZigZagInv {K : Type*} [Field K] (a c : ℕ → K) :
    rcfToColFinite (infZigZagInvRcfMatrix a c) = infZigZagInvColFinite a c := by
  ext i j; rfl

@[simp]
private lemma rcfToColFinite_infTransZigZagInv {K : Type*} [Field K] (a c : ℕ → K) :
    rcfToColFinite (infTransZigZagInvRcfMatrix a c) = infTransZigZagInvColFinite a c := by
  ext i j; rfl

private lemma infZigZagMulOffDiag_inv_left {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagMulOffDiag a (fun n ↦ (a n)⁻¹) c (fun k ↦ -c k / (a k * a (k + 1))) = 0 := by
  funext k; have hk0 := ha k; have hk1 := ha (k + 1)
  rw [infZigZagMulOffDiag_apply, Pi.zero_apply]; split_ifs <;> · field_simp; ring

private lemma infZigZagMulOffDiag_inv_right {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagMulOffDiag (fun n ↦ (a n)⁻¹) a (fun k ↦ -c k / (a k * a (k + 1))) c = 0 := by
  funext k; have hk0 := ha k; have hk1 := ha (k + 1)
  rw [infZigZagMulOffDiag_apply, Pi.zero_apply]; split_ifs <;> · field_simp; ring

/-- Right-inverse identity `infZigZagRcfMatrix a c * infZigZagInvRcfMatrix a c = 1` when
`∀ n, a n ≠ 0`. -/
theorem infZigZagRcfMatrix_mul_inv {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagRcfMatrix a c * infZigZagInvRcfMatrix a c = 1 := by
  rw [infZigZagInvRcfMatrix_def, infZigZagRcfMatrix_mul, infZigZagMulOffDiag_inv_left a c ha,
    ← infZigZagRcfMatrix_one_zero]
  congr 1; funext n; exact mul_inv_cancel₀ (ha n)

/-- Left-inverse identity `infZigZagInvRcfMatrix a c * infZigZagRcfMatrix a c = 1` when
`∀ n, a n ≠ 0`. -/
theorem infZigZagInv_mul_rcfMatrix {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagInvRcfMatrix a c * infZigZagRcfMatrix a c = 1 := by
  rw [infZigZagInvRcfMatrix_def, infZigZagRcfMatrix_mul, infZigZagMulOffDiag_inv_right a c ha,
    ← infZigZagRcfMatrix_one_zero]
  congr 1; funext n; exact inv_mul_cancel₀ (ha n)

/-- Right-inverse identity `infZigZagColFinite a c * infZigZagInvColFinite a c = 1` when
`∀ n, a n ≠ 0`. -/
theorem infZigZagColFinite_mul_inv {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagColFinite a c * infZigZagInvColFinite a c = 1 := by
  have h := congrArg rcfToColFinite (infZigZagRcfMatrix_mul_inv a c ha)
  simpa only [map_mul, map_one, rcfToColFinite_infZigZag, rcfToColFinite_infZigZagInv] using h

/-- Left-inverse identity `infZigZagInvColFinite a c * infZigZagColFinite a c = 1` when
`∀ n, a n ≠ 0`. -/
theorem infZigZagInv_mul_colFinite {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagInvColFinite a c * infZigZagColFinite a c = 1 := by
  have h := congrArg rcfToColFinite (infZigZagInv_mul_rcfMatrix a c ha)
  simpa only [map_mul, map_one, rcfToColFinite_infZigZag, rcfToColFinite_infZigZagInv] using h

private lemma infTransZigZagRcfMatrix_eq_one_of {R : Type*} [Semiring R]
    {a c : ℕ → R} (ha : ∀ n, a n = 1) (hc : ∀ k, c k = 0) :
    infTransZigZagRcfMatrix a c = 1 := by
  have ha' : a = 1 := funext ha; have hc' : c = 0 := funext hc; subst ha' hc'
  classical
  ext i j
  rw [infTransZigZagRcfMatrix_entry, Matrix.RcfMatrix.entry_one, infTransZigZagMatrix_apply_ite]
  split_ifs <;> simp

/-- Right-inverse identity `infTransZigZagRcfMatrix a c * infTransZigZagInvRcfMatrix a c = 1`
when `∀ n, a n ≠ 0`. -/
theorem infTransZigZagRcfMatrix_mul_inv {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infTransZigZagRcfMatrix a c * infTransZigZagInvRcfMatrix a c = 1 := by
  rw [infTransZigZagInvRcfMatrix, infTransZigZagRcfMatrix_mul]
  refine infTransZigZagRcfMatrix_eq_one_of (fun n ↦ mul_inv_cancel₀ (ha n)) fun k ↦ ?_
  have hk0 := ha k; have hk1 := ha (k + 1)
  rw [infTransZigZagMulOffDiag_apply]; split_ifs <;> · field_simp; ring

/-- Left-inverse identity `infTransZigZagInvRcfMatrix a c * infTransZigZagRcfMatrix a c = 1`
when `∀ n, a n ≠ 0`. -/
theorem infTransZigZagInv_mul_rcfMatrix {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infTransZigZagInvRcfMatrix a c * infTransZigZagRcfMatrix a c = 1 := by
  rw [infTransZigZagInvRcfMatrix, infTransZigZagRcfMatrix_mul]
  refine infTransZigZagRcfMatrix_eq_one_of (fun n ↦ inv_mul_cancel₀ (ha n)) fun k ↦ ?_
  have hk0 := ha k; have hk1 := ha (k + 1)
  rw [infTransZigZagMulOffDiag_apply]; split_ifs <;> · field_simp; ring

/-- Right-inverse identity `infTransZigZagColFinite a c * infTransZigZagInvColFinite a c = 1`
when `∀ n, a n ≠ 0`. -/
theorem infTransZigZagColFinite_mul_inv {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infTransZigZagColFinite a c * infTransZigZagInvColFinite a c = 1 := by
  have h := congrArg rcfToColFinite (infTransZigZagRcfMatrix_mul_inv a c ha)
  simpa only [map_mul, map_one, rcfToColFinite_infTransZigZag,
    rcfToColFinite_infTransZigZagInv] using h

/-- Left-inverse identity `infTransZigZagInvColFinite a c * infTransZigZagColFinite a c = 1`
when `∀ n, a n ≠ 0`. -/
theorem infTransZigZagInv_mul_colFinite {K : Type*} [Field K]
    (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infTransZigZagInvColFinite a c * infTransZigZagColFinite a c = 1 := by
  have h := congrArg rcfToColFinite (infTransZigZagInv_mul_rcfMatrix a c ha)
  simpa only [map_mul, map_one, rcfToColFinite_infTransZigZag,
    rcfToColFinite_infTransZigZagInv] using h

private lemma infZigZagMatrix_col_eq_zero_of_odd {R : Type*} [Zero R]
    (a c : ℕ → R) {k n : ℕ} (hn : Odd n) (hkn : k ≠ n) :
    infZigZagMatrix a c k n = 0 := by
  rcases Nat.even_or_odd k with hk | hk
  · exact infZigZagMatrix_of_even_row a c hk hkn
  · exact infZigZagMatrix_eq_zero_of_not_adj a c hkn (by grind) (by grind)

private lemma infTransZigZagMatrix_col_eq_zero_of_even {R : Type*} [Zero R]
    (a c : ℕ → R) {k n : ℕ} (hn : Even n) (hkn : k ≠ n) :
    infTransZigZagMatrix a c k n = 0 := by
  rw [infTransZigZagMatrix_apply]
  exact infZigZagMatrix_of_even_row a c hn (Ne.symm hkn)

private lemma ne_zero_of_mul_eq_one_row_support {K : Type*} [Field K]
    {A C : Matrix.ColFinite ℕ K} (hAC : A * C = 1) (n : ℕ)
    (hrow : ∀ k ≠ n, A n k = 0) : A n n ≠ 0 := by
  have h1 : (A * C) n n = 1 := by rw [hAC, Matrix.ColFinite.one_apply_same]
  rw [Matrix.ColFinite.mul_apply,
    finsum_eq_single _ n fun k hkn ↦ by rw [hrow k hkn, zero_mul]] at h1
  exact left_ne_zero_of_mul_eq_one h1

private lemma ne_zero_of_mul_eq_one_col_support {K : Type*} [Field K]
    {A C : Matrix.ColFinite ℕ K} (hCA : C * A = 1) (n : ℕ)
    (hcol : ∀ k ≠ n, A k n = 0) : A n n ≠ 0 := by
  have h2 : (C * A) n n = 1 := by rw [hCA, Matrix.ColFinite.one_apply_same]
  rw [Matrix.ColFinite.mul_apply,
    finsum_eq_single _ n fun k hkn ↦ by rw [hcol k hkn, mul_zero]] at h2
  exact right_ne_zero_of_mul_eq_one h2

/-- Over any field `K`, `infZigZagColFinite a c` is a unit in `Matrix.ColFinite ℕ K` if and only
if every diagonal parameter `a n` is nonzero. -/
theorem isUnit_infZigZagColFinite_iff {K : Type*} [Field K] (a c : ℕ → K) :
    IsUnit (infZigZagColFinite a c) ↔ ∀ n, a n ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ n
    rcases Nat.even_or_odd n with hn | hn
    · have h := ne_zero_of_mul_eq_one_row_support (A := infZigZagColFinite a c) (C := ↑u⁻¹)
        (by rw [← hu, Units.mul_inv]) n fun k hkn ↦
          infZigZagMatrix_of_even_row a c hn (Ne.symm hkn)
      simpa using h
    · have h := ne_zero_of_mul_eq_one_col_support (A := infZigZagColFinite a c) (C := ↑u⁻¹)
        (by rw [← hu, Units.inv_mul]) n fun k hkn ↦
          infZigZagMatrix_col_eq_zero_of_odd a c hn hkn
      simpa using h
  · intro ha
    exact ⟨⟨infZigZagColFinite a c, infZigZagInvColFinite a c,
      infZigZagColFinite_mul_inv a c ha, infZigZagInv_mul_colFinite a c ha⟩, rfl⟩

/-- Over any field `K`, `infZigZagRcfMatrix a c` is a unit in `Matrix.RcfMatrix ℕ K` if and only
if every diagonal parameter `a n` is nonzero. -/
theorem isUnit_infZigZagRcfMatrix_iff {K : Type*} [Field K] (a c : ℕ → K) :
    IsUnit (infZigZagRcfMatrix a c) ↔ ∀ n, a n ≠ 0 := by
  refine ⟨fun hu ↦ (isUnit_infZigZagColFinite_iff a c).mp ?_, fun ha ↦ ?_⟩
  · simpa only [rcfToColFinite_infZigZag] using hu.map rcfToColFinite
  · exact ⟨⟨infZigZagRcfMatrix a c, infZigZagInvRcfMatrix a c,
      infZigZagRcfMatrix_mul_inv a c ha, infZigZagInv_mul_rcfMatrix a c ha⟩, rfl⟩

/-- Over any field `K`, `infTransZigZagColFinite a c` is a unit in `Matrix.ColFinite ℕ K` if and
only if every diagonal parameter `a n` is nonzero. -/
theorem isUnit_infTransZigZagColFinite_iff {K : Type*} [Field K] (a c : ℕ → K) :
    IsUnit (infTransZigZagColFinite a c) ↔ ∀ n, a n ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ n
    rcases Nat.even_or_odd n with hn | hn
    · have h := ne_zero_of_mul_eq_one_col_support (A := infTransZigZagColFinite a c) (C := ↑u⁻¹)
        (by rw [← hu, Units.inv_mul]) n fun k hkn ↦
          infTransZigZagMatrix_col_eq_zero_of_even a c hn hkn
      simpa using h
    · have h := ne_zero_of_mul_eq_one_row_support (A := infTransZigZagColFinite a c) (C := ↑u⁻¹)
        (by rw [← hu, Units.mul_inv]) n fun k hkn ↦
          infTransZigZagMatrix_of_odd_row a c hn (Ne.symm hkn)
      simpa using h
  · intro ha
    exact ⟨⟨infTransZigZagColFinite a c, infTransZigZagInvColFinite a c,
      infTransZigZagColFinite_mul_inv a c ha, infTransZigZagInv_mul_colFinite a c ha⟩, rfl⟩

/-- Over any field `K`, `infTransZigZagRcfMatrix a c` is a unit in `Matrix.RcfMatrix ℕ K` if and
only if every diagonal parameter `a n` is nonzero. -/
theorem isUnit_infTransZigZagRcfMatrix_iff {K : Type*} [Field K] (a c : ℕ → K) :
    IsUnit (infTransZigZagRcfMatrix a c) ↔ ∀ n, a n ≠ 0 := by
  refine ⟨fun hu ↦ (isUnit_infTransZigZagColFinite_iff a c).mp ?_, fun ha ↦ ?_⟩
  · simpa only [rcfToColFinite_infTransZigZag] using hu.map rcfToColFinite
  · exact ⟨⟨infTransZigZagRcfMatrix a c, infTransZigZagInvRcfMatrix a c,
      infTransZigZagRcfMatrix_mul_inv a c ha, infTransZigZagInv_mul_rcfMatrix a c ha⟩, rfl⟩

/-- Every natural power of `infZigZagInvColFinite a c` retains the infinite zig-zag matrix
property. -/
theorem isInfZigZagColFinite_inv_pow {K : Type*} [Field K] (a c : ℕ → K) (n : ℕ) :
    IsInfZigZagColFinite ((infZigZagInvColFinite a c) ^ n) :=
  isInfZigZagColFinite_pow _ _ n

/-- `K`-algebra structure on `Matrix.ColFinite I R` for a field `K` and a `K`-algebra `R`,
given by scalar multiples of the identity matrix. -/
noncomputable instance instAlgebraColFinite {K I R : Type*}
    [Field K] [Ring R] [Algebra K R] : Algebra K (Matrix.ColFinite I R) where
  algebraMap :=
    { toFun := fun r ↦ Matrix.ColFinite.diagonal (fun _ ↦ algebraMap K R r)
      map_one' := by ext i j; simp [Matrix.ColFinite.one_def]
      map_mul' := fun r s ↦ by
        ext i j
        change Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R (r * s)) i j =
          (Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R r) *
            Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R s)) i j
        rw [Matrix.ColFinite.mul_diagonal_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.ColFinite.diagonal_apply_ne _ h]
      map_zero' := by
        ext i j
        change Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R 0) i j =
          (0 : Matrix.ColFinite I R) i j
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.ColFinite.diagonal_apply_ne _ h, Matrix.ColFinite.zero_apply]
      map_add' := fun r s ↦ by
        ext i j
        change Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R (r + s)) i j =
          Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R r) i j +
            Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R s) i j
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.ColFinite.diagonal_apply_ne _ h] }
  commutes' := fun r A ↦ by
    ext i j
    change (Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R r) * A) i j =
      (A * Matrix.ColFinite.diagonal (fun _ : I ↦ algebraMap K R r)) i j
    rw [Matrix.ColFinite.diagonal_mul_apply, Matrix.ColFinite.mul_diagonal_apply, Algebra.commutes]
  smul := fun r A ↦ Matrix.ColFinite.diagonal (fun _ ↦ algebraMap K R r) * A
  smul_def' := fun _ _ ↦ rfl

@[simp]
private lemma rcfToColFinite_algebraMap {K : Type*} [Field K] (μ : K) :
    rcfToColFinite (algebraMap K (Matrix.RcfMatrix ℕ K) μ) =
      algebraMap K (Matrix.ColFinite ℕ K) μ := by
  classical
  ext i j
  change (algebraMap K (Matrix.RcfMatrix ℕ K) μ).entry i j =
    Matrix.ColFinite.diagonal (fun _ : ℕ ↦ μ) i j
  rw [Matrix.RcfMatrix.entry_algebraMap, Matrix.ColFinite.diagonal_def]
  split_ifs <;> simp

private lemma algebraMap_sub_infZigZagRcfMatrix {K : Type*} [Field K] (a c : ℕ → K) (μ : K) :
    algebraMap K (Matrix.RcfMatrix ℕ K) μ - infZigZagRcfMatrix a c =
      infZigZagRcfMatrix (fun n ↦ μ - a n) (-c) := by
  classical
  ext i j
  rw [Matrix.RcfMatrix.entry_sub, Matrix.RcfMatrix.entry_algebraMap, infZigZagRcfMatrix_entry,
    infZigZagRcfMatrix_entry, infZigZagMatrix_apply, infZigZagMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, zero_sub, Pi.neg_apply]; split_ifs <;> simp

private lemma algebraMap_sub_infTransZigZagRcfMatrix {K : Type*} [Field K]
    (a c : ℕ → K) (μ : K) :
    algebraMap K (Matrix.RcfMatrix ℕ K) μ - infTransZigZagRcfMatrix a c =
      infTransZigZagRcfMatrix (fun n ↦ μ - a n) (-c) := by
  classical
  ext i j
  rw [Matrix.RcfMatrix.entry_sub, Matrix.RcfMatrix.entry_algebraMap, infTransZigZagRcfMatrix_entry,
    infTransZigZagRcfMatrix_entry, infTransZigZagMatrix_apply_ite, infTransZigZagMatrix_apply_ite]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, zero_sub, Pi.neg_apply]; split_ifs <;> simp

private lemma algebraMap_sub_infZigZagColFinite {K : Type*} [Field K] (a c : ℕ → K) (μ : K) :
    algebraMap K (Matrix.ColFinite ℕ K) μ - infZigZagColFinite a c =
      infZigZagColFinite (fun n ↦ μ - a n) (-c) := by
  have h := congrArg rcfToColFinite (algebraMap_sub_infZigZagRcfMatrix a c μ)
  simpa only [map_sub, rcfToColFinite_algebraMap, rcfToColFinite_infZigZag] using h

private lemma algebraMap_sub_infTransZigZagColFinite {K : Type*} [Field K]
    (a c : ℕ → K) (μ : K) :
    algebraMap K (Matrix.ColFinite ℕ K) μ - infTransZigZagColFinite a c =
      infTransZigZagColFinite (fun n ↦ μ - a n) (-c) := by
  have h := congrArg rcfToColFinite (algebraMap_sub_infTransZigZagRcfMatrix a c μ)
  simpa only [map_sub, rcfToColFinite_algebraMap, rcfToColFinite_infTransZigZag] using h

/-- Over any field `K`, the spectrum of `infZigZagColFinite a c` in `Matrix.ColFinite ℕ K`
coincides with `Set.range a`. -/
theorem spectrum_infZigZagColFinite {K : Type*} [Field K] (a c : ℕ → K) :
    spectrum K (infZigZagColFinite a c) = Set.range a := by
  ext μ
  rw [spectrum.mem_iff, algebraMap_sub_infZigZagColFinite, isUnit_infZigZagColFinite_iff]
  push Not; simp [sub_eq_zero, eq_comm]

/-- Over any field `K`, the spectrum of `infTransZigZagColFinite a c` in `Matrix.ColFinite ℕ K`
coincides with `Set.range a`. -/
theorem spectrum_infTransZigZagColFinite {K : Type*} [Field K] (a c : ℕ → K) :
    spectrum K (infTransZigZagColFinite a c) = Set.range a := by
  ext μ
  rw [spectrum.mem_iff, algebraMap_sub_infTransZigZagColFinite,
    isUnit_infTransZigZagColFinite_iff]
  push Not; simp [sub_eq_zero, eq_comm]

/-- Over any field `K`, the spectrum of `infZigZagRcfMatrix a c` in `Matrix.RcfMatrix ℕ K`
coincides with `Set.range a`. -/
theorem spectrum_infZigZagRcfMatrix {K : Type*} [Field K] (a c : ℕ → K) :
    spectrum K (infZigZagRcfMatrix a c) = Set.range a := by
  ext μ
  rw [spectrum.mem_iff, algebraMap_sub_infZigZagRcfMatrix, isUnit_infZigZagRcfMatrix_iff]
  push Not; simp [sub_eq_zero, eq_comm]

/-- Over any field `K`, the spectrum of `infTransZigZagRcfMatrix a c` in `Matrix.RcfMatrix ℕ K`
coincides with `Set.range a`. -/
theorem spectrum_infTransZigZagRcfMatrix {K : Type*} [Field K] (a c : ℕ → K) :
    spectrum K (infTransZigZagRcfMatrix a c) = Set.range a := by
  ext μ
  rw [spectrum.mem_iff, algebraMap_sub_infTransZigZagRcfMatrix,
    isUnit_infTransZigZagRcfMatrix_iff]
  push Not; simp [sub_eq_zero, eq_comm]

end InfiniteInverseAndSpectrum

end InverseAndInfiniteSpectrum

/-! ### 5. Diagonal conjugation and fraction-free negative-power identities -/

section ConjugationIdentities

section FiniteConjugation

variable {M : ℕ} {K : Type*} [Field K]

/-- Diagonal conjugation identity for the inverse of a finite zig-zag matrix:
$H^{(ZZM)}(\vec{a}, \vec{0}) [H^{(ZZM)}(\vec{a}, \vec{c})]^{-1} H^{(ZZM)}(\vec{a}, \vec{0})
= H^{(ZZM)}(\vec{a}, -\vec{c})$. -/
theorem zigZagMatrix_diag_mul_inv_mul_diag (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ j, a j ≠ 0) :
    zigZagMatrix a 0 * (zigZagMatrix a c)⁻¹ * zigZagMatrix a 0 = zigZagMatrix a (-c) := by
  rw [zigZagMatrix_inv a c ha, zigZagInv_def, zigZagMatrix_mul, zigZagMatrix_mul,
    zigZagMatrix_eq_iff]
  refine ⟨funext fun j ↦ ?_, funext fun k ↦ ?_⟩
  · have hj : a j ≠ 0 := ha j
    field_simp
  · have hk0 : a ⟨k.val, by omega⟩ ≠ 0 := ha _
    have hk1 : a ⟨k.val + 1, by omega⟩ ≠ 0 := ha _
    simp only [zigZagMulOffDiag_apply, Pi.zero_apply, Pi.neg_apply]
    split_ifs <;> · field_simp; ring

/-- Fraction-free conjugation identity for the inverse square of a finite zig-zag matrix:
$[H^{(ZZM)}(\vec{a}, \vec{0})]^2 [H^{(ZZM)}(\vec{a}, \vec{c})]^{-2} [H^{(ZZM)}(\vec{a}, \vec{0})]^2
= H^{(ZZM)}(\vec{a}^2, -\vec{\widetilde{c}})$ where $\widetilde{c}_k = c_k (a_k + a_{k+1})$. -/
theorem zigZagMatrix_diag_sq_mul_inv_sq_mul_diag_sq (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ j, a j ≠ 0) :
    (zigZagMatrix a 0) ^ 2 * ((zigZagMatrix a c) ^ 2)⁻¹ * (zigZagMatrix a 0) ^ 2 =
      zigZagMatrix (fun j ↦ a j ^ 2)
        (fun k ↦ -(c k * (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩))) := by
  have hdiag_sq : (zigZagMatrix a 0) ^ 2 = zigZagMatrix (fun j ↦ a j ^ 2) 0 := by
    rw [zigZagMatrix_pow, zigZagMatrix_eq_iff]
    exact ⟨rfl, funext fun k ↦ by simp⟩
  have hmat_sq :
      (zigZagMatrix a c) ^ 2 =
        zigZagMatrix (fun j ↦ a j ^ 2)
          (fun k ↦ c k * (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩)) := by
    rw [zigZagMatrix_pow, zigZagMatrix_eq_iff]
    exact ⟨rfl, funext fun k ↦ by simp [Finset.sum_range_succ, add_comm]⟩
  rw [hdiag_sq, hmat_sq]
  exact zigZagMatrix_diag_mul_inv_mul_diag (fun j ↦ a j ^ 2)
    (fun k ↦ c k * (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩))
    (fun j ↦ pow_ne_zero 2 (ha j))

/-- Variant of the fraction-free squared conjugation identity written with
`((zigZagMatrix a c)⁻¹) ^ 2`. -/
theorem zigZagMatrix_diag_sq_mul_inv_pow_two_mul_diag_sq (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ j, a j ≠ 0) :
    (zigZagMatrix a 0) ^ 2 * ((zigZagMatrix a c)⁻¹) ^ 2 * (zigZagMatrix a 0) ^ 2 =
      zigZagMatrix (fun j ↦ a j ^ 2)
        (fun k ↦ -(c k * (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩))) := by
  rw [← zigZagMatrix_pow_inv a c ha 2]
  exact zigZagMatrix_diag_sq_mul_inv_sq_mul_diag_sq a c ha

end FiniteConjugation

section InfiniteConjugation

variable {K : Type*} [Field K]

/-- Diagonal conjugation identity for `infZigZagRcfMatrix` and its explicit inverse
`infZigZagInvRcfMatrix`. -/
theorem infZigZagRcfMatrix_diag_mul_inv_mul_diag (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagRcfMatrix a 0 * infZigZagInvRcfMatrix a c * infZigZagRcfMatrix a 0 =
      infZigZagRcfMatrix a (-c) := by
  rw [infZigZagInvRcfMatrix_def, infZigZagRcfMatrix_mul, infZigZagRcfMatrix_mul]
  congr 1
  · funext n
    have hn : a n ≠ 0 := ha n
    field_simp
  · funext k
    have hk0 : a k ≠ 0 := ha k
    have hk1 : a (k + 1) ≠ 0 := ha (k + 1)
    simp only [infZigZagMulOffDiag_apply, Pi.zero_apply, Pi.neg_apply]
    split_ifs <;> · field_simp; ring

/-- Diagonal conjugation identity for `infZigZagColFinite` and its explicit inverse
`infZigZagInvColFinite`. -/
theorem infZigZagColFinite_diag_mul_inv_mul_diag (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    infZigZagColFinite a 0 * infZigZagInvColFinite a c * infZigZagColFinite a 0 =
      infZigZagColFinite a (-c) := by
  have h := congrArg rcfToColFinite (infZigZagRcfMatrix_diag_mul_inv_mul_diag a c ha)
  simpa only [map_mul, rcfToColFinite_infZigZag, rcfToColFinite_infZigZagInv] using h

/-- Fraction-free conjugation identity for the square of `infZigZagInvRcfMatrix`. -/
theorem infZigZagRcfMatrix_diag_sq_mul_inv_sq_mul_diag_sq (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    (infZigZagRcfMatrix a 0) ^ 2 * (infZigZagInvRcfMatrix a c) ^ 2 *
        (infZigZagRcfMatrix a 0) ^ 2 =
      infZigZagRcfMatrix (fun n ↦ a n ^ 2) (fun k ↦ -(c k * (a k + a (k + 1)))) := by
  have hdiag_sq : (infZigZagRcfMatrix a 0) ^ 2 = infZigZagRcfMatrix (fun n ↦ a n ^ 2) 0 := by
    rw [infZigZagRcfMatrix_pow]; congr 1; funext k; simp
  have hinv_sq :
      (infZigZagInvRcfMatrix a c) ^ 2 =
        infZigZagInvRcfMatrix (fun n ↦ a n ^ 2) (fun k ↦ c k * (a k + a (k + 1))) := by
    rw [sq, infZigZagInvRcfMatrix_def, infZigZagRcfMatrix_mul]
    congr 1
    · funext n; simp [sq]
    · funext k
      have hk0 : a k ≠ 0 := ha k
      have hk1 : a (k + 1) ≠ 0 := ha (k + 1)
      rw [infZigZagMulOffDiag_apply]
      split_ifs <;> · field_simp; ring
  rw [hdiag_sq, hinv_sq]
  exact infZigZagRcfMatrix_diag_mul_inv_mul_diag (fun n ↦ a n ^ 2)
    (fun k ↦ c k * (a k + a (k + 1))) (fun n ↦ pow_ne_zero 2 (ha n))

/-- Fraction-free conjugation identity for the square of `infZigZagInvColFinite`. -/
theorem infZigZagColFinite_diag_sq_mul_inv_sq_mul_diag_sq (a c : ℕ → K) (ha : ∀ n, a n ≠ 0) :
    (infZigZagColFinite a 0) ^ 2 * (infZigZagInvColFinite a c) ^ 2 *
        (infZigZagColFinite a 0) ^ 2 =
      infZigZagColFinite (fun n ↦ a n ^ 2) (fun k ↦ -(c k * (a k + a (k + 1)))) := by
  have h := congrArg rcfToColFinite (infZigZagRcfMatrix_diag_sq_mul_inv_sq_mul_diag_sq a c ha)
  simpa only [map_mul, map_pow, rcfToColFinite_infZigZag, rcfToColFinite_infZigZagInv] using h

end InfiniteConjugation

end ConjugationIdentities

end Papers.arxiv_2307_03439
