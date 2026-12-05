module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2301_06106.Defs

import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Papers.arxiv_2301_06106.CharpolyAndBaseCases
import Papers.arxiv_2301_06106.DivisionRing
import Papers.arxiv_2301_06106.InvertibleNilpotent
import Papers.arxiv_2301_06106.Section2PrimeChar
import Papers.arxiv_2301_06106.SquareZeroAPI

/-!
# Main Decomposition Theorem for Nilpotent Matrices

Formalization of Corollaries 3.11, 3.12, and 3.13, the combinatorial Jordan-block pairing lemma,
and Theorem 3.14 characterizing nilpotent matrices over any field
that decompose as the sum of a torsion matrix and a square-zero matrix. All proofs use only
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06106.charpoly_matT_even`, `Papers.arxiv_2301_06106.charpoly_matT'_even`,
  `Papers.arxiv_2301_06106.matT_pow_eq_one_even`,
  `Papers.arxiv_2301_06106.decomp_singleJordanAndZeros_even`: Corollary 3.11.
* `Papers.arxiv_2301_06106.charpoly_matT_odd_three_mul`,
  `Papers.arxiv_2301_06106.charpoly_matT_four_mul_add_one_even`,
  `Papers.arxiv_2301_06106.charpoly_matT'_four_mul_add_one_odd`,
  `Papers.arxiv_2301_06106.charpoly_matT_four_mul_add_three_even`,
  `Papers.arxiv_2301_06106.charpoly_matT'_four_mul_add_three_odd`: Corollary 3.12.
* `Papers.arxiv_2301_06106.exists_sq_zero_pow_eq_one_odd`,
  `Papers.arxiv_2301_06106.decomp_singleJordanAndZeros_odd`: Corollary 3.13.
* `Papers.arxiv_2301_06106.decomp_singleJordanAndZeros`: unified decomposition of
  `singleJordanAndZeros n s` over any ring when `2 * (s + 1) ≤ n`.
* `Papers.arxiv_2301_06106.decomp_sigmaBlockDiag`: block-diagonal sums preserve
  `IsTorsionNilpotentDecomp`.
* `Papers.arxiv_2301_06106.decomp_sigmaBlockDiag_singleJordanZero_of_rank_bound`: any
  block-diagonal direct sum of nilpotent Jordan blocks over any ring with `n ≤ 2 * ∑ i, (r i - 1)`
  decomposes as a torsion matrix plus a square-zero matrix.
* `Papers.arxiv_2301_06106.isTorsionNilpotentDecomp_two_iff_of_isNilpotent`: Theorem 3.14: a
  nilpotent matrix `A : Matrix (Fin n) (Fin n) F` over a field `F` decomposes as `T + N` with
  `IsOfFinOrder T` and `N ^ 2 = 0` iff `n ≤ 2 * A.rank`.

## Source correspondence

* Section 3, Corollary 3.11 (`main.tex:718-720`): `charpoly_matT_even`,
  `charpoly_matT'_even`, `matT_pow_eq_one_even`, `decomp_singleJordanAndZeros_even`.
* Section 3, Corollary 3.12 (`main.tex:728-740`): `charpoly_matT_odd_three_mul`,
  `charpoly_matT_four_mul_add_one_even`, `charpoly_matT'_four_mul_add_one_odd`,
  `charpoly_matT_four_mul_add_three_even`, `charpoly_matT'_four_mul_add_three_odd`.
* Section 3, Corollary 3.13 (`main.tex:745-747`): `exists_sq_zero_pow_eq_one_odd`,
  `decomp_singleJordanAndZeros_odd` (using the exact exponent `d = (4 * m + 4) * (2 * m + 1)` in
  cases (2)(c)-(d) so that `(X ^ (2 * m + 2) + 1) * (X ^ (2 * m + 1) - 1) ∣ X ^ d - 1` holds over
  `ℤ[X]`, strengthening Corollary 3.13 to arbitrary rings).
* Section 3, Theorem 3.14 (`main.tex:761-763`):
  `isTorsionNilpotentDecomp_two_iff_of_isNilpotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open Polynomial
open scoped Matrix

/-! ### Integral base-change helpers and polynomial divisibility -/

section IntegralHelpers

private lemma map_eOne_intCast {R : Type*} [Ring R] (n a b : ℕ) :
    (eOne (R := ℤ) n a b).map (Int.castRingHom R) = eOne (R := R) n a b := by
  ext i j
  simp only [Matrix.map_apply, eOne_apply]
  split_ifs <;> simp

private lemma map_singleJordanAndZeros_intCast {R : Type*} [Ring R] (n s : ℕ) :
    (singleJordanAndZeros (R := ℤ) n s).map (Int.castRingHom R) =
      singleJordanAndZeros (R := R) n s := by
  ext i j
  simp only [Matrix.map_apply, singleJordanAndZeros_apply]
  split_ifs <;> simp

private lemma map_signDiag_intCast {R : Type*} [Ring R] {n : ℕ} (a b : ℕ) :
    (signDiag (n := n) (R := ℤ) a b).map (Int.castRingHom R) = signDiag (n := n) (R := R) a b := by
  ext i j
  simp only [Matrix.map_apply, signDiag_apply]
  split_ifs <;> simp

private lemma map_matN_intCast {R : Type*} [Ring R] (n s r : ℕ) :
    (matN (R := ℤ) n s r).map (Int.castRingHom R) = matN (R := R) n s r := by
  let φ := RingHom.mapMatrix (m := Fin n) (Int.castRingHom R)
  change φ (matN (R := ℤ) n s r) = matN (R := R) n s r
  have he : ∀ a b, φ (eOne (R := ℤ) n a b) = eOne (R := R) n a b := map_eOne_intCast n
  by_cases hs : s = 0
  · subst hs
    rw [matN_zero, matN_zero, map_neg, he]
  · rw [matN_of_ne_zero n hs, matN_of_ne_zero n hs]
    simp only [map_sub, map_add, map_sum, he]

private lemma map_matN'_intCast {R : Type*} [Ring R] (n s r : ℕ) :
    (matN' (R := ℤ) n s r).map (Int.castRingHom R) = matN' (R := R) n s r := by
  let φ := RingHom.mapMatrix (m := Fin n) (Int.castRingHom R)
  change φ (matN' (R := ℤ) n s r) = matN' (R := R) n s r
  by_cases hs : s = 0
  · subst hs
    rw [matN'_zero, matN'_zero, map_neg]
    exact congrArg Neg.neg (map_eOne_intCast n 1 n)
  · rw [matN'_of_ne_zero n hs, matN'_of_ne_zero n hs, map_mul, map_mul]
    have hsd : φ (signDiag (n := n) (R := ℤ) (n - 2 * s - r) (n - s - r - 1)) =
        signDiag (n := n) (R := R) (n - 2 * s - r) (n - s - r - 1) :=
      map_signDiag_intCast _ _
    have hN : φ (matN (R := ℤ) n s r) = matN (R := R) n s r := map_matN_intCast n s r
    rw [hsd, hN]

private lemma map_matT_intCast {R : Type*} [Ring R] (n s r : ℕ) :
    (matT (R := ℤ) n s r).map (Int.castRingHom R) = matT (R := R) n s r := by
  let φ := RingHom.mapMatrix (m := Fin n) (Int.castRingHom R)
  change φ (singleJordanAndZeros (R := ℤ) n s - matN (R := ℤ) n s r) =
    singleJordanAndZeros (R := R) n s - matN (R := R) n s r
  rw [map_sub]
  exact congrArg₂ (· - ·) (map_singleJordanAndZeros_intCast n s) (map_matN_intCast n s r)

private lemma map_matT'_intCast {R : Type*} [Ring R] (n s r : ℕ) :
    (matT' (R := ℤ) n s r).map (Int.castRingHom R) = matT' (R := R) n s r := by
  let φ := RingHom.mapMatrix (m := Fin n) (Int.castRingHom R)
  change φ (singleJordanAndZeros (R := ℤ) n s - matN' (R := ℤ) n s r) =
    singleJordanAndZeros (R := R) n s - matN' (R := R) n s r
  rw [map_sub]
  exact congrArg₂ (· - ·) (map_singleJordanAndZeros_intCast n s) (map_matN'_intCast n s r)

/-- If `M.charpoly ∣ X ^ d - 1` over a commutative ring, then `M ^ d = 1`. -/
private lemma pow_eq_one_of_charpoly_dvd_X_pow_sub_one {R : Type*} [CommRing R] {n d : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hdvd : M.charpoly ∣ Polynomial.X ^ d - 1) :
    M ^ d = 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have h0 : Polynomial.aeval M (Polynomial.X ^ d - 1 : R[X]) = 0 := by
    rw [hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one] at h0
  exact sub_eq_zero.mp h0

/-- For any commutative ring `R` and integers `a, b : ℕ` with `b` odd,
`(X ^ a + 1) * (X ^ b - 1) ∣ X ^ (2 * a * b) - 1` in `R[X]`. -/
private lemma X_pow_add_one_mul_X_pow_sub_one_dvd {R : Type*} [CommRing R] {a b : ℕ} (hb : Odd b) :
    ((Polynomial.X : R[X]) ^ a + 1) * (Polynomial.X ^ b - 1) ∣
      Polynomial.X ^ (2 * a * b) - 1 := by
  have h1 : (Polynomial.X : R[X]) ^ a + 1 ∣ Polynomial.X ^ (a * b) + 1 := by
    refine ⟨∑ i ∈ Finset.range b, (-(Polynomial.X : R[X]) ^ a) ^ i, ?_⟩
    have hgeom := geom_sum_mul (-(Polynomial.X : R[X]) ^ a) b
    rw [hb.neg_pow, ← pow_mul] at hgeom
    calc
      (Polynomial.X : R[X]) ^ (a * b) + 1
          = -(-(Polynomial.X : R[X]) ^ (a * b) - 1) := by ring
      _ = -((∑ i ∈ Finset.range b, (-(Polynomial.X : R[X]) ^ a) ^ i) *
            (-(Polynomial.X : R[X]) ^ a - 1)) := by rw [hgeom]
      _ = ((Polynomial.X : R[X]) ^ a + 1) *
            ∑ i ∈ Finset.range b, (-(Polynomial.X : R[X]) ^ a) ^ i := by ring
  have h2 : (Polynomial.X : R[X]) ^ b - 1 ∣ Polynomial.X ^ (a * b) - 1 := by
    refine ⟨∑ i ∈ Finset.range a, ((Polynomial.X : R[X]) ^ b) ^ i, ?_⟩
    have hgeom := geom_sum_mul ((Polynomial.X : R[X]) ^ b) a
    rw [← pow_mul, mul_comm b a] at hgeom
    rw [mul_comm ((Polynomial.X : R[X]) ^ b - 1)]
    exact hgeom.symm
  have hprod : ((Polynomial.X : R[X]) ^ a + 1) * (Polynomial.X ^ b - 1) ∣
      (Polynomial.X ^ (a * b) + 1) * (Polynomial.X ^ (a * b) - 1) :=
    mul_dvd_mul h1 h2
  have hsq : ((Polynomial.X : R[X]) ^ (a * b) + 1) * (Polynomial.X ^ (a * b) - 1) =
      Polynomial.X ^ (2 * a * b) - 1 := by
    have hpow : (Polynomial.X : R[X]) ^ (a * b) * Polynomial.X ^ (a * b) =
        Polynomial.X ^ (2 * a * b) := by
      rw [← pow_add, show a * b + a * b = 2 * a * b by ring]
    calc
      ((Polynomial.X : R[X]) ^ (a * b) + 1) * (Polynomial.X ^ (a * b) - 1)
          = Polynomial.X ^ (a * b) * Polynomial.X ^ (a * b) - 1 := by ring
      _ = Polynomial.X ^ (2 * a * b) - 1 := by rw [hpow]
  rwa [hsq] at hprod

end IntegralHelpers

/-! ### Corollary 3.11 (even `n`), Corollary 3.12, and Corollary 3.13 (odd `n`) -/

section CorollariesSectionThree

/-- **Corollary 3.11 (characteristic polynomial of $T_{s,r}$)**: for even `n`,
`2 * (s + 1) ≤ n`, and `r = n / 2 - s - 1`, the characteristic polynomial of `matT n s r` over any
commutative ring is `X ^ n - 1`. -/
theorem charpoly_matT_even {R : Type*} [CommRing R] {n s : ℕ} (hn : Even n)
    (hns : 2 * (s + 1) ≤ n) :
    (matT (R := R) n s (n / 2 - s - 1)).charpoly = Polynomial.X ^ n - 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hnr : 1 + 2 * s + (m - s - 1) < m + m := by omega
  have hmul : ((Polynomial.X : R[X]) ^ m - 1) * (Polynomial.X ^ m + 1) =
      Polynomial.X ^ (m + m) - 1 := by
    have hpow : (Polynomial.X : R[X]) ^ m * Polynomial.X ^ m = Polynomial.X ^ (m + m) :=
      (pow_add Polynomial.X m m).symm
    calc
      ((Polynomial.X : R[X]) ^ m - 1) * (Polynomial.X ^ m + 1)
          = Polynomial.X ^ m * Polynomial.X ^ m - 1 := by ring
      _ = Polynomial.X ^ (m + m) - 1 := by rw [hpow]
  set α := s / 3
  have hmod : s = 3 * α ∨ s = 3 * α + 1 ∨ s = 3 * α + 2 := by omega
  rcases hmod with hs | hs | hs
  · rw [hs] at hns hnr ⊢
    exact charpoly_matT_three_mul hns hnr
  · rw [hs] at hns hnr ⊢
    have h1 : m - (3 * α + 1) - 1 + 3 * α + 2 = m := by omega
    have h2 : m + m - (m - (3 * α + 1) - 1) - 3 * α - 2 = m := by omega
    rcases Nat.even_or_odd α with hα | hα
    · rw [charpoly_matT_three_mul_add_one_even hα (by omega) hnr, h1, h2, hmul]
    · rw [charpoly_matT_three_mul_add_one_odd hα (by omega) hnr, h1, h2, mul_comm, hmul]
  · rw [hs] at hns hnr ⊢
    have h1 : m - (3 * α + 2) - 1 + 3 * α + 3 = m := by omega
    have h2 : m + m - (m - (3 * α + 2) - 1) - 3 * α - 3 = m := by omega
    rcases Nat.even_or_odd α with hα | hα
    · rw [charpoly_matT_three_mul_add_two_even hα (by omega) hnr, h1, h2, mul_comm, hmul]
    · rw [charpoly_matT_three_mul_add_two_odd hα (by omega) hnr, h1, h2, hmul]

/-- **Corollary 3.11 (characteristic polynomial of $T'_{s,r}$)**: for even `n`,
`2 * (s + 1) ≤ n`, and `r = n / 2 - s - 1`, the characteristic polynomial of `matT' n s r` over any
commutative ring is `X ^ n - 1`. -/
theorem charpoly_matT'_even {R : Type*} [CommRing R] {n s : ℕ} (hn : Even n)
    (hns : 2 * (s + 1) ≤ n) :
    (matT' (R := R) n s (n / 2 - s - 1)).charpoly = Polynomial.X ^ n - 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hnr : 1 + 2 * s + (m - s - 1) < m + m := by omega
  have hmul : ((Polynomial.X : R[X]) ^ m - 1) * (Polynomial.X ^ m + 1) =
      Polynomial.X ^ (m + m) - 1 := by
    have hpow : (Polynomial.X : R[X]) ^ m * Polynomial.X ^ m = Polynomial.X ^ (m + m) :=
      (pow_add Polynomial.X m m).symm
    calc
      ((Polynomial.X : R[X]) ^ m - 1) * (Polynomial.X ^ m + 1)
          = Polynomial.X ^ m * Polynomial.X ^ m - 1 := by ring
      _ = Polynomial.X ^ (m + m) - 1 := by rw [hpow]
  set α := s / 3
  have hmod : s = 3 * α ∨ s = 3 * α + 1 ∨ s = 3 * α + 2 := by omega
  rcases hmod with hs | hs | hs
  · rw [hs] at hns hnr ⊢
    exact charpoly_matT'_three_mul hns hnr
  · rw [hs] at hns hnr ⊢
    have h1 : m - (3 * α + 1) - 1 + 3 * α + 2 = m := by omega
    have h2 : m + m - (m - (3 * α + 1) - 1) - 3 * α - 2 = m := by omega
    rcases Nat.even_or_odd α with hα | hα
    · rw [charpoly_matT'_three_mul_add_one_even hα (by omega) hnr, h1, h2, mul_comm, hmul]
    · rw [charpoly_matT'_three_mul_add_one_odd hα (by omega) hnr, h1, h2, hmul]
  · rw [hs] at hns hnr ⊢
    have h1 : m - (3 * α + 2) - 1 + 3 * α + 3 = m := by omega
    have h2 : m + m - (m - (3 * α + 2) - 1) - 3 * α - 3 = m := by omega
    rcases Nat.even_or_odd α with hα | hα
    · rw [charpoly_matT'_three_mul_add_two_even hα (by omega) hnr, h1, h2, hmul]
    · rw [charpoly_matT'_three_mul_add_two_odd hα (by omega) hnr, h1, h2, mul_comm, hmul]

/-- **Corollary 3.11 (torsion identity)**: for even `n` and `2 * (s + 1) ≤ n`,
`(matT n s (n / 2 - s - 1)) ^ n = 1` over any ring `R`. -/
theorem matT_pow_eq_one_even {R : Type*} [Ring R] {n s : ℕ} (hn : Even n)
    (hns : 2 * (s + 1) ≤ n) :
    (matT (R := R) n s (n / 2 - s - 1)) ^ n = 1 := by
  have hZ : (matT (R := ℤ) n s (n / 2 - s - 1)) ^ n = 1 :=
    pow_eq_one_of_charpoly_dvd_X_pow_sub_one (by rw [charpoly_matT_even hn hns])
  rw [← map_matT_intCast (R := R) n s (n / 2 - s - 1), ← Matrix.map_pow, hZ,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Corollary 3.11 (decomposition)**: for even `n` and `2 * (s + 1) ≤ n`,
`singleJordanAndZeros n s` decomposes over any ring `R` as a torsion matrix plus a square-zero
matrix. -/
theorem decomp_singleJordanAndZeros_even {R : Type*} [Ring R] {n s : ℕ} (hn : Even n)
    (hns : 2 * (s + 1) ≤ n) :
    IsTorsionNilpotentDecomp (singleJordanAndZeros (R := R) n s) 2 := by
  refine ⟨matT n s (n / 2 - s - 1), matN n s (n / 2 - s - 1), ?_, ?_, ?_⟩
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, matT_pow_eq_one_even hn hns⟩
  · exact matN_sq_eq_zero hns (by obtain ⟨m, rfl⟩ := hn; omega)
  · rw [matT_def, sub_add_cancel]

/-- **Corollary 3.12 (1)**: for odd `n`, `2 * (s + 1) ≤ n`, `s = 3 * α`, and any `r` with
`1 + 2 * s + r < n`, the characteristic polynomial of `matT n s r` is `X ^ n - 1`. -/
theorem charpoly_matT_odd_three_mul {R : Type*} [CommRing R] {n α r : ℕ}
    (hns : 2 * (3 * α + 1) ≤ n) (hnr : 1 + 2 * (3 * α) + r < n) :
    (matT (R := R) n (3 * α) r).charpoly = Polynomial.X ^ n - 1 :=
  charpoly_matT_three_mul hns hnr

/-- **Corollary 3.12 (2)(a)**: for `n = 4 * m + 1`, even `α`, `s = 3 * α + 1` or `s = 3 * α + 2`,
`2 * (s + 1) ≤ n`, and `r = 2 * m - s`, the characteristic polynomial of `matT n s r` is
`(X ^ (2 * m) + 1) * (X ^ (2 * m + 1) - 1)`. -/
theorem charpoly_matT_four_mul_add_one_even {R : Type*} [CommRing R] {m α s : ℕ} (hα : Even α)
    (hs : s = 3 * α + 1 ∨ s = 3 * α + 2) (hns : 2 * (s + 1) ≤ 4 * m + 1) :
    (matT (R := R) (4 * m + 1) s (2 * m - s)).charpoly =
      (Polynomial.X ^ (2 * m) + 1) * (Polynomial.X ^ (2 * m + 1) - 1) := by
  rcases hs with rfl | rfl
  · rw [charpoly_matT_three_mul_add_one_even hα (by omega) (by omega), mul_comm,
      show 2 * m - (3 * α + 1) + 3 * α + 2 = 2 * m + 1 by omega,
      show 4 * m + 1 - (2 * m - (3 * α + 1)) - 3 * α - 2 = 2 * m by omega]
  · rw [charpoly_matT_three_mul_add_two_even hα (by omega) (by omega),
      show 2 * m - (3 * α + 2) + 3 * α + 3 = 2 * m + 1 by omega,
      show 4 * m + 1 - (2 * m - (3 * α + 2)) - 3 * α - 3 = 2 * m by omega]

/-- **Corollary 3.12 (2)(b)**: for `n = 4 * m + 1`, odd `α`, `s = 3 * α + 1` or `s = 3 * α + 2`,
`2 * (s + 1) ≤ n`, and `r = 2 * m - s`, the characteristic polynomial of `matT' n s r` is
`(X ^ (2 * m) + 1) * (X ^ (2 * m + 1) - 1)`. -/
theorem charpoly_matT'_four_mul_add_one_odd {R : Type*} [CommRing R] {m α s : ℕ} (hα : Odd α)
    (hs : s = 3 * α + 1 ∨ s = 3 * α + 2) (hns : 2 * (s + 1) ≤ 4 * m + 1) :
    (matT' (R := R) (4 * m + 1) s (2 * m - s)).charpoly =
      (Polynomial.X ^ (2 * m) + 1) * (Polynomial.X ^ (2 * m + 1) - 1) := by
  rcases hs with rfl | rfl
  · rw [charpoly_matT'_three_mul_add_one_odd hα (by omega) (by omega), mul_comm,
      show 2 * m - (3 * α + 1) + 3 * α + 2 = 2 * m + 1 by omega,
      show 4 * m + 1 - (2 * m - (3 * α + 1)) - 3 * α - 2 = 2 * m by omega]
  · rw [charpoly_matT'_three_mul_add_two_odd hα (by omega) (by omega),
      show 2 * m - (3 * α + 2) + 3 * α + 3 = 2 * m + 1 by omega,
      show 4 * m + 1 - (2 * m - (3 * α + 2)) - 3 * α - 3 = 2 * m by omega]

/-- **Corollary 3.12 (2)(c)**: for `n = 4 * m + 3`, even `α`, `s = 3 * α + 1` or `s = 3 * α + 2`,
`2 * (s + 1) ≤ n`, and `r = 2 * m - s`, the characteristic polynomial of `matT n s r` is
`(X ^ (2 * m + 2) + 1) * (X ^ (2 * m + 1) - 1)`. -/
theorem charpoly_matT_four_mul_add_three_even {R : Type*} [CommRing R] {m α s : ℕ} (hα : Even α)
    (hs : s = 3 * α + 1 ∨ s = 3 * α + 2) (hns : 2 * (s + 1) ≤ 4 * m + 3) :
    (matT (R := R) (4 * m + 3) s (2 * m - s)).charpoly =
      (Polynomial.X ^ (2 * m + 2) + 1) * (Polynomial.X ^ (2 * m + 1) - 1) := by
  rcases hs with rfl | rfl
  · rw [charpoly_matT_three_mul_add_one_even hα (by omega) (by omega), mul_comm,
      show 2 * m - (3 * α + 1) + 3 * α + 2 = 2 * m + 1 by omega,
      show 4 * m + 3 - (2 * m - (3 * α + 1)) - 3 * α - 2 = 2 * m + 2 by omega]
  · rw [charpoly_matT_three_mul_add_two_even hα (by omega) (by omega),
      show 2 * m - (3 * α + 2) + 3 * α + 3 = 2 * m + 1 by omega,
      show 4 * m + 3 - (2 * m - (3 * α + 2)) - 3 * α - 3 = 2 * m + 2 by omega]

/-- **Corollary 3.12 (2)(d)**: for `n = 4 * m + 3`, odd `α`, `s = 3 * α + 1` or `s = 3 * α + 2`,
`2 * (s + 1) ≤ n`, and `r = 2 * m - s`, the characteristic polynomial of `matT' n s r` is
`(X ^ (2 * m + 2) + 1) * (X ^ (2 * m + 1) - 1)`. -/
theorem charpoly_matT'_four_mul_add_three_odd {R : Type*} [CommRing R] {m α s : ℕ} (hα : Odd α)
    (hs : s = 3 * α + 1 ∨ s = 3 * α + 2) (hns : 2 * (s + 1) ≤ 4 * m + 3) :
    (matT' (R := R) (4 * m + 3) s (2 * m - s)).charpoly =
      (Polynomial.X ^ (2 * m + 2) + 1) * (Polynomial.X ^ (2 * m + 1) - 1) := by
  rcases hs with rfl | rfl
  · rw [charpoly_matT'_three_mul_add_one_odd hα (by omega) (by omega), mul_comm,
      show 2 * m - (3 * α + 1) + 3 * α + 2 = 2 * m + 1 by omega,
      show 4 * m + 3 - (2 * m - (3 * α + 1)) - 3 * α - 2 = 2 * m + 2 by omega]
  · rw [charpoly_matT'_three_mul_add_two_odd hα (by omega) (by omega),
      show 2 * m - (3 * α + 2) + 3 * α + 3 = 2 * m + 1 by omega,
      show 4 * m + 3 - (2 * m - (3 * α + 2)) - 3 * α - 3 = 2 * m + 2 by omega]

/-- **Corollary 3.13**: for odd `n` and `2 * (s + 1) ≤ n` over any ring `R`
(in particular any field of characteristic `0`), there exist a square-zero matrix `N` and `d ≥ 1`
such that `(singleJordanAndZeros n s - N) ^ d = 1`. -/
theorem exists_sq_zero_pow_eq_one_odd {R : Type*} [Ring R] {n s : ℕ} (hn : Odd n)
    (hns : 2 * (s + 1) ≤ n) :
    ∃ N : Matrix (Fin n) (Fin n) R, N ^ 2 = 0 ∧
      ∃ d : ℕ, 1 ≤ d ∧ (singleJordanAndZeros n s - N) ^ d = 1 := by
  set α := s / 3
  have hmod : s = 3 * α ∨ s = 3 * α + 1 ∨ s = 3 * α + 2 := by omega
  rcases hmod with hs0 | hs12
  · refine ⟨matN n s 0, matN_sq_eq_zero hns (by omega), n, by omega, ?_⟩
    rw [← matT_def, ← map_matT_intCast (R := R) n s 0, ← Matrix.map_pow]
    have hZ : (matT (R := ℤ) n s 0) ^ n = 1 := by
      rw [hs0]
      exact pow_eq_one_of_charpoly_dvd_X_pow_sub_one
        (by rw [charpoly_matT_odd_three_mul (by omega) (by omega)])
    rw [hZ, Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨k, rfl⟩ := hn
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h4 : 2 * (m + m) + 1 = 4 * m + 1 := by omega
      rw [h4] at hns ⊢
      have hm_pos : 1 ≤ m := by omega
      have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
      rcases Nat.even_or_odd α with hα | hα
      · refine ⟨matN (4 * m + 1) s (2 * m - s), matN_sq_eq_zero hns (by omega),
          2 * (2 * m) * (2 * m + 1), by nlinarith, ?_⟩
        rw [← matT_def, ← map_matT_intCast (R := R) (4 * m + 1) s (2 * m - s), ← Matrix.map_pow]
        have hZ : (matT (R := ℤ) (4 * m + 1) s (2 * m - s)) ^ (2 * (2 * m) * (2 * m + 1)) = 1 :=
          pow_eq_one_of_charpoly_dvd_X_pow_sub_one
            (by rw [charpoly_matT_four_mul_add_one_even hα hs12 hns]
                exact X_pow_add_one_mul_X_pow_sub_one_dvd hodd)
        rw [hZ, Matrix.map_one _ (map_zero _) (map_one _)]
      · refine ⟨matN' (4 * m + 1) s (2 * m - s), matN'_sq_eq_zero hns (by omega),
          2 * (2 * m) * (2 * m + 1), by nlinarith, ?_⟩
        rw [← matT'_def, ← map_matT'_intCast (R := R) (4 * m + 1) s (2 * m - s), ← Matrix.map_pow]
        have hZ : (matT' (R := ℤ) (4 * m + 1) s (2 * m - s)) ^ (2 * (2 * m) * (2 * m + 1)) = 1 :=
          pow_eq_one_of_charpoly_dvd_X_pow_sub_one
            (by rw [charpoly_matT'_four_mul_add_one_odd hα hs12 hns]
                exact X_pow_add_one_mul_X_pow_sub_one_dvd hodd)
        rw [hZ, Matrix.map_one _ (map_zero _) (map_one _)]
    · have h4 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
      rw [h4] at hns ⊢
      have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
      rcases Nat.even_or_odd α with hα | hα
      · refine ⟨matN (4 * m + 3) s (2 * m - s), matN_sq_eq_zero hns (by omega),
          2 * (2 * m + 2) * (2 * m + 1), by nlinarith, ?_⟩
        rw [← matT_def, ← map_matT_intCast (R := R) (4 * m + 3) s (2 * m - s), ← Matrix.map_pow]
        have hZ : (matT (R := ℤ) (4 * m + 3) s (2 * m - s)) ^
            (2 * (2 * m + 2) * (2 * m + 1)) = 1 :=
          pow_eq_one_of_charpoly_dvd_X_pow_sub_one
            (by rw [charpoly_matT_four_mul_add_three_even hα hs12 hns]
                exact X_pow_add_one_mul_X_pow_sub_one_dvd hodd)
        rw [hZ, Matrix.map_one _ (map_zero _) (map_one _)]
      · refine ⟨matN' (4 * m + 3) s (2 * m - s), matN'_sq_eq_zero hns (by omega),
          2 * (2 * m + 2) * (2 * m + 1), by nlinarith, ?_⟩
        rw [← matT'_def, ← map_matT'_intCast (R := R) (4 * m + 3) s (2 * m - s), ← Matrix.map_pow]
        have hZ : (matT' (R := ℤ) (4 * m + 3) s (2 * m - s)) ^
            (2 * (2 * m + 2) * (2 * m + 1)) = 1 :=
          pow_eq_one_of_charpoly_dvd_X_pow_sub_one
            (by rw [charpoly_matT'_four_mul_add_three_odd hα hs12 hns]
                exact X_pow_add_one_mul_X_pow_sub_one_dvd hodd)
        rw [hZ, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Corollary 3.13 (decomposition)**: for odd `n` and `2 * (s + 1) ≤ n`,
`singleJordanAndZeros n s` decomposes over any ring `R` as a torsion matrix plus a square-zero
matrix. -/
theorem decomp_singleJordanAndZeros_odd {R : Type*} [Ring R] {n s : ℕ} (hn : Odd n)
    (hns : 2 * (s + 1) ≤ n) :
    IsTorsionNilpotentDecomp (singleJordanAndZeros (R := R) n s) 2 := by
  obtain ⟨N, hN2, d, hd, hpow⟩ := exists_sq_zero_pow_eq_one_odd (R := R) hn hns
  exact ⟨singleJordanAndZeros n s - N, N,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨d, by omega, hpow⟩, hN2, (sub_add_cancel _ _).symm⟩

/-- Unified decomposition of `singleJordanAndZeros n s` over any ring `R` whenever
`2 * (s + 1) ≤ n`. -/
theorem decomp_singleJordanAndZeros {R : Type*} [Ring R] {n s : ℕ} (hns : 2 * (s + 1) ≤ n) :
    IsTorsionNilpotentDecomp (singleJordanAndZeros (R := R) n s) 2 := by
  rcases Nat.even_or_odd n with hn | hn
  · exact decomp_singleJordanAndZeros_even hn hns
  · exact decomp_singleJordanAndZeros_odd hn hns

end CorollariesSectionThree

/-! ### Block-diagonal decompositions and Jordan-block pairing -/

section BlockPairing

/-- If every diagonal block `A i` decomposes as a torsion matrix plus a nilpotent matrix of index
at most `k`, then so does `Matrix.sigmaBlockDiag r hsum A`. -/
theorem decomp_sigmaBlockDiag {R : Type*} [Ring R] {p n k : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i : Fin p, r i = n) (A : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) R)
    (hA : ∀ i : Fin p, IsTorsionNilpotentDecomp (A i) k) :
    IsTorsionNilpotentDecomp (Matrix.sigmaBlockDiag r hsum A) k := by
  choose T N hT hN hTN using hA
  have hord : ∀ i : Fin p, ∃ d : ℕ, 0 < d ∧ (T i) ^ d = 1 :=
    fun i ↦ isOfFinOrder_iff_pow_eq_one.mp (hT i)
  choose d hd_pos hd_pow using hord
  let D : ℕ := ∏ i : Fin p, d i
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ hd_pos i
  refine ⟨Matrix.sigmaBlockDiag r hsum T, Matrix.sigmaBlockDiag r hsum N, ?_, ?_, ?_⟩
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨D, hD_pos, ?_⟩
    rw [← Matrix.sigmaBlockDiag_pow]
    have hpow_one : (fun i : Fin p ↦ (T i) ^ D) =
        (1 : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) R) := by
      funext i
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
      change (T i) ^ D = 1
      rw [show D = d i * q from hq, pow_mul, hd_pow i, one_pow]
    rw [hpow_one, Matrix.sigmaBlockDiag_one]
  · rw [← Matrix.sigmaBlockDiag_pow]
    have hpow_zero : (fun i : Fin p ↦ (N i) ^ k) =
        (0 : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) R) := by
      funext i
      exact hN i
    rw [hpow_zero, Matrix.sigmaBlockDiag_zero]
  · rw [← Matrix.sigmaBlockDiag_add]
    congr 1
    funext i
    exact hTN i

/-- Greedy allocation: if `c ≤ ∑ j : Fin k, cap j`, then there exists `s : Fin k → ℕ` with
`s j ≤ cap j` for all `j` and `∑ j, s j = c`. -/
private lemma exists_allocation_le {k : ℕ} (cap : Fin k → ℕ) (c : ℕ)
    (hc : c ≤ ∑ j : Fin k, cap j) :
    ∃ s : Fin k → ℕ, (∀ j, s j ≤ cap j) ∧ ∑ j : Fin k, s j = c := by
  induction k generalizing c with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hc
    exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp [hc]⟩
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hc
    set s₀ := min c (cap 0)
    have hs₀_le_c : s₀ ≤ c := min_le_left _ _
    have hs₀_le_cap : s₀ ≤ cap 0 := min_le_right _ _
    have hrem : c - s₀ ≤ ∑ j : Fin k, cap j.succ := by omega
    obtain ⟨s', hs'_le, hs'_sum⟩ := ih (fun j ↦ cap j.succ) (c - s₀) hrem
    refine ⟨Fin.cons s₀ s', ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simpa using hs₀_le_cap
      · simpa using hs'_le j'
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hs'_sum]
      omega

/-- Any block-diagonal direct sum of lower nilpotent Jordan blocks `singleJordanAndZeros (r i) 0`
of positive sizes summing to `n` with `n ≤ 2 * ∑ i, (r i - 1)` decomposes over any ring `R` as a
torsion matrix plus a square-zero matrix. -/
theorem decomp_sigmaBlockDiag_singleJordanZero_of_rank_bound {R : Type*} [Ring R] {p n : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i : Fin p, r i = n) (hr : ∀ i : Fin p, 0 < r i)
    (hrank : n ≤ 2 * ∑ i : Fin p, (r i - 1)) :
    IsTorsionNilpotentDecomp
      (Matrix.sigmaBlockDiag r hsum fun i ↦ singleJordanAndZeros (R := R) (r i) 0) 2 := by
  classical
  let Sbig : Finset (Fin p) := Finset.univ.filter fun i ↦ 2 ≤ r i
  let Sone : Finset (Fin p) := Finset.univ.filter fun i ↦ r i = 1
  have hdisj : Disjoint Sbig Sone := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Sbig, Sone, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : Sbig ∪ Sone = Finset.univ := by
    ext i
    simp only [Sbig, Sone, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hr i
    omega
  let k := Sbig.card
  let c := Sone.card
  let eBig : Fin k ≃ {i : Fin p // i ∈ Sbig} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sbig)).symm
  let eOne : Fin c ≃ {i : Fin p // i ∈ Sone} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sone)).symm
  have hrBig : ∀ j : Fin k, 2 ≤ r (eBig j).1 := fun j ↦
    (Finset.mem_filter.mp (eBig j).2).2
  have hrOne : ∀ t : Fin c, r (eOne t).1 = 1 := fun t ↦
    (Finset.mem_filter.mp (eOne t).2).2
  have hsum_split : ∑ i : Fin p, r i = (∑ j : Fin k, r (eBig j).1) + c := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ Sbig, r i = ∑ j : Fin k, r (eBig j).1 := by
      rw [← Finset.sum_attach Sbig r]
      exact (Equiv.sum_comp eBig (fun x : {i // i ∈ Sbig} ↦ r x.1)).symm
    have h2 : ∑ i ∈ Sone, r i = c := by
      calc
        ∑ i ∈ Sone, r i = ∑ _i ∈ Sone, 1 :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = c := by simp [c]
    rw [h1, h2]
  have hrank_split : ∑ i : Fin p, (r i - 1) = ∑ j : Fin k, (r (eBig j).1 - 1) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ Sbig, (r i - 1) = ∑ j : Fin k, (r (eBig j).1 - 1) := by
      rw [← Finset.sum_attach Sbig (fun i ↦ r i - 1)]
      exact (Equiv.sum_comp eBig (fun x : {i // i ∈ Sbig} ↦ r x.1 - 1)).symm
    have h2 : ∑ i ∈ Sone, (r i - 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
    rw [h1, h2, add_zero]
  have hcap : c ≤ ∑ j : Fin k, (r (eBig j).1 - 2) := by
    have h2eq : ∑ j : Fin k, r (eBig j).1 + ∑ j : Fin k, (r (eBig j).1 - 2) =
        2 * ∑ j : Fin k, (r (eBig j).1 - 1) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := hrBig j
      omega
    omega
  obtain ⟨s, hs_le, hs_sum⟩ := exists_allocation_le (fun j ↦ r (eBig j).1 - 2) c hcap
  let m : Fin k → ℕ := fun j ↦ r (eBig j).1 + s j
  have hm_sum : ∑ j : Fin k, m j = n := by
    simp only [m, Finset.sum_add_distrib, hs_sum]
    omega
  let B₁ : Matrix (Fin n) (Fin n) R :=
    Matrix.sigmaBlockDiag r hsum fun i ↦ singleJordanAndZeros (r i) 0
  let B₂ : Matrix (Fin n) (Fin n) R :=
    Matrix.sigmaBlockDiag m hm_sum fun j ↦ singleJordanAndZeros (m j) (s j)
  have hB₂_decomp : IsTorsionNilpotentDecomp B₂ 2 := by
    refine decomp_sigmaBlockDiag m hm_sum _ fun j ↦ ?_
    refine decomp_singleJordanAndZeros ?_
    have h1 := hrBig j
    have h2 := hs_le j
    dsimp [m]
    omega
  -- Construct the permutation equivalence between the indices of `B₂` and `B₁`.
  let σ₁ : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let σ₂ : (Σ j : Fin k, Fin (m j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hm_sum)
  let τ : (Σ j : Fin k, Fin (s j)) ≃ Fin c := finSigmaFinEquiv.trans (finCongr hs_sum)
  let φFun : (Σ j : Fin k, Fin (m j)) → (Σ i : Fin p, Fin (r i)) := fun ⟨j, t⟩ ↦
    if ht : t.1 < r (eBig j).1 then
      ⟨(eBig j).1, ⟨t.1, ht⟩⟩
    else
      let u := τ ⟨j, ⟨t.1 - r (eBig j).1, by have := t.2; dsimp only [m] at this; omega⟩⟩
      ⟨(eOne u).1, ⟨0, by rw [hrOne u]; omega⟩⟩
  let φInv : (Σ i : Fin p, Fin (r i)) → (Σ j : Fin k, Fin (m j)) := fun ⟨i, t⟩ ↦
    if hi : i ∈ Sbig then
      let j := eBig.symm ⟨i, hi⟩
      have hrij : r (eBig j).1 = r i := by simp [j]
      ⟨j, ⟨t.1, by dsimp [m]; omega⟩⟩
    else
      have hiOne : i ∈ Sone := by
        have hmem : i ∈ Sbig ∪ Sone := by rw [hunion]; exact Finset.mem_univ i
        exact (Finset.mem_union.mp hmem).resolve_left hi
      let p' := τ.symm (eOne.symm ⟨i, hiOne⟩)
      ⟨p'.1, ⟨r (eBig p'.1).1 + p'.2.1, by dsimp [m]; omega⟩⟩
  have hφ_left : Function.LeftInverse φInv φFun := by
    rintro ⟨j, t⟩
    dsimp only [φFun]
    split_ifs with ht
    · dsimp only [φInv]
      rw [dite_eq_left (eBig j).2]
      have hj : eBig.symm ⟨(eBig j).1, (eBig j).2⟩ = j := by simp
      exact Sigma.ext hj ((Fin.heq_ext_iff (congrArg m hj)).mpr rfl)
    · dsimp only [φInv]
      have ht_lt : t.1 < r (eBig j).1 + s j := t.2
      set u := τ ⟨j, ⟨t.1 - r (eBig j).1, by omega⟩⟩
      have hnot : (eOne u).1 ∉ Sbig := fun hmem ↦
        Finset.disjoint_left.mp hdisj hmem (eOne u).2
      rw [dite_eq_right hnot]
      have hu : eOne.symm ⟨(eOne u).1, (eOne u).2⟩ = u := by simp
      have hp' : τ.symm (eOne.symm ⟨(eOne u).1, (eOne u).2⟩) =
          ⟨j, ⟨t.1 - r (eBig j).1, by omega⟩⟩ := by
        rw [hu]
        exact τ.symm_apply_apply _
      have hv : (τ.symm (eOne.symm ⟨(eOne u).1, (eOne u).2⟩)).1 = j := congrArg Sigma.fst hp'
      have h2 : (τ.symm (eOne.symm ⟨(eOne u).1, (eOne u).2⟩)).2.1 = t.1 - r (eBig j).1 := by
        rw [hp']
      refine Sigma.ext hv ((Fin.heq_ext_iff (congrArg m hv)).mpr ?_)
      simp only [hv, h2]
      omega
  have hφ_right : Function.RightInverse φInv φFun := by
    rintro ⟨i, t⟩
    dsimp only [φInv]
    split_ifs with hi
    · dsimp only [φFun]
      set j := eBig.symm ⟨i, hi⟩
      have hej : (eBig j).1 = i := by simp [j]
      have hlt : t.1 < r (eBig j).1 := by rw [hej]; exact t.2
      rw [dite_eq_left hlt]
      exact Sigma.ext hej ((Fin.heq_ext_iff (congrArg r hej)).mpr rfl)
    · dsimp only [φFun]
      have hiOne : i ∈ Sone := by
        have hmem : i ∈ Sbig ∪ Sone := by rw [hunion]; exact Finset.mem_univ i
        exact (Finset.mem_union.mp hmem).resolve_left hi
      set p' := τ.symm (eOne.symm ⟨i, hiOne⟩)
      have hnot : ¬ (r (eBig p'.1).1 + p'.2.1 < r (eBig p'.1).1) := by omega
      rw [dite_eq_right hnot]
      have hmk : (⟨p'.1, ⟨r (eBig p'.1).1 + p'.2.1 - r (eBig p'.1).1, by omega⟩⟩ :
          Σ j : Fin k, Fin (s j)) = p' := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext
        simp
      have hu : τ ⟨p'.1, ⟨r (eBig p'.1).1 + p'.2.1 - r (eBig p'.1).1, by omega⟩⟩ =
          eOne.symm ⟨i, hiOne⟩ := by
        rw [hmk]
        exact τ.apply_symm_apply _
      have he1 : (eOne (τ ⟨p'.1, ⟨r (eBig p'.1).1 + p'.2.1 - r (eBig p'.1).1, by omega⟩⟩)).1 =
          i := by
        rw [hu]
        simp
      have hri : r i = 1 := (Finset.mem_filter.mp hiOne).2
      refine Sigma.ext he1 ((Fin.heq_ext_iff (congrArg r he1)).mpr ?_)
      dsimp only
      omega
  let φ : (Σ j : Fin k, Fin (m j)) ≃ (Σ i : Fin p, Fin (r i)) :=
    ⟨φFun, φInv, hφ_left, hφ_right⟩
  let π : Fin n ≃ Fin n := σ₁.symm.trans (φ.symm.trans σ₂)
  have hB₁_same : ∀ (i : Fin p) (a b : Fin (r i)),
      B₁ (σ₁ ⟨i, a⟩) (σ₁ ⟨i, b⟩) = singleJordanAndZeros (R := R) (r i) 0 a b := fun i a b ↦
    Matrix.sigmaBlockDiag_apply_same r hsum
      (fun i ↦ singleJordanAndZeros (R := R) (r i) 0) i a b
  have hB₁_ne : ∀ {i₁ i₂ : Fin p}, i₁ ≠ i₂ → ∀ (a : Fin (r i₁)) (b : Fin (r i₂)),
      B₁ (σ₁ ⟨i₁, a⟩) (σ₁ ⟨i₂, b⟩) = 0 := fun hne a b ↦
    Matrix.sigmaBlockDiag_apply_ne r hsum
      (fun i ↦ singleJordanAndZeros (R := R) (r i) 0) hne a b
  have hB₂_same : ∀ (j : Fin k) (a b : Fin (m j)),
      B₂ (σ₂ ⟨j, a⟩) (σ₂ ⟨j, b⟩) = singleJordanAndZeros (R := R) (m j) (s j) a b := fun j a b ↦
    Matrix.sigmaBlockDiag_apply_same m hm_sum
      (fun j ↦ singleJordanAndZeros (R := R) (m j) (s j)) j a b
  have hB₂_ne : ∀ {j₁ j₂ : Fin k}, j₁ ≠ j₂ → ∀ (a : Fin (m j₁)) (b : Fin (m j₂)),
      B₂ (σ₂ ⟨j₁, a⟩) (σ₂ ⟨j₂, b⟩) = 0 := fun hne a b ↦
    Matrix.sigmaBlockDiag_apply_ne m hm_sum
      (fun j ↦ singleJordanAndZeros (R := R) (m j) (s j)) hne a b
  have hreindex : B₁.reindex π π = B₂ := by
    ext a b
    obtain ⟨⟨j₁, t₁⟩, rfl⟩ := σ₂.surjective a
    obtain ⟨⟨j₂, t₂⟩, rfl⟩ := σ₂.surjective b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hπ_symm : ∀ x, π.symm (σ₂ x) = σ₁ (φ x) := fun x ↦ by simp [π]
    rw [hπ_symm ⟨j₁, t₁⟩, hπ_symm ⟨j₂, t₂⟩]
    have hB₂_eq : B₂ (σ₂ ⟨j₁, t₁⟩) (σ₂ ⟨j₂, t₂⟩) =
        if j₁ = j₂ ∧ t₁.1 = t₂.1 + 1 ∧ t₂.1 + 1 < r (eBig j₂).1 then 1 else 0 := by
      by_cases hjj : j₁ = j₂
      · subst hjj
        rw [hB₂_same, singleJordanAndZeros_apply]
        have hsub : m j₁ - s j₁ = r (eBig j₁).1 := by dsimp [m]; omega
        simp [hsub]
      · rw [hB₂_ne hjj]
        simp [hjj]
    rw [hB₂_eq]
    dsimp only [φ, Equiv.coe_fn_mk, φFun]
    by_cases ht₁ : t₁.1 < r (eBig j₁).1
    · rw [dite_eq_left ht₁]
      by_cases ht₂ : t₂.1 < r (eBig j₂).1
      · rw [dite_eq_left ht₂]
        by_cases hjj : j₁ = j₂
        · subst hjj
          rw [hB₁_same, singleJordanAndZeros_apply, tsub_zero]
          simp
        · have hne_idx : (eBig j₁).1 ≠ (eBig j₂).1 := fun h ↦
            hjj (eBig.injective (Subtype.ext h))
          rw [hB₁_ne hne_idx]
          simp [hjj]
      · rw [dite_eq_right ht₂]
        generalize τ ⟨j₂, ⟨t₂.1 - r (eBig j₂).1, _⟩⟩ = u₂
        have hne_idx : (eBig j₁).1 ≠ (eOne u₂).1 := fun h ↦
          Finset.disjoint_left.mp hdisj (eBig j₁).2 (h ▸ (eOne u₂).2)
        rw [hB₁_ne hne_idx, ite_eq_right (fun h ↦ ht₂ (by omega))]
    · rw [dite_eq_right ht₁]
      by_cases ht₂ : t₂.1 < r (eBig j₂).1
      · rw [dite_eq_left ht₂]
        generalize τ ⟨j₁, ⟨t₁.1 - r (eBig j₁).1, _⟩⟩ = u₁
        have hne_idx : (eOne u₁).1 ≠ (eBig j₂).1 := fun h ↦
          Finset.disjoint_left.mp hdisj (eBig j₂).2 (h ▸ (eOne u₁).2)
        rw [hB₁_ne hne_idx, ite_eq_right (fun h ↦ ht₁ (by rcases h with ⟨rfl, h1, h2⟩; omega))]
      · rw [dite_eq_right ht₂, ite_eq_right (fun h ↦ ht₂ (by omega))]
        generalize τ ⟨j₁, ⟨t₁.1 - r (eBig j₁).1, _⟩⟩ = u₁
        generalize τ ⟨j₂, ⟨t₂.1 - r (eBig j₂).1, _⟩⟩ = u₂
        by_cases hu : (eOne u₁).1 = (eOne u₂).1
        · have hu_eq : u₁ = u₂ := eOne.injective (Subtype.ext hu)
          subst hu_eq
          rw [hB₁_same, singleJordanAndZeros_apply]
          simp
        · exact hB₁_ne hu _ _
  have hsim : Matrix.IsSimilar B₁ B₂ := hreindex ▸ Matrix.IsSimilar.reindex π B₁
  exact isTorsionNilpotentDecomp_of_isSimilar hsim hB₂_decomp

end BlockPairing

/-! ### Theorem 3.14: Main theorem over fields -/

section MainFieldTheorem

/-- **Theorem 3.14**: any nilpotent matrix
`A : Matrix (Fin n) (Fin n) F` over an arbitrary field `F` can be written as the sum of a torsion
matrix and a square-zero matrix if and only if its rank is at least `n / 2`
(i.e., `n ≤ 2 * A.rank`). -/
theorem isTorsionNilpotentDecomp_two_iff_of_isNilpotent {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsNilpotent A) :
    IsTorsionNilpotentDecomp A 2 ↔ n ≤ 2 * A.rank := by
  constructor
  · rintro ⟨T, N, hT, hN2, hsum⟩
    exact (isUnit_add_pow_eq_zero_iff (by omega : 1 ≤ 2) A).mp ⟨T, N, hT.isUnit, hN2, hsum⟩
  · intro hrank
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
    · exact decomp_of_isNilpotent_charP (by omega) hp hrank hA
    · obtain ⟨p, r, hsum, hr_pos, hsim, hdivRank⟩ :=
        exists_isSimilar_sigmaBlockDiag_singleJordanZero_of_divisionRing A hA
      rw [Matrix.divRingRank_eq_rank_of_field] at hdivRank
      rw [hdivRank] at hrank
      exact isTorsionNilpotentDecomp_of_isSimilar hsim
        (decomp_sigmaBlockDiag_singleJordanZero_of_rank_bound r hsum hr_pos hrank)

end MainFieldTheorem

end Papers.arxiv_2301_06106
