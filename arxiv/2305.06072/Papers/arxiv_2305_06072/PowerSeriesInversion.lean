module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Zriaa, Mohammed Mouçouf, "Explicit,
   recurrent, determinantal expressions of the $k$th power of formal power series and
   applications to the generalized Bernoulli numbers", arXiv:2305.06072 (v1),
   https://arxiv.org/abs/2305.06072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.ToeplitzHessenberg
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2305_06072.PowerSeriesPowers

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Wronski's Determinant Formula, Finite-Polynomial Inversion, and Series Recurrences

This module formalizes Section 1 of Zriaa and Mouçouf (`arXiv:2305.06072v1`): the mutual
Toeplitz-Hessenberg determinant identities for the partition function $p(n)$ and Euler's
pentagonal series (lines 120–143), Wronski's determinant formula for reciprocals of invertible
formal power series (Theorem 1.3), finite polynomial inversion (Theorem 1.4), the multinomial
identity for $\binom{n + k - 1}{n}$ (Corollary 1.5), the double-sum expansion of nonnegative
powers $S^k$ (Theorem 1.6), and the doubly-indexed recursive formulas for $S^k$ (Theorems 1.7
and 1.8).

## Main declarations

- `Papers.arxiv_2305_06072.coeff_inv_eq_det_lowerToeplitzHessenberg`,
  `Papers.arxiv_2305_06072.coeff_inv_one_eq_det_lowerToeplitzHessenberg`,
  `Papers.arxiv_2305_06072.coeff_inv_eq_sum_partitionMultiplicities`: Wronski's determinantal
  and multinomial formulas for $S^{-1}$ (Theorem 1.3).
- `Papers.arxiv_2305_06072.card_partition_eq_det_lowerToeplitzHessenberg`,
  `Papers.arxiv_2305_06072.coeff_pentagonalSeries_eq_det_lowerToeplitzHessenberg`: mutual
  Toeplitz-Hessenberg determinant identities for $p(n)$ and Euler's pentagonal series
  (lines 120–143).
- `Papers.arxiv_2305_06072.coeff_inv_one_sub_finite_sum`,
  `Papers.arxiv_2305_06072.coeff_inv_one_sub_finite_sum_factorial`: inversion of
  $1 - \sum_{m=1}^k a_m X^m$ in multinomial and factorial-fraction forms (Theorem 1.4).
- `Papers.arxiv_2305_06072.choose_add_sub_one_eq_sum_partitionMultiplicities`: multinomial
  identity for $\binom{n + k - 1}{n}$ (Corollary 1.5).
- `Papers.arxiv_2305_06072.coeff_zero_pow_eq_constantCoeff_pow_mul_choose`,
  `Papers.arxiv_2305_06072.coeff_pow_eq_sum_partitionMultiplicitiesOfSum`: double-sum expansion
  of $S^k$ for $n = 0$ and $n \ge 1$ (Theorem 1.6).
- `Papers.arxiv_2305_06072.hatCoeff`,
  `Papers.arxiv_2305_06072.coeff_pow_succ_eq_sum_hatCoeff`: auxiliary coefficients
  $\widehat{\mathbf{a}}_n^{(k)}$ and convolution expansion of $S^k$ (Theorem 1.7).
- `Papers.arxiv_2305_06072.coeff_pow_succ_rec`: recursive formula for $[X^{n+1}](S^k)$
  (Theorem 1.8).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.06072v1`, Section 1):

- Partition and Euler pentagonal determinant identities (lines 120–143):
  `card_partition_eq_det_lowerToeplitzHessenberg`,
  `coeff_pentagonalSeries_eq_det_lowerToeplitzHessenberg`.
- Theorem 1.3 (`\label{Thm f1}`, lines 222–244):
  `coeff_inv_eq_det_lowerToeplitzHessenberg`, `coeff_inv_one_eq_det_lowerToeplitzHessenberg`,
  `coeff_inv_eq_sum_partitionMultiplicities`.
- Theorem 1.4 (`\label{thm f2}`, lines 267–275): `coeff_inv_one_sub_finite_sum`,
  `coeff_inv_one_sub_finite_sum_factorial`.
- Corollary 1.5 (lines 277–283): `choose_add_sub_one_eq_sum_partitionMultiplicities`.
- Theorem 1.6 (`\label{eq:double}`, lines 296–313):
  `coeff_zero_pow_eq_constantCoeff_pow_mul_choose`,
  `coeff_pow_eq_sum_partitionMultiplicitiesOfSum`.
- Theorem 1.7 (`\label{thm: gggg}`, lines 322–342): `hatCoeff`, `coeff_pow_succ_eq_sum_hatCoeff`.
- Theorem 1.8 (`\label{thm:bern}`, lines 347–358): `coeff_pow_succ_rec`.

## Formalization notes

None for this portion of Section 1.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2305_06072

section PowerSeriesInversion

variable {R : Type*} [CommRing R]

private lemma ring_choose_neg_one_val (l : ℕ) : Ring.choose (-1 : ℤ) l = (-1 : ℤ) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Ring.choose_succ_succ (-1 : ℤ) l
    simp only [neg_add_cancel, Ring.choose_zero_succ] at h
    rw [pow_succ']
    linarith [h, ih]

/-! ### 1. Wronski's determinant formula and finite-polynomial inversion -/

/-- **Theorem 1.3 (`Thm f1`, Wronski's determinant formula)**: for any unit power series
$u \in (R\llbracket X \rrbracket)^\times$ with constant term $a_0 \in R^\times$, the $n$-th
coefficient of $u^{-1}$ is $(-1)^n a_0^{-(n+1)} \det TH_n(a_0, a_1, \dots, a_n)$. -/
theorem coeff_inv_eq_det_lowerToeplitzHessenberg (u : (R⟦X⟧)ˣ) (a₀ : Rˣ)
    (ha₀ : PowerSeries.constantCoeff (u : R⟦X⟧) = (a₀ : R)) (n : ℕ) :
    PowerSeries.coeff n (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (-1 : R) ^ n * ((a₀ ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R) *
        (Matrix.lowerToeplitzHessenberg n fun m ↦ PowerSeries.coeff m (u : R⟦X⟧)).det := by
  rw [← zpow_neg_one, coeff_zpow_eq_bracketEval_charPolyTH u a₀ ha₀ (-1) n,
    bracketEval_neg_one_eq n (natDegree_charPolyTH_le n _) a₀]
  congr 1
  rw [charPolyTH_def, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    Matrix.det_lowerToeplitzHessenberg]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
    Matrix.toeplitzHessenberg_apply]
  split_ifs with hij
  · cases hdiff : j.val + 1 - i.val with
    | zero =>
      simp [ha₀]
    | succ m =>
      simp
  · simp

/-- Unit-constant specialization of Wronski's determinant formula (covering the mutual
determinantal inversion of the Euler pentagonal series and partition generating series on lines
120–143 of `arXiv:2305.06072`): when $[X^0] u = 1$,
$[X^n](u^{-1}) = (-1)^n \det TH_n(1, a_1, \dots, a_n)$. -/
theorem coeff_inv_one_eq_det_lowerToeplitzHessenberg (u : (R⟦X⟧)ˣ)
    (ha₀ : PowerSeries.constantCoeff (u : R⟦X⟧) = 1) (n : ℕ) :
    PowerSeries.coeff n (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (-1 : R) ^ n *
        (Matrix.lowerToeplitzHessenberg n fun m ↦ PowerSeries.coeff m (u : R⟦X⟧)).det := by
  have h := coeff_inv_eq_det_lowerToeplitzHessenberg u 1 ha₀ n
  simpa using h

end PowerSeriesInversion

section PartitionPentagonalDeterminants

private lemma constantCoeff_pentagonalSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (PowerSeries.pentagonalSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hp0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [← hp0, PowerSeries.coeff_pentagonalSeries_pentagonal]
  simp

/-- **Partition determinant identity (lines 120–131)**: expressing the integer partition
function $p(n)$ as $(-1)^n \det TH_n(1, a_1, \dots, a_n)$ where
$\sum_{m \ge 0} a_m X^m = \prod_{k \ge 1} (1 - X^k)$ is Euler's pentagonal series. -/
theorem card_partition_eq_det_lowerToeplitzHessenberg (R : Type*) [CommRing R] (n : ℕ) :
    (Fintype.card n.Partition : R) =
      (-1 : R) ^ n *
        (Matrix.lowerToeplitzHessenberg n fun m ↦
          (PowerSeries.pentagonalSeries R).coeff m).det := by
  let u : (R⟦X⟧)ˣ :=
    { val := PowerSeries.pentagonalSeries R
      inv := Nat.Partition.partitionSeries R
      val_inv := Nat.Partition.pentagonalSeries_mul_partitionSeries R
      inv_val := Nat.Partition.partitionSeries_mul_pentagonalSeries R }
  have h := coeff_inv_one_eq_det_lowerToeplitzHessenberg u (constantCoeff_pentagonalSeries R) n
  have hinv : (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) = Nat.Partition.partitionSeries R := rfl
  rw [hinv, Nat.Partition.coeff_partitionSeries] at h
  exact h

/-- **Euler pentagonal determinant identity (lines 133–143)**: expressing the $n$-th coefficient
$a_n$ of Euler's pentagonal series $\prod_{k \ge 1} (1 - X^k)$ as
$(-1)^n \det TH_n(1, p(1), \dots, p(n))$. -/
theorem coeff_pentagonalSeries_eq_det_lowerToeplitzHessenberg (R : Type*) [CommRing R] (n : ℕ) :
    (PowerSeries.pentagonalSeries R).coeff n =
      (-1 : R) ^ n *
        (Matrix.lowerToeplitzHessenberg n fun m ↦ (Fintype.card m.Partition : R)).det := by
  let u : (R⟦X⟧)ˣ :=
    { val := Nat.Partition.partitionSeries R
      inv := PowerSeries.pentagonalSeries R
      val_inv := Nat.Partition.partitionSeries_mul_pentagonalSeries R
      inv_val := Nat.Partition.pentagonalSeries_mul_partitionSeries R }
  have h := coeff_inv_one_eq_det_lowerToeplitzHessenberg u
    (Nat.Partition.constantCoeff_partitionSeries R) n
  have hinv : (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) = PowerSeries.pentagonalSeries R := rfl
  rw [hinv] at h
  simpa only [u, Nat.Partition.coeff_partitionSeries] using h

end PartitionPentagonalDeterminants

section PowerSeriesInversion

variable {R : Type*} [CommRing R]

/-- **Theorem 1.3 (`Thm f1`, multinomial form)**:
$[X^n](u^{-1}) = \sum_{M \in \mathcal{M}_n} \binom{\sum_i M_i}{M} (-1)^{\sum_i M_i}
a_0^{-1 - \sum_i M_i} \prod_i a_{i+1}^{M_i}$. -/
theorem coeff_inv_eq_sum_partitionMultiplicities (u : (R⟦X⟧)ˣ) (a₀ : Rˣ)
    (ha₀ : PowerSeries.constantCoeff (u : R⟦X⟧) = (a₀ : R)) (n : ℕ) :
    PowerSeries.coeff n (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (Nat.multinomial Finset.univ M : R) * (-1 : R) ^ (∑ i : Fin n, M i) *
          ((a₀ ^ (-1 - ((∑ i : Fin n, M i : ℕ) : ℤ)) : Rˣ) : R) *
          ∏ i : Fin n, (PowerSeries.coeff (i.val + 1) (u : R⟦X⟧)) ^ M i := by
  rw [← zpow_neg_one, coeff_zpow_eq_sum_partitionMultiplicities u a₀ ha₀ (-1) n]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [ring_choose_neg_one_val, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- The polynomial $1 - \sum_{m=1}^k a_m X^m$ has constant coefficient $1$. -/
theorem constantCoeff_one_sub_finite_sum (k : ℕ) (a : ℕ → R) :
    PowerSeries.constantCoeff
      (1 - ∑ m ∈ Finset.Icc 1 k, PowerSeries.C (a m) * PowerSeries.X ^ m) = 1 := by
  simp only [map_sub, map_one, map_sum, map_mul, PowerSeries.constantCoeff_C]
  have h0 : ∑ m ∈ Finset.Icc 1 k, a m * PowerSeries.constantCoeff (PowerSeries.X ^ m) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [h0, sub_zero]

/-- **Theorem 1.4 (`thm f2`)**: for any finite sequence $a_1, \dots, a_k \in R$ (indexed by
`a : ℕ → R`), the inverse of $1 - \sum_{m=1}^k a_m X^m$ in $R\llbracket X \rrbracket$ has $n$-th
coefficient $\sum_{M \in \mathcal{M}_n} \binom{\sum_i M_i}{M}
\prod_{i : \mathrm{Fin}\, n} (\text{if } i + 1 \le k \text{ then } a_{i+1} \text{ else } 0)^{M_i}$.
-/
theorem coeff_inv_one_sub_finite_sum (k n : ℕ) (a : ℕ → R) :
    let P : R⟦X⟧ := 1 - ∑ m ∈ Finset.Icc 1 k, PowerSeries.C (a m) * PowerSeries.X ^ m
    let u : (R⟦X⟧)ˣ :=
      { val := P
        inv := PowerSeries.invOfUnit P 1
        val_inv := PowerSeries.mul_invOfUnit P 1 (constantCoeff_one_sub_finite_sum k a)
        inv_val := PowerSeries.invOfUnit_mul P 1 (constantCoeff_one_sub_finite_sum k a) }
    PowerSeries.coeff n (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (Nat.multinomial Finset.univ M : R) *
          ∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i := by
  intro P u
  have hu0 : PowerSeries.constantCoeff (u : R⟦X⟧) = ((1 : Rˣ) : R) := by
    change PowerSeries.constantCoeff P = 1
    exact constantCoeff_one_sub_finite_sum k a
  rw [coeff_inv_eq_sum_partitionMultiplicities u 1 hu0 n]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hcoeff : ∀ i : Fin n,
      PowerSeries.coeff (i.val + 1) (u : R⟦X⟧) =
        -(if i.val + 1 ≤ k then a (i.val + 1) else 0) := by
    intro i
    change PowerSeries.coeff (i.val + 1) P = _
    simp only [P, map_sub, PowerSeries.coeff_one, show i.val + 1 ≠ 0 by omega, ↓reduceIte,
      zero_sub, map_sum, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with hik
    · rw [Finset.sum_eq_single (i.val + 1)]
      · simp
      · intro m _ hm
        simp [Ne.symm hm]
      · intro hmem
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, hik⟩) hmem
    · rw [Finset.sum_eq_zero]
      intro m hm
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      simp [show i.val + 1 ≠ m by omega]
  have hprod :
      (∏ i : Fin n, (PowerSeries.coeff (i.val + 1) (u : R⟦X⟧)) ^ M i) =
        (-1 : R) ^ (∑ i : Fin n, M i) *
          ∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i := by
    calc
      (∏ i : Fin n, (PowerSeries.coeff (i.val + 1) (u : R⟦X⟧)) ^ M i)
        = ∏ i : Fin n,
            ((-1 : R) ^ M i * (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hcoeff i, neg_eq_neg_one_mul, mul_pow]
      _ = (-1 : R) ^ (∑ i : Fin n, M i) *
            ∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, one_zpow, Units.val_one, mul_one]
  calc
    (Nat.multinomial Finset.univ M : R) * (-1 : R) ^ (∑ i : Fin n, M i) *
        ((-1 : R) ^ (∑ i : Fin n, M i) *
          ∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i)
      = (Nat.multinomial Finset.univ M : R) *
          ((-1 : R) ^ (∑ i : Fin n, M i) * (-1 : R) ^ (∑ i : Fin n, M i)) *
          ∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i := by ring
    _ = (Nat.multinomial Finset.univ M : R) *
          ∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma multinomial_eq_factorial_div {F : Type*} [Field F] [Algebra ℚ F]
    {n : ℕ} (M : Fin n → ℕ) :
    (Nat.multinomial Finset.univ M : F) =
      (((∑ i : Fin n, M i).factorial : F) / (∏ i : Fin n, ((M i).factorial : F))) := by
  have hchar : CharZero F := charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ F))
  have hdenom : (∏ i : Fin n, ((M i).factorial : F)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M i))
  have hspec :
      (∏ i : Fin n, ((M i).factorial : F)) * (Nat.multinomial Finset.univ M : F) =
        ((∑ i : Fin n, M i).factorial : F) := by
    have hnat := Nat.multinomial_spec Finset.univ M
    exact_mod_cast hnat
  exact eq_div_of_mul_eq hdenom (by rw [mul_comm, hspec])

/-- **Theorem 1.4 (`thm f2`, explicit factorial-fraction form, line 273)**: over any field $F$
of characteristic zero (`[Algebra ℚ F]`), the $n$-th coefficient of
$(1 - \sum_{m=1}^k a_m X^m)^{-1}$ is
$\sum_{M \in \mathcal{M}_n} \frac{(\sum_i M_i)!}{\prod_i M_i!}
\prod_{i : \mathrm{Fin}\, n} (\text{if } i + 1 \le k \text{ then } a_{i+1} \text{ else } 0)^{M_i}$.
-/
theorem coeff_inv_one_sub_finite_sum_factorial {F : Type*} [Field F] [Algebra ℚ F]
    (k n : ℕ) (a : ℕ → F) :
    let P : F⟦X⟧ := 1 - ∑ m ∈ Finset.Icc 1 k, PowerSeries.C (a m) * PowerSeries.X ^ m
    let u : (F⟦X⟧)ˣ :=
      { val := P
        inv := PowerSeries.invOfUnit P 1
        val_inv := PowerSeries.mul_invOfUnit P 1 (constantCoeff_one_sub_finite_sum k a)
        inv_val := PowerSeries.invOfUnit_mul P 1 (constantCoeff_one_sub_finite_sum k a) }
    PowerSeries.coeff n (((u⁻¹ : (F⟦X⟧)ˣ) : F⟦X⟧)) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (((∑ i : Fin n, M i).factorial : F) / (∏ i : Fin n, ((M i).factorial : F))) *
          ∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i := by
  intro P u
  rw [coeff_inv_one_sub_finite_sum k n a]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [multinomial_eq_factorial_div M]

/-- **Corollary 1.5 (lines 277–283)**: for every positive integer $k \ge 1$ and every
nonnegative integer $n \in \mathbb{N}$,
$\binom{n + k - 1}{n} = \sum_{M \in \mathcal{M}_n} (-1)^{n - \sum_i M_i}
\binom{\sum_i M_i}{M} \prod_{i : \mathrm{Fin}\, n} \binom{k}{i + 1}^{M_i}$. -/
theorem choose_add_sub_one_eq_sum_partitionMultiplicities {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((n + k - 1).choose n : ℤ) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (-1 : ℤ) ^ (n - ∑ i : Fin n, M i) * (Nat.multinomial Finset.univ M : ℤ) *
          ∏ i : Fin n, (k.choose (i.val + 1) : ℤ) ^ M i := by
  let a : ℕ → ℤ := fun m ↦ (-1 : ℤ) ^ (m - 1) * (k.choose m : ℤ)
  have h1 := coeff_inv_one_sub_finite_sum k n a
  dsimp only at h1
  set P : ℤ⟦X⟧ := 1 - ∑ m ∈ Finset.Icc 1 k, PowerSeries.C (a m) * PowerSeries.X ^ m
  have hP_eq : P = (1 - PowerSeries.X) ^ k := by
    have h1mX : (1 - PowerSeries.X : ℤ⟦X⟧) = 1 + (-PowerSeries.X) := sub_eq_add_neg _ _
    rw [h1mX, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_pow, mul_one,
      Nat.choose_self, Nat.cast_one, mul_one, add_comm]
    dsimp [P]
    rw [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun m _ ↦ k - m) ?_ ?_ ?_ ?_).symm
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ hm₁ m₂ hm₂ h
      have h₁ : m₁ < k := Finset.mem_range.mp hm₁
      have h₂ : m₂ < k := Finset.mem_range.mp hm₂
      omega
    · intro q hq
      rw [Finset.mem_Icc] at hq
      refine ⟨k - q, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have hnegX : (-PowerSeries.X : ℤ⟦X⟧) = PowerSeries.C (-1 : ℤ) * PowerSeries.X := by
        ext d
        simp [PowerSeries.coeff_X]
      have hsign : -((-1 : ℤ) ^ (k - m - 1)) = (-1 : ℤ) ^ (k - m) := by
        have hsub1 : (k - m - 1) + 1 = k - m := by omega
        conv_rhs => rw [← hsub1, pow_succ']
        ring
      dsimp only [a]
      rw [one_pow, one_mul, hnegX, mul_pow, ← map_pow, ← map_natCast PowerSeries.C,
        Nat.choose_symm (by omega : m ≤ k)]
      simp only [map_mul]
      rw [← hsign, map_neg]
      ring
  have hX_mul_zero : ∀ G : ℤ⟦X⟧, PowerSeries.coeff 0 (PowerSeries.X * G) = 0 := by
    intro G
    simp [PowerSeries.coeff_mul]
  have hX_mul_succ : ∀ (G : ℤ⟦X⟧) (d' : ℕ),
      PowerSeries.coeff (d' + 1) (PowerSeries.X * G) = PowerSeries.coeff d' G := by
    intro G d'
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp [PowerSeries.coeff_X]
  let negBinom : ℕ → ℤ⟦X⟧ := fun r ↦ PowerSeries.mk fun m ↦ ((m + r - 1).choose m : ℤ)
  have hnegBinom_step : ∀ r : ℕ, 1 ≤ r →
      (1 - PowerSeries.X) * negBinom (r + 1) = negBinom r := by
    intro r hr
    ext d
    rw [sub_mul, one_mul, map_sub]
    cases d with
    | zero =>
      rw [hX_mul_zero]
      simp [negBinom]
    | succ d' =>
      rw [hX_mul_succ]
      simp only [negBinom, PowerSeries.coeff_mk]
      have h1 : d' + 1 + (r + 1) - 1 = (d' + r) + 1 := by omega
      have h2 : d' + (r + 1) - 1 = d' + r := by omega
      have h3 : d' + 1 + r - 1 = d' + r := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (d' + r) d', Nat.cast_add]
      ring
  have hnegBinom_inv : ∀ r : ℕ, 1 ≤ r → (1 - PowerSeries.X) ^ r * negBinom r = 1 := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      rw [pow_one]
      ext d
      rw [sub_mul, one_mul, map_sub]
      cases d with
      | zero =>
        rw [hX_mul_zero]
        simp [negBinom]
      | succ d' =>
        rw [hX_mul_succ]
        simp [negBinom, PowerSeries.coeff_one]
    | succ r hr ih =>
      calc
        (1 - PowerSeries.X) ^ (r + 1) * negBinom (r + 1)
          = (1 - PowerSeries.X) ^ r * ((1 - PowerSeries.X) * negBinom (r + 1)) := by ring
        _ = (1 - PowerSeries.X) ^ r * negBinom r := by rw [hnegBinom_step r hr]
        _ = 1 := ih
  have hLHS :
      PowerSeries.coeff n
          ((({ val := P
               inv := PowerSeries.invOfUnit P 1
               val_inv := PowerSeries.mul_invOfUnit P 1
                 (constantCoeff_one_sub_finite_sum k a)
               inv_val := PowerSeries.invOfUnit_mul P 1
                 (constantCoeff_one_sub_finite_sum k a) } : (ℤ⟦X⟧)ˣ)⁻¹ :
            (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = ((n + k - 1).choose n : ℤ) := by
    set u : (ℤ⟦X⟧)ˣ :=
      { val := P
        inv := PowerSeries.invOfUnit P 1
        val_inv := PowerSeries.mul_invOfUnit P 1 (constantCoeff_one_sub_finite_sum k a)
        inv_val := PowerSeries.invOfUnit_mul P 1 (constantCoeff_one_sub_finite_sum k a) }
    have hinv_eq : ((u⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = negBinom k := by
      calc
        ((u⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
          = ((u⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * ((u : ℤ⟦X⟧) * negBinom k) := by
            have hu_val : (u : ℤ⟦X⟧) = (1 - PowerSeries.X) ^ k := hP_eq
            rw [hu_val, hnegBinom_inv k hk, mul_one]
        _ = negBinom k := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [hinv_eq]
    simp [negBinom]
  rw [← hLHS, h1]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hw : ∑ i : Fin n, (i.val + 1) * M i = n :=
    Matrix.mem_partitionMultiplicities_iff.mp hM
  have hle : ∑ i : Fin n, M i ≤ n := Matrix.sum_le_of_mem_partitionMultiplicities hM
  have hprod :
      (∏ i : Fin n, (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i) =
        (-1 : ℤ) ^ (n - ∑ i : Fin n, M i) *
          ∏ i : Fin n, (k.choose (i.val + 1) : ℤ) ^ M i := by
    have hitem : ∀ i : Fin n,
        (if i.val + 1 ≤ k then a (i.val + 1) else 0) ^ M i =
          (-1 : ℤ) ^ (i.val * M i) * (k.choose (i.val + 1) : ℤ) ^ M i := by
      intro i
      split_ifs with hik
      · simp only [a, Nat.add_sub_cancel, mul_pow, ← pow_mul]
      · have hch0 : k.choose (i.val + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.not_le.mp hik)
        rw [hch0]
        by_cases hMi : M i = 0 <;> simp [hMi]
    simp_rw [hitem, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum_id : ∑ i : Fin n, i.val * M i + ∑ i : Fin n, M i = n := by
      calc
        ∑ i : Fin n, i.val * M i + ∑ i : Fin n, M i
          = ∑ i : Fin n, (i.val + 1) * M i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = n := hw
    omega
  rw [hprod]
  ring

/-! ### 2. Double-sum and recursive expressions for nonnegative powers -/

/-- **Theorem 1.6 (`eq:double`, $n = 0$ case, line 307)**: for any formal power series
$S \in R\llbracket X \rrbracket$ with constant term $a_0 = S_0$ and any $k \in \mathbb{N}$,
$[X^0](S^k) = a_0^k \binom{k}{0}$. -/
theorem coeff_zero_pow_eq_constantCoeff_pow_mul_choose (S : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff 0 (S ^ k) =
      (PowerSeries.constantCoeff S) ^ k * (Nat.choose k 0 : R) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, Nat.choose_zero_right, Nat.cast_one,
    mul_one]

/-- **Theorem 1.6 (`eq:double`, $n \ge 1$ case, lines 296–313)**: for any formal power series
$S \in R\llbracket X \rrbracket$ with constant term $a_0 = S_0$ and any $k \in \mathbb{N}$ and
$n \ge 1$, $[X^n](S^k) = \sum_{p=1}^n a_0^{k-p} \binom{k}{p}
\sum_{M \in \mathcal{M}_{p, n}} \binom{p}{M} \prod_i a_{i+1}^{M_i}$. -/
theorem coeff_pow_eq_sum_partitionMultiplicitiesOfSum (S : R⟦X⟧) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (S ^ k) =
      ∑ p ∈ Finset.Icc 1 n,
        (PowerSeries.constantCoeff S) ^ (k - p) * (Nat.choose k p : R) *
          ∑ M ∈ Matrix.partitionMultiplicitiesOfSum p n,
            (Nat.multinomial Finset.univ M : R) *
              ∏ i : Fin n, (PowerSeries.coeff (i.val + 1) S) ^ M i := by
  rw [coeff_pow_eq_bracketNatEval_charPolyTH S k n, bracketNatEval_def]
  have hrange : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
  rw [hrange, Finset.sum_insert Finset.notMem_range_self]
  have hn_term :
      (charPolyTH n fun m ↦ PowerSeries.coeff m S).coeff n * (Nat.choose k (n - n) : R) *
        (PowerSeries.constantCoeff S) ^ (k - (n - n)) = 0 := by
    rw [Nat.sub_self, coeff_charPolyTH le_rfl, Nat.sub_self,
      Matrix.partitionMultiplicitiesOfSum_zero_left hn, Finset.sum_empty, zero_mul, zero_mul]
  rw [hn_term, zero_add]
  refine Finset.sum_bij (fun d _ ↦ n - d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdn : d < n := Finset.mem_range.mp hd
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro d₁ hd₁ d₂ hd₂ h
    have h₁ : d₁ < n := Finset.mem_range.mp hd₁
    have h₂ : d₂ < n := Finset.mem_range.mp hd₂
    omega
  · intro p hp
    rw [Finset.mem_Icc] at hp
    refine ⟨n - p, Finset.mem_range.mpr (by omega), by omega⟩
  · intro d hd
    have hdn : d < n := Finset.mem_range.mp hd
    rw [coeff_charPolyTH (by omega)]
    ring

/-- Auxiliary coefficients $\widehat{\mathbf{a}}_n^{(k)}$ of Theorem 1.7 (`eq:hhhh`, line 336):
$\widehat{\mathbf{a}}_0^{(k)} = a_0^{k-1} \binom{k}{1}$ and for $n \ge 1$,
$\widehat{\mathbf{a}}_n^{(k)} = \sum_{p=1}^n a_0^{k - p - 1} \binom{k}{p + 1}
\sum_{M \in \mathcal{M}_{p, n}} \binom{p}{M} \prod_i a_{i+1}^{M_i}$. -/
noncomputable def hatCoeff (S : R⟦X⟧) (k : ℕ) : ℕ → R
  | 0 => (PowerSeries.constantCoeff S) ^ (k - 1) * (Nat.choose k 1 : R)
  | n + 1 =>
    ∑ p ∈ Finset.Icc 1 (n + 1),
      (PowerSeries.constantCoeff S) ^ (k - p - 1) * (Nat.choose k (p + 1) : R) *
        ∑ M ∈ Matrix.partitionMultiplicitiesOfSum p (n + 1),
          (Nat.multinomial Finset.univ M : R) *
            ∏ i : Fin (n + 1), (PowerSeries.coeff (i.val + 1) S) ^ M i

/-- At $k = 0$, $\widehat{\mathbf{a}}_n^{(0)} = 0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem hatCoeff_zero (S : R⟦X⟧) (n : ℕ) : hatCoeff S 0 n = 0 := by
  cases n <;> simp [hatCoeff]

private lemma hatCoeff_eq_coeff_sum (S : R⟦X⟧) (k n : ℕ) :
    hatCoeff S k n =
      ∑ p ∈ Finset.range (n + 1),
        (PowerSeries.constantCoeff S) ^ (k - p - 1) * (Nat.choose k (p + 1) : R) *
          PowerSeries.coeff n ((S - PowerSeries.C (PowerSeries.constantCoeff S)) ^ p) := by
  cases n with
  | zero =>
    simp [hatCoeff]
  | succ m =>
    rw [hatCoeff, Finset.sum_range_succ']
    have h0 :
        (PowerSeries.constantCoeff S) ^ (k - 0 - 1) * (Nat.choose k (0 + 1) : R) *
          PowerSeries.coeff (m + 1)
            ((S - PowerSeries.C (PowerSeries.constantCoeff S)) ^ 0) = 0 := by
      simp
    rw [h0, add_zero]
    refine (Finset.sum_bij (fun p _ ↦ p + 1) ?_ ?_ ?_ ?_).symm
    · intro p hp
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro p₁ _ p₂ _ h
      exact Nat.succ.inj h
    · intro q hq
      rw [Finset.mem_Icc] at hq
      refine ⟨q - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro p _
      rw [coeff_sub_constantCoeff_pow_eq_sum]

/-- **Theorem 1.7 (`thm: gggg`, lines 322–342)**: for every $k, n \in \mathbb{N}$,
$[X^{n+1}](S^k) = \sum_{i=0}^n a_{i+1} \widehat{\mathbf{a}}_{n-i}^{(k)}$. -/
theorem coeff_pow_succ_eq_sum_hatCoeff (S : R⟦X⟧) (k n : ℕ) :
    PowerSeries.coeff (n + 1) (S ^ k) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff (i + 1) S * hatCoeff S k (n - i) := by
  let a₀ : R := PowerSeries.constantCoeff S
  let T : R⟦X⟧ := S - PowerSeries.C a₀
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T, a₀]
  have hS : S = T + PowerSeries.C a₀ := by simp [T]
  cases k with
  | zero =>
    simp [PowerSeries.coeff_one]
  | succ k' =>
    have hpow : S ^ (k' + 1) = (PowerSeries.C a₀) ^ (k' + 1) +
        T * ∑ p ∈ Finset.range (k' + 1),
          PowerSeries.C ((a₀ ^ (k' - p)) * (Nat.choose (k' + 1) (p + 1) : R)) * T ^ p := by
      conv_lhs => rw [hS]
      rw [add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpk : p < k' + 1 := Finset.mem_range.mp hp
      have hsub : k' + 1 - (p + 1) = k' - p := by omega
      rw [hsub, ← map_pow, ← map_natCast PowerSeries.C, map_mul, pow_succ']
      ring
    let H : R⟦X⟧ := ∑ p ∈ Finset.range (k' + 1),
      PowerSeries.C ((a₀ ^ (k' - p)) * (Nat.choose (k' + 1) (p + 1) : R)) * T ^ p
    have hH_coeff : ∀ m ≤ n, PowerSeries.coeff m H = hatCoeff S (k' + 1) m := by
      intro m _
      rw [hatCoeff_eq_coeff_sum]
      simp only [H, map_sum, PowerSeries.coeff_C_mul]
      let N : ℕ := max (k' + 1) (m + 1)
      have h1 :
          (∑ p ∈ Finset.range (k' + 1),
              a₀ ^ (k' - p) * (Nat.choose (k' + 1) (p + 1) : R) * PowerSeries.coeff m (T ^ p)) =
            ∑ p ∈ Finset.range N,
              a₀ ^ (k' - p) * (Nat.choose (k' + 1) (p + 1) : R) * PowerSeries.coeff m (T ^ p) := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left (k' + 1) (m + 1)))
          fun p _ hp_not ↦ ?_
        have hkp : k' + 1 ≤ p := Nat.not_lt.mp (by simpa [Finset.mem_range] using hp_not)
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
      have h2 :
          (∑ p ∈ Finset.range (m + 1),
              a₀ ^ (k' + 1 - p - 1) * (Nat.choose (k' + 1) (p + 1) : R) *
                PowerSeries.coeff m (T ^ p)) =
            ∑ p ∈ Finset.range N,
              a₀ ^ (k' - p) * (Nat.choose (k' + 1) (p + 1) : R) * PowerSeries.coeff m (T ^ p) := by
        calc
          (∑ p ∈ Finset.range (m + 1),
              a₀ ^ (k' + 1 - p - 1) * (Nat.choose (k' + 1) (p + 1) : R) *
                PowerSeries.coeff m (T ^ p))
            = ∑ p ∈ Finset.range (m + 1),
                a₀ ^ (k' - p) * (Nat.choose (k' + 1) (p + 1) : R) *
                  PowerSeries.coeff m (T ^ p) := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              have hexp : k' + 1 - p - 1 = k' - p := by omega
              rw [hexp]
          _ = ∑ p ∈ Finset.range N,
                a₀ ^ (k' - p) * (Nat.choose (k' + 1) (p + 1) : R) *
                  PowerSeries.coeff m (T ^ p) := by
              refine Finset.sum_subset (Finset.range_mono (le_max_right (k' + 1) (m + 1)))
                fun p _ hp_not ↦ ?_
              have hmp : m < p := Nat.not_lt.mp (by simpa [Finset.mem_range] using hp_not)
              rw [coeff_pow_eq_zero_of_lt hT0 hmp, mul_zero]
      rw [h1, h2]
    have hcoeff_prod :
        PowerSeries.coeff (n + 1) (S ^ (k' + 1)) = PowerSeries.coeff (n + 1) (T * H) := by
      rw [hpow, map_add, ← map_pow, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n),
        zero_add]
    rw [hcoeff_prod, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    have h0 : PowerSeries.coeff 0 T * PowerSeries.coeff (n + 1 - 0) H = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0, zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n + 1 := Finset.mem_range.mp hi
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub, hH_coeff (n - i) (by omega)]
    have hTi : PowerSeries.coeff (i + 1) T = PowerSeries.coeff (i + 1) S := by
      simp [T]
    rw [hTi]

private lemma hatCoeff_succ_exponent (S : R⟦X⟧) (k m : ℕ) :
    hatCoeff S (k + 1) m =
      PowerSeries.coeff m (S ^ k) + PowerSeries.constantCoeff S * hatCoeff S k m := by
  let a₀ : R := PowerSeries.constantCoeff S
  let T : R⟦X⟧ := S - PowerSeries.C a₀
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T, a₀]
  have hS : S = T + PowerSeries.C a₀ := by simp [T]
  have hpow_m :
      PowerSeries.coeff m (S ^ k) =
        ∑ p ∈ Finset.range (m + 1),
          a₀ ^ (k - p) * (Nat.choose k p : R) * PowerSeries.coeff m (T ^ p) := by
    conv_lhs => rw [hS]
    rw [add_pow, map_sum]
    let N : ℕ := max (k + 1) (m + 1)
    have h1 :
        (∑ p ∈ Finset.range (k + 1),
            PowerSeries.coeff m (T ^ p * PowerSeries.C a₀ ^ (k - p) * (Nat.choose k p : R⟦X⟧))) =
          ∑ p ∈ Finset.range N,
            a₀ ^ (k - p) * (Nat.choose k p : R) * PowerSeries.coeff m (T ^ p) := by
      calc
        (∑ p ∈ Finset.range (k + 1),
            PowerSeries.coeff m (T ^ p * PowerSeries.C a₀ ^ (k - p) * (Nat.choose k p : R⟦X⟧)))
          = ∑ p ∈ Finset.range (k + 1),
              a₀ ^ (k - p) * (Nat.choose k p : R) * PowerSeries.coeff m (T ^ p) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hmul :
                T ^ p * PowerSeries.C a₀ ^ (k - p) * (Nat.choose k p : R⟦X⟧) =
                  PowerSeries.C (a₀ ^ (k - p) * (Nat.choose k p : R)) * T ^ p := by
              simp only [← map_pow, ← map_natCast PowerSeries.C, map_mul]
              ring
            rw [hmul, PowerSeries.coeff_C_mul]
        _ = ∑ p ∈ Finset.range N,
              a₀ ^ (k - p) * (Nat.choose k p : R) * PowerSeries.coeff m (T ^ p) := by
            refine Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) (m + 1)))
              fun p _ hp_not ↦ ?_
            have hkp : k + 1 ≤ p := Nat.not_lt.mp (by simpa [Finset.mem_range] using hp_not)
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
    have h2 :
        (∑ p ∈ Finset.range (m + 1),
            a₀ ^ (k - p) * (Nat.choose k p : R) * PowerSeries.coeff m (T ^ p)) =
          ∑ p ∈ Finset.range N,
            a₀ ^ (k - p) * (Nat.choose k p : R) * PowerSeries.coeff m (T ^ p) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) (m + 1)))
        fun p _ hp_not ↦ ?_
      have hmp : m < p := Nat.not_lt.mp (by simpa [Finset.mem_range] using hp_not)
      rw [coeff_pow_eq_zero_of_lt hT0 hmp, mul_zero]
    rw [h1, h2]
  rw [hatCoeff_eq_coeff_sum, hatCoeff_eq_coeff_sum, hpow_m, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change a₀ ^ (k + 1 - p - 1) * (Nat.choose (k + 1) (p + 1) : R) * PowerSeries.coeff m (T ^ p) =
    a₀ ^ (k - p) * (Nat.choose k p : R) * PowerSeries.coeff m (T ^ p) +
      a₀ * (a₀ ^ (k - p - 1) * (Nat.choose k (p + 1) : R) * PowerSeries.coeff m (T ^ p))
  rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul]
  congr 1
  · have hexp : k + 1 - p - 1 = k - p := by omega
    rw [hexp]
  · by_cases hpk : p + 1 ≤ k
    · have hexp : k + 1 - p - 1 = 1 + (k - p - 1) := by omega
      rw [hexp, pow_add, pow_one]
      ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hpk)]
      simp

private lemma hatCoeff_eq_sum_of_pos (S : R⟦X⟧) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    hatCoeff S k m =
      ∑ l ∈ Finset.Icc 1 (k - 1),
        (PowerSeries.constantCoeff S) ^ (l - 1) * PowerSeries.coeff m (S ^ (k - l)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [hatCoeff_succ_exponent, ih, Nat.add_sub_cancel]
    cases k with
    | zero =>
      simp [PowerSeries.coeff_one, show m ≠ 0 by omega]
    | succ k' =>
      have hIcc : Finset.Icc 1 (k' + 1) = insert 1 (Finset.Icc 2 (k' + 1)) := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_Icc] at hl
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro l₁ _ l₂ _ h
        exact Nat.succ.inj h
      · intro l hl
        rw [Finset.mem_Icc] at hl
        refine ⟨l - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l hl
        rw [Finset.mem_Icc] at hl
        have h1 : l + 1 - 1 = 1 + (l - 1) := by omega
        have h2 : k' + 1 + 1 - (l + 1) = k' + 1 - l := by omega
        rw [h1, h2, pow_add, pow_one]
        ring

/-- **Theorem 1.8 (`thm:bern`, lines 347–358)**: recursive formula for the coefficients of
nonnegative powers $S^k$ ($k, n \in \mathbb{N}$):
$\mathbf{a}_{n+1}^{(k)} = a_{n+1} a_0^{k-1} \binom{k}{1} +
\sum_{i=1}^n a_i \sum_{l=1}^{k-1} a_0^{l-1} \mathbf{a}_{n+1-i}^{(k-l)}$. -/
theorem coeff_pow_succ_rec (S : R⟦X⟧) (k n : ℕ) :
    PowerSeries.coeff (n + 1) (S ^ k) =
      PowerSeries.coeff (n + 1) S * (PowerSeries.constantCoeff S) ^ (k - 1) *
          (Nat.choose k 1 : R) +
        ∑ i ∈ Finset.Icc 1 n,
          PowerSeries.coeff i S *
            ∑ l ∈ Finset.Icc 1 (k - 1),
              (PowerSeries.constantCoeff S) ^ (l - 1) *
                PowerSeries.coeff (n + 1 - i) (S ^ (k - l)) := by
  rw [coeff_pow_succ_eq_sum_hatCoeff]
  cases n with
  | zero =>
    simp [hatCoeff]
    ring
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, hatCoeff, add_comm]
    congr 1
    · ring
    · refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h
        exact Nat.succ.inj h
      · intro i hi
        rw [Finset.mem_Icc] at hi
        refine ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        have hsub : m + 1 + 1 - (j + 1) = m + 1 - j := by omega
        rw [hsub, hatCoeff_eq_sum_of_pos S k (by omega)]

end PowerSeriesInversion

end Papers.arxiv_2305_06072
