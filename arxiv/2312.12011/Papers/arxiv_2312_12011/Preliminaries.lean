module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, Abhishek Sarma, James A.
   Sellers, "Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd
   parts", arXiv:2312.12011, https://arxiv.org/abs/2312.12011. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12011/README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Overpartition.MultiOverpartition
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.NumberTheory.QSeries.ThetaDissections

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases

/-!
# Preliminaries for Overpartition $k$-Tuples with Odd Parts

Foundational enumerative definitions, generating-function factorizations, parity congruences,
and dyadic binomial divisibility for Manjil P. Saikia, Abhishek Sarma, and James A. Sellers,
*Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd parts*
(`arXiv:2312.12011v1`, `main.tex`, Section 1 and Section 2 dyadic
binomial lemma).

## Main declarations

- **Section 1 carriers, examples, and generating functions**:
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleCount`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_def`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_zero`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_one`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_fifteen_pos`.
  - `Papers.arxiv_2312_12011.exampleMultiOverpartitionThreeFifteen`,
    `Papers.arxiv_2312_12011.overpartitionMultiCount_three_fifteen_pos`,
    `Papers.arxiv_2312_12011.overpartitionCount_three_eq_eight`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_one_eq_oddOverpartitionCount`.
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_def`,
    `Papers.arxiv_2312_12011.coeff_oddOverpartitionTripleSeries`,
    `Papers.arxiv_2312_12011.constantCoeff_oddOverpartitionTripleSeries`,
    `Papers.arxiv_2312_12011.map_oddOverpartitionTripleSeries`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_eq_cube`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_mul_pentagonalSeries_pow`,
    `Papers.arxiv_2312_12011.overpartitionMultiSeries_eq_ringInverse`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiSeries_eq_ringInverse`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_eq_ringInverse`,
    `Papers.arxiv_2312_12011.hasProd_oddOverpartitionTripleSeries`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_eq_tprod`,
    `Papers.arxiv_2312_12011.hasProd_oddOverpartitionTripleSeries_inv`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_eq_tprod_inv`.
- **Section 1 prime-power and parity congruences, and Section 2 dyadic binomial lemma**:
  - `Papers.arxiv_2312_12011.nayaka_naika_pentagonal_pow_modEq`,
    `Papers.arxiv_2312_12011.zmod_nayaka_naika_pentagonal_pow`.
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_two`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_mod_two_of_pos`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_mul_add_one_mod_two`,
    `Papers.arxiv_2312_12011.overpartitionCount_mod_two_of_pos`.
  - `Papers.arxiv_2312_12011.choose_two_pow_mul_two_pow_modEq_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12011v1`):
- Section 1 (`lines 146–196`):
  - `lines 146–147` ($\overline{p}(3) = 8$):
    `Papers.arxiv_2312_12011.overpartitionCount_three_eq_eight`.
  - `line 151` (overpartition triple $(\bar{3} + 2, \bar{5}, 1+1+1+1+1)$ and odd overpartition
    triple of $15$): `Papers.arxiv_2312_12011.exampleMultiOverpartitionThreeFifteen`,
    `Papers.arxiv_2312_12011.overpartitionMultiCount_three_fifteen_pos`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_fifteen_pos`.
  - `\label{opt}` (`line 153`): `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_mul_pentagonalSeries_pow`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_eq_ringInverse`,
    `Papers.arxiv_2312_12011.hasProd_oddOverpartitionTripleSeries`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_eq_tprod`,
    `Papers.arxiv_2312_12011.hasProd_oddOverpartitionTripleSeries_inv`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_eq_tprod_inv`.
  - `lines 157–162` (Nayaka--Naika prime-power congruence):
    `Papers.arxiv_2312_12011.nayaka_naika_pentagonal_pow_modEq`,
    `Papers.arxiv_2312_12011.zmod_nayaka_naika_pentagonal_pow`.
  - `lines 167–184` (`\label{n2}` parity congruences):
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_two`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_mod_two_of_pos`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_mul_add_one_mod_two`,
    `Papers.arxiv_2312_12011.overpartitionCount_mod_two_of_pos`.
  - `lines 188–196` ($\overline{p}_k(n)$, $\overline{OPT}_k(n)$, and $\overline{p}_o(n)$):
    `Papers.arxiv_2312_12011.overpartitionMultiSeries_eq_ringInverse`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiSeries_eq_ringInverse`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_one_eq_oddOverpartitionCount`.
- Section 2 (`\label{sec:thm}`, `lines 264–269`):
  - `\label{lem1}`: `Papers.arxiv_2312_12011.choose_two_pow_mul_two_pow_modEq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12011

open Nat.Partition
open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

private lemma pow_mul_ringInverse_pow {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (m : ℕ) : u ^ m * Ring.inverse u ^ m = 1 := by
  rw [← mul_pow, Ring.mul_inverse_cancel u hu, one_pow]

/-! ### Section 1: Overpartition Triples, Examples, and Generating Functions -/

/-- The counting function $\overline{OPT}(n) = \overline{OPT}_3(n)$ of overpartition triples of
`n` into odd parts. -/
def oddOverpartitionTripleCount (n : ℕ) : ℕ := oddOverpartitionMultiCount 3 n

/-- Definitional unfolding of `Papers.arxiv_2312_12011.oddOverpartitionTripleCount`. -/
theorem oddOverpartitionTripleCount_def (n : ℕ) :
    oddOverpartitionTripleCount n = oddOverpartitionMultiCount 3 n := rfl

@[simp, grind =]
theorem oddOverpartitionTripleCount_zero : oddOverpartitionTripleCount 0 = 1 :=
  oddOverpartitionMultiCount_zero_three

@[simp, grind =]
theorem oddOverpartitionTripleCount_one : oddOverpartitionTripleCount 1 = 6 :=
  oddOverpartitionMultiCount_one_three

/-- Non-vacuity witness $\overline{OPT}(15) > 0$, certified by
`Nat.Partition.exampleOddMultiOverpartitionThreeFifteen`. -/
theorem oddOverpartitionTripleCount_fifteen_pos : 0 < oddOverpartitionTripleCount 15 := by
  rw [oddOverpartitionTripleCount_def]
  exact oddOverpartitionMultiCount_three_fifteen_pos

/-- Concrete overpartition triple $(\bar{3} + 2, \bar{5}, 1 + 1 + 1 + 1 + 1)$ of $15$. -/
def exampleMultiOverpartitionThreeFifteen : MultiOverpartition 3 15 where
  sizes := fun _ ↦ 5
  parts i := match i with
    | ⟨0, _⟩ => (Nat.Partition.ofSums 5 (↑[3, 2] : Multiset ℕ) (by decide), {3})
    | ⟨1, _⟩ => (Nat.Partition.ofSums 5 (↑[5] : Multiset ℕ) (by decide), {5})
    | ⟨2, _⟩ => (Nat.Partition.ofSums 5 (↑[1, 1, 1, 1, 1] : Multiset ℕ) (by decide), ∅)
  parts_mem i := by
    fin_cases i <;> simp only [isOverpartition_iff, Nat.Partition.ofSums_parts] <;> decide
  sum_sizes := by decide

/-- Positivity witness $\overline{p}_3(15) > 0$ certified by
`Papers.arxiv_2312_12011.exampleMultiOverpartitionThreeFifteen`. -/
theorem overpartitionMultiCount_three_fifteen_pos : 0 < overpartitionMultiCount 3 15 :=
  Fintype.card_pos_iff.mpr ⟨exampleMultiOverpartitionThreeFifteen⟩

/-- Exact evaluation $\overline{p}(3) = 8$. -/
theorem overpartitionCount_three_eq_eight : overpartitionCount 3 = 8 :=
  overpartitionCount_three

/-- Identification $\overline{OPT}_1(n) = \overline{p}_o(n)$ for $1$-component odd
overpartitions. -/
theorem oddOverpartitionMultiCount_one_eq_oddOverpartitionCount (n : ℕ) :
    oddOverpartitionMultiCount 1 n = oddOverpartitionCount n :=
  oddOverpartitionMultiCount_one_left n

section TripleGeneratingSeries

/-- Ordinary generating series $\sum_{n \ge 0} \overline{OPT}(n) X^n \in R[\![X]\!]$ of
overpartition triples into odd parts. -/
noncomputable def oddOverpartitionTripleSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  oddOverpartitionMultiSeries R 3

/-- Definitional unfolding of `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries`. -/
theorem oddOverpartitionTripleSeries_def (R : Type*) [Semiring R] :
    oddOverpartitionTripleSeries R = oddOverpartitionMultiSeries R 3 := rfl

@[simp, grind =]
theorem coeff_oddOverpartitionTripleSeries (R : Type*) [Semiring R] (n : ℕ) :
    (oddOverpartitionTripleSeries R).coeff n = (oddOverpartitionTripleCount n : R) := by
  rw [oddOverpartitionTripleSeries_def, coeff_oddOverpartitionMultiSeries,
    oddOverpartitionTripleCount_def]

@[simp]
theorem constantCoeff_oddOverpartitionTripleSeries (R : Type*) [Semiring R] :
    (oddOverpartitionTripleSeries R).constantCoeff = 1 := by
  rw [oddOverpartitionTripleSeries_def, constantCoeff_oddOverpartitionMultiSeries]

@[simp]
theorem map_oddOverpartitionTripleSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (oddOverpartitionTripleSeries R) = oddOverpartitionTripleSeries S := by
  rw [oddOverpartitionTripleSeries_def, oddOverpartitionTripleSeries_def,
    map_oddOverpartitionMultiSeries]

/-- Power factorization `oddOverpartitionTripleSeries R = oddOverpartitionSeries R ^ 3` over any
semiring `R`. -/
theorem oddOverpartitionTripleSeries_eq_cube (R : Type*) [Semiring R] :
    oddOverpartitionTripleSeries R = oddOverpartitionSeries R ^ 3 := by
  rw [oddOverpartitionTripleSeries_def, oddOverpartitionMultiSeries_eq_pow]

/-- Denominator-free Euler-product identity
$\bigl(\sum_{n \ge 0} \overline{OPT}(n) X^n\bigr) f_1^6 f_4^3 = f_2^9$ over any commutative
ring `R`. -/
theorem oddOverpartitionTripleSeries_mul_pentagonalSeries_pow (R : Type*) [CommRing R] :
    oddOverpartitionTripleSeries R * pentagonalSeries R ^ 6 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9 := by
  simpa only [Nat.reduceMul, ← oddOverpartitionTripleSeries_def] using
    oddOverpartitionMultiSeries_mul_pentagonalSeries_pow R 3

/-- Generating-function quotient identity $\sum_{n \ge 0} \overline{p}_k(n) X^n = f_2^k f_1^{-2k}$
expressed via `Ring.inverse` over any commutative ring `R`. -/
theorem overpartitionMultiSeries_eq_ringInverse (R : Type*) [CommRing R] (k : ℕ) :
    overpartitionMultiSeries R k =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ k *
        Ring.inverse (pentagonalSeries R) ^ (2 * k) := by
  have u1 := pow_mul_ringInverse_pow (PowerSeries.isUnit_pentagonalSeries R) (2 * k)
  have h := overpartitionMultiSeries_mul_pentagonalSeries_pow R k
  calc overpartitionMultiSeries R k
      = overpartitionMultiSeries R k *
          (pentagonalSeries R ^ (2 * k) * Ring.inverse (pentagonalSeries R) ^ (2 * k)) := by
          rw [u1, mul_one]
    _ = (overpartitionMultiSeries R k * pentagonalSeries R ^ (2 * k)) *
          Ring.inverse (pentagonalSeries R) ^ (2 * k) := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ k *
          Ring.inverse (pentagonalSeries R) ^ (2 * k) := by rw [h]

/-- Generating-function quotient identity
$\sum_{n \ge 0} \overline{OPT}_k(n) X^n = f_2^{3k} f_1^{-2k} f_4^{-k}$ expressed via
`Ring.inverse` over any commutative ring `R`. -/
theorem oddOverpartitionMultiSeries_eq_ringInverse (R : Type*) [CommRing R] (k : ℕ) :
    oddOverpartitionMultiSeries R k =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) *
        Ring.inverse (pentagonalSeries R) ^ (2 * k) *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ k := by
  have u1 := pow_mul_ringInverse_pow (PowerSeries.isUnit_pentagonalSeries R) (2 * k)
  have u4 := pow_mul_ringInverse_pow
    (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 4)) k
  have h := oddOverpartitionMultiSeries_mul_pentagonalSeries_pow R k
  calc oddOverpartitionMultiSeries R k
      = oddOverpartitionMultiSeries R k *
          (pentagonalSeries R ^ (2 * k) * Ring.inverse (pentagonalSeries R) ^ (2 * k)) *
          (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k *
            Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ k) := by
          rw [u1, u4, mul_one, mul_one]
    _ = (oddOverpartitionMultiSeries R k * pentagonalSeries R ^ (2 * k) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k) *
          Ring.inverse (pentagonalSeries R) ^ (2 * k) *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ k := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) *
          Ring.inverse (pentagonalSeries R) ^ (2 * k) *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ k := by rw [h]

/-- Generating-function quotient identity
$\sum_{n \ge 0} \overline{OPT}(n) X^n = f_2^9 f_1^{-6} f_4^{-3}$ expressed via `Ring.inverse`
over any commutative ring `R`. -/
theorem oddOverpartitionTripleSeries_eq_ringInverse (R : Type*) [CommRing R] :
    oddOverpartitionTripleSeries R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9 *
        Ring.inverse (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 3 := by
  simpa only [Nat.reduceMul, ← oddOverpartitionTripleSeries_def] using
    oddOverpartitionMultiSeries_eq_ringInverse R 3

/-- Infinite product representation
$\prod_{n \ge 0} \bigl((1 + X^{2n+1})(1 - X^{2n+1})^{-1}\bigr)^3 =
\sum_{n \ge 0} \overline{OPT}(n) X^n$ in `PowerSeries.WithPiTopology`. -/
theorem hasProd_oddOverpartitionTripleSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun n : ℕ ↦ ((1 + X ^ (2 * n + 1)) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧)) ^ 3)
      (oddOverpartitionTripleSeries R) := by
  rw [oddOverpartitionTripleSeries_def]
  exact hasProd_oddOverpartitionMultiSeries R 3

/-- Quotient `tprod` representation of `oddOverpartitionTripleSeries R` over a Hausdorff
topological commutative ring `R`. -/
theorem oddOverpartitionTripleSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    oddOverpartitionTripleSeries R =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) ^ 3 *
        Ring.inverse (∏' n : ℕ, (1 - X ^ (2 * n + 1))) ^ 3 := by
  rw [oddOverpartitionTripleSeries_def]
  exact oddOverpartitionMultiSeries_eq_tprod R 3

/-- Infinite product representation of `oddOverpartitionTripleSeries K` over a topological field
`K` using genuine power-series inversion `⁻¹`. -/
theorem hasProd_oddOverpartitionTripleSeries_inv (K : Type*) [Field K] [TopologicalSpace K] :
    HasProd (fun n : ℕ ↦ ((1 + X ^ (2 * n + 1)) * (1 - X ^ (2 * n + 1) : K⟦X⟧)⁻¹) ^ 3)
      (oddOverpartitionTripleSeries K) := by
  rw [oddOverpartitionTripleSeries_def]
  exact hasProd_oddOverpartitionMultiSeries_inv K 3

/-- Quotient `tprod` representation of `oddOverpartitionTripleSeries K` over a Hausdorff
topological field `K`. -/
theorem oddOverpartitionTripleSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] :
    oddOverpartitionTripleSeries K =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) ^ 3 * (∏' n : ℕ, (1 - X ^ (2 * n + 1)))⁻¹ ^ 3 := by
  rw [oddOverpartitionTripleSeries_def]
  exact oddOverpartitionMultiSeries_eq_tprod_inv K 3

end TripleGeneratingSeries

/-! ### Section 1 & Section 2: Prime-Power Congruences, Parity, and Dyadic Binomial Lemma -/

/-- Nayaka--Naika prime-power Euler congruence in `ℤ⟦X⟧`: for every prime `p`, positive integers
`k` and `l`, and `n : ℕ`, the degree-`n` coefficients of $f_k^{p^l}$ and $f_{p k}^{p^{l-1}}$ are
congruent modulo $p^l$. -/
theorem nayaka_naika_pentagonal_pow_modEq {p k l : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (n : ℕ) :
    (expand k (Nat.pos_iff_ne_zero.mp hk) (pentagonalSeries ℤ) ^ (p ^ l)).coeff n ≡
      (expand (p * k) (mul_ne_zero hp.ne_zero (Nat.pos_iff_ne_zero.mp hk))
        (pentagonalSeries ℤ) ^ (p ^ (l - 1))).coeff n [ZMOD (p ^ l : ℤ)] :=
  PowerSeries.pentagonalSeries_expand_pow_prime_pow_modEq hp (Nat.pos_iff_ne_zero.mp hk) hl n

/-- Nayaka--Naika prime-power Euler identity $f_k^{p^l} = f_{p k}^{p^{l-1}}$ in
`(ZMod (p ^ l))⟦X⟧` for prime `p` and positive integers `k` and `l`. -/
theorem zmod_nayaka_naika_pentagonal_pow {p k l : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    expand k (Nat.pos_iff_ne_zero.mp hk) (pentagonalSeries (ZMod (p ^ l))) ^ (p ^ l) =
      expand (p * k) (mul_ne_zero hp.ne_zero (Nat.pos_iff_ne_zero.mp hk))
        (pentagonalSeries (ZMod (p ^ l))) ^ (p ^ (l - 1)) :=
  PowerSeries.zmod_pentagonalSeries_expand_pow_prime_pow hp (Nat.pos_iff_ne_zero.mp hk) hl

/-- Modulo-$2$ generating-function identity $\sum_{n \ge 0} \overline{OPT}(n) X^n = 1$ in
`(ZMod 2)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_two : oddOverpartitionTripleSeries (ZMod 2) = 1 := by
  have h1 : oddOverpartitionSeries (ZMod 2) = 1 := by
    have hmul := oddOverpartitionSeries_mul_pentagonalSeries (ZMod 2)
    rw [show (-1 : ZMod 2) = 1 by decide, PowerSeries.rescale_one, RingHom.id_apply] at hmul
    exact (PowerSeries.isUnit_pentagonalSeries (ZMod 2)).mul_right_cancel (by rw [hmul, one_mul])
  rw [oddOverpartitionTripleSeries_eq_cube, h1, one_pow]

/-- For every integer $n \ge 1$, $\overline{OPT}(n) \equiv 0 \pmod{2}$. -/
theorem oddOverpartitionTripleCount_mod_two_of_pos {n : ℕ} (hn : 1 ≤ n) :
    oddOverpartitionTripleCount n ≡ 0 [MOD 2] := by
  have hn0 : n ≠ 0 := by omega
  have hc := congrArg (PowerSeries.coeff n) oddOverpartitionTripleSeries_zmod_two
  rw [coeff_oddOverpartitionTripleSeries, PowerSeries.coeff_one, ite_eq_right hn0] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc)

/-- For every natural number `n`, $\overline{OPT}(2n + 1) \equiv 0 \pmod{2}$. -/
theorem oddOverpartitionTripleCount_two_mul_add_one_mod_two (n : ℕ) :
    oddOverpartitionTripleCount (2 * n + 1) ≡ 0 [MOD 2] :=
  oddOverpartitionTripleCount_mod_two_of_pos (by omega)

/-- For every positive integer `n`, $\overline{p}(n) \equiv 0 \pmod{2}$. -/
theorem overpartitionCount_mod_two_of_pos {n : ℕ} (hn : 0 < n) :
    overpartitionCount n ≡ 0 [MOD 2] :=
  Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp (even_overpartitionCount_of_pos hn))

/-- Keister--Sellers--Vary dyadic binomial divisibility: for every $m \ge 0$ and
$1 \le n \le 2^m$, $\binom{2^m}{n} 2^n \equiv 0 \pmod{2^{m + 1}}$. -/
theorem choose_two_pow_mul_two_pow_modEq_zero {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ 2 ^ m) :
    (2 ^ m).choose n * 2 ^ n ≡ 0 [MOD 2 ^ (m + 1)] := by
  obtain ⟨v, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hn1)
  have hu_pos : 0 < u := hu.pos
  have hv_le_n : 2 ^ v ≤ n := by
    rw [hnu]
    exact Nat.le_mul_of_pos_right (2 ^ v) hu_pos
  have hvm : v ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hv_le_n.trans hnm)
  have hm_pos : 1 ≤ 2 ^ m := hn1.trans hnm
  have hbin : n * (2 ^ m).choose n = 2 ^ m * (2 ^ m - 1).choose (n - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (2 ^ m - 1) (n - 1)
    rw [Nat.sub_add_cancel hm_pos, Nat.sub_add_cancel hn1] at h1
    linarith
  have hcancel : u * (2 ^ m).choose n = 2 ^ (m - v) * (2 ^ m - 1).choose (n - 1) := by
    have hpow : 2 ^ m = 2 ^ v * 2 ^ (m - v) := by
      rw [← pow_add, Nat.add_sub_of_le hvm]
    refine Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero v (by decide : (2 : ℕ) ≠ 0))) ?_
    calc 2 ^ v * (u * (2 ^ m).choose n)
        = (2 ^ v * u) * (2 ^ m).choose n := by ring
      _ = 2 ^ m * (2 ^ m - 1).choose (n - 1) := by rw [← hnu, hbin]
      _ = 2 ^ v * (2 ^ (m - v) * (2 ^ m - 1).choose (n - 1)) := by rw [hpow]; ring
  have hdvd_choose : 2 ^ (m - v) ∣ (2 ^ m).choose n := by
    have hcop : Nat.Coprime (2 ^ (m - v)) u := (Nat.coprime_two_left.mpr hu).pow_left (m - v)
    exact hcop.dvd_of_dvd_mul_left ⟨(2 ^ m - 1).choose (n - 1), hcancel⟩
  have hdvd_prod : 2 ^ (m - v + n) ∣ (2 ^ m).choose n * 2 ^ n := by
    rw [pow_add]
    exact mul_dvd_mul_right hdvd_choose (2 ^ n)
  have hexp : m + 1 ≤ m - v + n := by
    have hlt : v < 2 ^ v := Nat.lt_two_pow_self
    omega
  exact Nat.modEq_zero_iff_dvd.mpr ((Nat.pow_dvd_pow 2 hexp).trans hdvd_prod)

end Papers.arxiv_2312_12011
