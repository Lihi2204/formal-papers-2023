module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "New Infinite Families of
   Congruences Modulo Powers of 2 for 2--Regular Partitions with Designated Summands",
   arXiv:2306.15130v1 (2023-06-26), https://arxiv.org/abs/2306.15130 (published in INTEGERS 24
   (2024), Article A16). Original paper copyright (c) 2023 James A. Sellers, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2306_15130.DesignatedPartitionCompat
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.TwoDissection

/-!
# Definitions and Preliminary $q$-Series Identities (`arXiv:2306.15130v1`)

Transparent aliases and 1-to-1 recalls in `namespace Papers.arxiv_2306_15130` for Section 1
definitions/examples and Section 2 generating functions, $2$-dissections, and prime-power
congruences of `arXiv:2306.15130v1` on canonical `PaperLib` carriers (standard Lean axioms).

## Main declarations

* Carriers & series: `DesignatedPartition`, `designatedCount`, `designatedRestricted`,
  `designatedRestrictedCount`, `kRegularDesignated`, `kRegularDesignatedCount`, `oddDesignated`,
  `oddDesignatedCount`, `designatedSeries`, `kRegularDesignatedSeries`, `oddDesignatedSeries`.
* Examples & generating functions: `oddDesignatedCount_eq_kRegularDesignatedCount_two`,
  `designatedCount_four`, `oddDesignatedCount_one`, `oddDesignatedCount_four`,
  `kRegularDesignatedCount_two_four`, `designatedCount_four_ne_oddDesignatedCount_four`,
  `exists_designatedPartition_ne_of_same_partition`, `exists_mem_kRegularDesignated_and_not_four`,
  `coeff_kRegularDesignatedSeries`, `kRegularDesignatedSeries_two_mul_pentagonal`,
  `kRegularDesignatedSeries_two_eq_mul_ringInverse`, `oddDesignatedSeries_eq_mul_ringInverse`.
* $2$-dissections & congruences: `inv_pentagonalSeries_pow_four_two_dissection`,
  `pentagonalSeries_sq_two_dissection`, `inv_pentagonalSeries_mul_expand_three_two_dissection`,
  `pentagonalSeries_mul_expand_three_two_dissection`, `expand_pentagonalSeries_pow_prime_pow_zmod`,
  `ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod`,
  `coeff_expand_pentagonalSeries_pow_prime_pow_modEq`,
  `coeff_ringInverse_expand_pentagonalSeries_pow_prime_pow_modEq`.

## Source correspondence

`main.tex` (`arXiv:2306.15130v1`): Section 1 L60–75 (designated
partitions, `PD`, `PDO`, `PD_k`, weight-4 examples); Eq. (1) `\label{genfn_main}` (generating
series for `PD_2`/`PDO`); Lemma 2.1 `\label{L4}` (`1 / f_1^4`); Lemma 2.2 `\label{L12}` (`f_1^2`);
Lemma 2.3 `\label{L3}` (`1 / (f_1 f_3)` and `f_1 f_3`); Lemma 2.4 `\label{general_congs_result}`
(prime-power Frobenius congruences).
-/

public section

namespace Papers.arxiv_2306_15130

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

/-! ### Combinatorial Definitions and Generating Series -/

/-- Partitions of `n` with designated summands (`Nat.Partition.DesignatedPartition`). -/
abbrev DesignatedPartition := Nat.Partition.DesignatedPartition
/-- Count `PD(n)` of designated partitions (`Nat.Partition.designatedCount`). -/
noncomputable abbrev designatedCount := Nat.Partition.designatedCount
/-- Restricted designated partitions (`Nat.Partition.designatedRestricted`). -/
noncomputable abbrev designatedRestricted := Nat.Partition.designatedRestricted
/-- Count of restricted designated partitions (`Nat.Partition.designatedRestrictedCount`). -/
noncomputable abbrev designatedRestrictedCount := Nat.Partition.designatedRestrictedCount
/-- `k`-regular designated partitions (`Nat.Partition.kRegularDesignated`). -/
noncomputable abbrev kRegularDesignated := Nat.Partition.kRegularDesignated
/-- Count `PD_k(n)` (`Nat.Partition.kRegularDesignatedCount`). -/
noncomputable abbrev kRegularDesignatedCount := Nat.Partition.kRegularDesignatedCount
/-- Odd-part designated partitions (`Nat.Partition.oddDesignated`). -/
noncomputable abbrev oddDesignated := Nat.Partition.oddDesignated
/-- Count `PDO(n)` of odd-part designated partitions (`Nat.Partition.oddDesignatedCount`). -/
noncomputable abbrev oddDesignatedCount := Nat.Partition.oddDesignatedCount
/-- Generating series `∑ PD(n) X^n` (`Nat.Partition.designatedSeries`). -/
noncomputable abbrev designatedSeries := Nat.Partition.designatedSeries
/-- Generating series `∑ PD_k(n) X^n` (`Nat.Partition.kRegularDesignatedSeries`). -/
noncomputable abbrev kRegularDesignatedSeries := Nat.Partition.kRegularDesignatedSeries
/-- Generating series `∑ PDO(n) X^n` (`Nat.Partition.oddDesignatedSeries`). -/
noncomputable abbrev oddDesignatedSeries := Nat.Partition.oddDesignatedSeries

/-! ### Examples and Generating-Function Identities -/

/-- `PDO(n) = PD_2(n)` (`Nat.Partition.oddDesignatedCount_eq_kRegularDesignatedCount_two`). -/
theorem oddDesignatedCount_eq_kRegularDesignatedCount_two (n : ℕ) :
    oddDesignatedCount n = kRegularDesignatedCount 2 n :=
  Nat.Partition.oddDesignatedCount_eq_kRegularDesignatedCount_two n

/-- Weight-`4` example `PD(4) = 10` (`Nat.Partition.designatedCount_four`). -/
theorem designatedCount_four : designatedCount 4 = 10 := Nat.Partition.designatedCount_four
/-- Base value `PDO(1) = 1` (`Nat.Partition.oddDesignatedCount_one`). -/
theorem oddDesignatedCount_one : oddDesignatedCount 1 = 1 := Nat.Partition.oddDesignatedCount_one
/-- Weight-`4` example `PDO(4) = 5` (`Nat.Partition.oddDesignatedCount_four`). -/
theorem oddDesignatedCount_four : oddDesignatedCount 4 = 5 := Nat.Partition.oddDesignatedCount_four
/-- Weight-`4` example `PD_2(4) = 5` (`Nat.Partition.kRegularDesignatedCount_two_four`). -/
theorem kRegularDesignatedCount_two_four : kRegularDesignatedCount 2 4 = 5 :=
  Nat.Partition.kRegularDesignatedCount_two_four
/-- Witness `PD(4) ≠ PDO(4)` (`Nat.Partition.designatedCount_four_ne_oddDesignatedCount_four`). -/
theorem designatedCount_four_ne_oddDesignatedCount_four :
    designatedCount 4 ≠ oddDesignatedCount 4 :=
  Nat.Partition.designatedCount_four_ne_oddDesignatedCount_four

/-- Distinct designations on a shared partition
(`Nat.Partition.exists_designatedPartition_ne_of_same_partition`). -/
theorem exists_designatedPartition_ne_of_same_partition :
    ∃ d₁ d₂ : DesignatedPartition 2, d₁.partition = d₂.partition ∧ d₁ ≠ d₂ :=
  Nat.Partition.exists_designatedPartition_ne_of_same_partition

/-- Non-vacuity witness for `kRegularDesignated 2 4`
(`Nat.Partition.exists_mem_kRegularDesignated_and_not_four`). -/
theorem exists_mem_kRegularDesignated_and_not_four :
    (∃ d : DesignatedPartition 4, d ∈ kRegularDesignated 2 4) ∧
      (∃ d : DesignatedPartition 4, d ∉ kRegularDesignated 2 4) :=
  Nat.Partition.exists_mem_kRegularDesignated_and_not_four

/-- Coefficient formula (`Nat.Partition.coeff_kRegularDesignatedSeries`). -/
theorem coeff_kRegularDesignatedSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (kRegularDesignatedSeries R k).coeff n = (kRegularDesignatedCount k n : R) :=
  Nat.Partition.coeff_kRegularDesignatedSeries R k n

/-- Denominator-free `\label{genfn_main}`
(`Nat.Partition.kRegularDesignatedSeries_two_mul_pentagonal`). -/
theorem kRegularDesignatedSeries_two_mul_pentagonal (R : Type*) [CommRing R] :
    kRegularDesignatedSeries R 2 * pentagonalSeries R *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 :=
  Nat.Partition.kRegularDesignatedSeries_two_mul_pentagonal R
/-- Generating function for `PD_2(n)` (`\label{genfn_main}`,
`Nat.Partition.kRegularDesignatedSeries_two_eq_mul_ringInverse`). -/
theorem kRegularDesignatedSeries_two_eq_mul_ringInverse (R : Type*) [CommRing R] :
    kRegularDesignatedSeries R 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
  Nat.Partition.kRegularDesignatedSeries_two_eq_mul_ringInverse R
/-- Generating function for `PDO(n)` (`\label{genfn_main}`,
`Nat.Partition.oddDesignatedSeries_eq_mul_ringInverse`). -/
theorem oddDesignatedSeries_eq_mul_ringInverse (R : Type*) [CommRing R] :
    oddDesignatedSeries R =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
  Nat.Partition.oddDesignatedSeries_eq_mul_ringInverse R

/-! ### Preliminary $2$-Dissections and Prime-Power Congruences -/

/-- $2$-dissection of `1 / f_1^4` (`\label{L4}`,
`PowerSeries.inv_pentagonalSeries_pow_four_two_dissection`). -/
theorem inv_pentagonalSeries_pow_four_two_dissection (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R ^ 4) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 14 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4) +
      (4 : ℕ) • (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10))) :=
  PowerSeries.inv_pentagonalSeries_pow_four_two_dissection
/-- $2$-dissection of `f_1^2` (`\label{L12}`, `PowerSeries.pentagonalSeries_sq_two_dissection`). -/
theorem pentagonalSeries_sq_two_dissection (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) -
      (2 : ℕ) • (X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)))) :=
  PowerSeries.pentagonalSeries_sq_two_dissection
/-- $2$-dissection of `1 / (f_1 f_3)` (`\label{L3}`,
`PowerSeries.inv_pentagonalSeries_mul_expand_three_two_dissection`). -/
theorem inv_pentagonalSeries_mul_expand_three_two_dissection (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) +
      X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R))) :=
  PowerSeries.inv_pentagonalSeries_mul_expand_three_two_dissection
/-- $2$-dissection of `f_1 f_3` (`\label{L3}`,
`PowerSeries.pentagonalSeries_mul_expand_three_two_dissection`). -/
theorem pentagonalSeries_mul_expand_three_two_dissection (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) -
      X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) :=
  PowerSeries.pentagonalSeries_mul_expand_three_two_dissection
/-- Prime-power Frobenius congruence (`\label{general_congs_result}`,
`PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod`). -/
theorem expand_pentagonalSeries_pow_prime_pow_zmod {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j)
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    expand m hm (pentagonalSeries (ZMod (p ^ j))) ^ (p ^ j * k) =
      expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries (ZMod (p ^ j))) ^
        (p ^ (j - 1) * k) :=
  PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod hp hj hm k
/-- Inverse prime-power congruence (`\label{general_congs_result}`,
`PowerSeries.ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod`). -/
theorem ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    Ring.inverse (expand m hm (pentagonalSeries (ZMod (p ^ j)))) ^ (p ^ j * k) =
      Ring.inverse (expand (p * m) (mul_ne_zero hp.ne_zero hm)
        (pentagonalSeries (ZMod (p ^ j)))) ^ (p ^ (j - 1) * k) :=
  PowerSeries.ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod hp hj hm k
/-- Integer congruence for powers of `f_m` (`\label{general_congs_result}`,
`PowerSeries.coeff_expand_pentagonalSeries_pow_prime_pow_modEq`). -/
theorem coeff_expand_pentagonalSeries_pow_prime_pow_modEq {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) {m : ℕ} (hm : m ≠ 0) (k n : ℕ) :
    PowerSeries.coeff n (expand m hm (pentagonalSeries ℤ) ^ (p ^ j * k)) ≡
      PowerSeries.coeff n (expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries ℤ) ^
        (p ^ (j - 1) * k)) [ZMOD ↑(p ^ j)] :=
  PowerSeries.coeff_expand_pentagonalSeries_pow_prime_pow_modEq hp hj hm k n
/-- Integer congruence for powers of `f_m⁻¹` (`\label{general_congs_result}`,
`PowerSeries.ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod`). -/
theorem coeff_ringInverse_expand_pentagonalSeries_pow_prime_pow_modEq {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) {m : ℕ} (hm : m ≠ 0) (k n : ℕ) :
    PowerSeries.coeff n (Ring.inverse (expand m hm (pentagonalSeries ℤ)) ^ (p ^ j * k)) ≡
      PowerSeries.coeff n (Ring.inverse (expand (p * m) (mul_ne_zero hp.ne_zero hm)
        (pentagonalSeries ℤ)) ^ (p ^ (j - 1) * k)) [ZMOD ↑(p ^ j)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hu1 := PowerSeries.isUnit_expand_pentagonalSeries ℤ hm
  have hu2 := PowerSeries.isUnit_expand_pentagonalSeries ℤ (mul_ne_zero hp.ne_zero hm)
  have h := congrArg (PowerSeries.coeff n)
    (PowerSeries.ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod hp hj hm k)
  simpa only [← Int.coe_castRingHom, ← PowerSeries.coeff_map, map_pow,
    PowerSeries.map_ringInverse_of_isUnit _ hu1, PowerSeries.map_ringInverse_of_isUnit _ hu2,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries] using h

end Papers.arxiv_2306_15130
